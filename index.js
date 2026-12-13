require('dotenv').config();
const WebSocket = require('ws');
const axios = require('axios');
const http = require('http');

// ==========================================
// 1. الإعدادات والثوابت
// ==========================================
const TELEGRAM_BOT_TOKEN = process.env.TELEGRAM_BOT_TOKEN;
const TELEGRAM_CHAT_ID = process.env.TELEGRAM_CHAT_ID;
const HELIUS_API_KEY = process.env.HELIUS_API_KEY;

if (!TELEGRAM_BOT_TOKEN || !TELEGRAM_CHAT_ID || !HELIUS_API_KEY) {
  console.error('❌ Error: Missing required environment variables: TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID, HELIUS_API_KEY');
  process.exit(1);
}

const PUMP_WS_URL = 'wss://pumpportal.fun/api/data';
const HELIUS_WS_URL = `wss://mainnet.helius-rpc.com/?api-key=${HELIUS_API_KEY}`;
const HELIUS_RPC_URL = `https://mainnet.helius-rpc.com/?api-key=${HELIUS_API_KEY}`;

const SOL_MINT = 'So11111111111111111111111111111111111111112';
const JUPITER_PRICE_V2_URL = `https://api.jup.ag/price/v2?ids=${SOL_MINT}`;
const JUPITER_PRICE_V3_URL = `https://api.jup.ag/price/v3?ids=${SOL_MINT}`;

// معايير الفلترة
const MIN_BUY_VOLUME_SOL = 60;              // الحد الأدنى لحجم الشراء خلال 3 دقائق
const MOMENTUM_WINDOW_MS = 3 * 60 * 1000;   // نافذة 3 دقائق
const MIN_UNIQUE_BUYERS = 20;               // الحد الأدنى لعدد المحافظ المشترية المختلفة
const MAX_TOKEN_AGE_MINUTES = 45;           // الحد الأقصى لعمر العملة بالدقائق
const MAX_GET_TX_AGE_MINUTES = 15;          // الحد الأقصى لعمر العملة لاستدعاء getTransaction
const MAX_TOP10_PERCENT = 28;               // الحد الأقصى لنسبة أكبر 10 حاملين

// حدود Helius RPC Rate Limiter
const HELIUS_MAX_RPS = 4;                   // الحد الأقصى: 4 طلبات في الثانية
const HELIUS_MIN_INTERVAL_MS = 260;         // فاصل زمني يضمن عدم تجاوز 4 طلبات/ثانية
const MAX_TX_QUEUE_BACKLOG = 25;            // سقف انتظار طلبات getTransaction لمنع تراكم الذاكرة

// إدارة الذاكرة وإعادة الاتصال
const RECONNECT_DELAY_MS = 5000;            // إعادة الاتصال كل 5 ثوانٍ
const CLEANUP_INTERVAL_MS = 10 * 60 * 1000; // تنظيف الذاكرة كل 10 دقائق
const SUB_PRUNE_INTERVAL_MS = 2 * 60 * 1000;// إلغاء اشتراكات العملات المنتهية كل دقيقتين
const MAX_TOKEN_RETENTION_MS = 60 * 60 * 1000; // حذف العملات الأقدم من ساعة
const SECURITY_CHECK_COOLDOWN_MS = 15 * 1000;  // مهلة قبل إعادة فحص عملة مرفوضة أمنياً
const MAX_HELIUS_SUBSCRIPTIONS = 900;          // سقف أمان أقل من حد Helius المجاني (1000 اشتراك)

// معرّفات برامج سولانا ومميزّات أحداث Anchor (Discriminators)
const PUMP_PROGRAM_ID = '6EF8rrecthR5Dkzon8Nwu78hRvfCKubJ14M5uBEwF6P';
const PUMPSWAP_PROGRAM_ID = 'pAMMBay6oceH9fJKBRHGP5D4bD4sWpmSwMn52FMfXEA';
const RAYDIUM_V4_PROGRAM_ID = '675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8';
const RAYDIUM_CPMM_PROGRAM_ID = 'CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C';

const ANCHOR_CPI_EVENT_DISC = Buffer.from('e445a52e51cb9a1d', 'hex');
const PUMP_TRADE_EVENT_DISC = Buffer.from('bddb7fd34ee661ee', 'hex'); // Pump.fun TradeEvent
const PUMPSWAP_BUY_EVENT_DISC = Buffer.from([103, 244, 82, 31, 44, 245, 119, 119]); // PumpSwap BuyEvent
const PUMPSWAP_SELL_EVENT_DISC = Buffer.from([62, 47, 55, 10, 165, 3, 220, 42]);   // PumpSwap SellEvent

// برامج السيولة ومنصات التداول المعروفة على سولانا (لاستبعاد محافظ الـ LP والـ Bonding Curve)
const KNOWN_DEX_PROGRAMS = new Set([
  PUMP_PROGRAM_ID,
  PUMPSWAP_PROGRAM_ID,
  RAYDIUM_V4_PROGRAM_ID,
  RAYDIUM_CPMM_PROGRAM_ID,
  'CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK', // Raydium CLMM
  'LanMV9sAd7wArD4vJFi2qDdfnVhFxYSUg6eADduJ3uj', // Raydium LaunchLab
  'LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo', // Meteora DLMM
  'Eo7WjKq67rjJQSZxS6z3YkapzY3eMj6Xy8X5EQVn5UaB', // Meteora Pools
]);

const KNOWN_LP_AUTHORITIES = new Set([
  '5Q544fKrFoe6tsEbD7S8EmxGTJYAKtTVhAW5Q5pge4j1', // Raydium Authority V4
  '39azUYFWPz3VHgKCf3VChUwbpURdCHRxjWVowf5jUJjg', // Pump.fun Migration Authority
]);

// مخازن البيانات في الذاكرة
const tokens = new Map();        // mint -> بيانات العملة وصفقاتها
const alertedTokens = new Set(); // Set لمنع تكرار التنبيه لأي عملة
const pendingChecks = new Set(); // قفل لمنع الفحص المتزامن لنفس العملة

// طابور Helius RPC Rate Limiter
const rpcQueue = [];
let isProcessingRpcQueue = false;
let lastRpcDispatchAt = 0;
let rpcRateLimitCooldownUntil = 0;
const recentRpcTimestamps = [];

// إدارة اشتراكات Helius WebSocket
let rpcReqId = 1;
const pendingSubRequests = new Map(); // reqId -> mint
const subIdToMint = new Map();        // heliusSubId -> mint
const mintToSubId = new Map();        // mint -> heliusSubId

// اتصالات WebSocket
let pumpWs = null;
let pumpReconnectTimer = null;
let pumpPingInterval = null;

let heliusWs = null;
let heliusReconnectTimer = null;
let heliusPingInterval = null;

// كاش سعر SOL
let cachedSolPrice = { price: 0, updatedAt: 0 };

// ==========================================
// 2. دوال مساعدة (Base58, Formatting & Helpers)
// ==========================================
const BASE58_ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';

function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

function encodeBase58(buffer) {
  try {
    if (!buffer || buffer.length === 0) return '';
    let num = BigInt('0x' + Buffer.from(buffer).toString('hex'));
    let encoded = '';
    while (num > 0n) {
      const rem = Number(num % 58n);
      num = num / 58n;
      encoded = BASE58_ALPHABET[rem] + encoded;
    }
    for (let i = 0; i < buffer.length && buffer[i] === 0; i++) {
      encoded = '1' + encoded;
    }
    return encoded;
  } catch (err) {
    return '';
  }
}

function escapeHtml(text) {
  try {
    if (text === null || text === undefined) return '';
    return String(text)
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;');
  } catch (err) {
    return '';
  }
}

function formatUsd(amount) {
  try {
    if (!Number.isFinite(amount) || amount <= 0) return '$0';
    if (amount >= 1_000_000) return `$${(amount / 1_000_000).toFixed(2)}M`;
    if (amount >= 1_000) return `$${(amount / 1_000).toFixed(2)}K`;
    return `$${amount.toFixed(0)}`;
  } catch (err) {
    return '$0';
  }
}

function sendPumpWsPayload(payload) {
  try {
    if (pumpWs && pumpWs.readyState === WebSocket.OPEN) {
      pumpWs.send(JSON.stringify(payload));
    }
  } catch (err) {
    console.error('⚠️ Error sending message to PumpPortal:', err.message);
  }
}

function sendHeliusWsPayload(payload) {
  try {
    if (heliusWs && heliusWs.readyState === WebSocket.OPEN) {
      heliusWs.send(JSON.stringify(payload));
      return true;
    }
    return false;
  } catch (err) {
    console.error('⚠️ Error sending message to Helius WebSocket:', err.message);
    return false;
  }
}

// ==========================================
// 3. إدارة اشتراكات Helius WebSocket (logsSubscribe)
// ==========================================
function subscribeMintOnHelius(mint) {
  try {
    if (!mint || alertedTokens.has(mint)) return;
    if (mintToSubId.has(mint)) return;

    if (mintToSubId.size >= MAX_HELIUS_SUBSCRIPTIONS) {
      evictOldestSubscription();
    }

    const id = rpcReqId++;
    pendingSubRequests.set(id, mint);

    const sent = sendHeliusWsPayload({
      jsonrpc: '2.0',
      id,
      method: 'logsSubscribe',
      params: [
        { mentions: [mint] },
        { commitment: 'confirmed' },
      ],
    });

    if (!sent) {
      pendingSubRequests.delete(id);
    }
  } catch (err) {
    console.error(`⚠️ Error in subscribeMintOnHelius (${mint}):`, err.message);
  }
}

function unsubscribeMintOnHelius(mint) {
  try {
    const subId = mintToSubId.get(mint);
    if (subId === undefined) return;

    mintToSubId.delete(mint);
    subIdToMint.delete(subId);

    sendHeliusWsPayload({
      jsonrpc: '2.0',
      id: rpcReqId++,
      method: 'logsUnsubscribe',
      params: [subId],
    });
  } catch (err) {
    console.error(`⚠️ Error in unsubscribeMintOnHelius (${mint}):`, err.message);
  }
}

function evictOldestSubscription() {
  try {
    for (const [, mint] of subIdToMint.entries()) {
      unsubscribeMintOnHelius(mint);
      break;
    }
  } catch (err) {
    console.error('⚠️ Error in evictOldestSubscription:', err.message);
  }
}

// ==========================================
// 4. جلب سعر عملة SOL بالدولار (Jupiter API)
// ==========================================
async function getSolPriceUsd() {
  try {
    const now = Date.now();
    if (cachedSolPrice.price > 0 && now - cachedSolPrice.updatedAt < 60 * 1000) {
      return cachedSolPrice.price;
    }

    try {
      const resV2 = await axios.get(JUPITER_PRICE_V2_URL, { timeout: 5000 });
      const priceV2 = Number(resV2?.data?.data?.[SOL_MINT]?.price);
      if (priceV2 > 0) {
        cachedSolPrice = { price: priceV2, updatedAt: now };
        return priceV2;
      }
    } catch (_) {}

    try {
      const resV3 = await axios.get(JUPITER_PRICE_V3_URL, { timeout: 5000 });
      const priceV3 = Number(resV3?.data?.[SOL_MINT]?.usdPrice);
      if (priceV3 > 0) {
        cachedSolPrice = { price: priceV3, updatedAt: now };
        return priceV3;
      }
    } catch (_) {}

    try {
      const resCg = await axios.get(
        'https://api.coingecko.com/api/v3/simple/price?ids=solana&vs_currencies=usd',
        { timeout: 5000 }
      );
      const priceCg = Number(resCg?.data?.solana?.usd);
      if (priceCg > 0) {
        cachedSolPrice = { price: priceCg, updatedAt: now };
        return priceCg;
      }
    } catch (_) {}

    return cachedSolPrice.price || 0;
  } catch (err) {
    console.error('⚠️ Unexpected error in getSolPriceUsd:', err.message);
    return cachedSolPrice.price || 0;
  }
}

// ==========================================
// 5. طابور Helius RPC (بحد أقصى 4 طلبات/ثانية) والتحليل الأمني
// ==========================================
async function executeHeliusRpc(method, params) {
  try {
    const response = await axios.post(
      HELIUS_RPC_URL,
      {
        jsonrpc: '2.0',
        id: `${method}-${Date.now()}`,
        method,
        params,
      },
      {
        headers: { 'Content-Type': 'application/json' },
        timeout: 7000,
      }
    );

    if (response.data?.error) {
      throw new Error(response.data.error.message || 'Helius RPC Error');
    }
    return response.data?.result;
  } catch (err) {
    if (err.response?.status === 429) {
      rpcRateLimitCooldownUntil = Date.now() + 2000;
      console.error(`⚠️ Helius RPC rate limited (429) on ${method}. Pausing queue for 2s...`);
    } else {
      console.error(`⚠️ Helius RPC call failed (${method}):`, err.message);
    }
    return null;
  }
}

async function processRpcQueue() {
  if (isProcessingRpcQueue) return;
  isProcessingRpcQueue = true;

  try {
    while (rpcQueue.length > 0) {
      const now = Date.now();

      // تنظيف الطوابع الزمنية الأقدم من ثانية واحدة
      while (recentRpcTimestamps.length > 0 && now - recentRpcTimestamps[0] >= 1000) {
        recentRpcTimestamps.shift();
      }

      let waitMs = 0;

      if (rpcRateLimitCooldownUntil > now) {
        waitMs = Math.max(waitMs, rpcRateLimitCooldownUntil - now);
      }

      const elapsedSinceLast = now - lastRpcDispatchAt;
      if (elapsedSinceLast < HELIUS_MIN_INTERVAL_MS) {
        waitMs = Math.max(waitMs, HELIUS_MIN_INTERVAL_MS - elapsedSinceLast);
      }

      if (recentRpcTimestamps.length >= HELIUS_MAX_RPS) {
        const windowResetWait = 1000 - (now - recentRpcTimestamps[0]) + 15;
        waitMs = Math.max(waitMs, windowResetWait);
      }

      if (waitMs > 0) {
        await sleep(waitMs);
        continue;
      }

      const item = rpcQueue.shift();
      if (!item) continue;

      // تخطي الطلبات التي لم تعد مؤهلة (مثل عملة تجاوزت 15 دقيقة أثناء الانتظار)
      if (typeof item.shouldExecute === 'function' && !item.shouldExecute()) {
        item.resolve(null);
        continue;
      }

      const dispatchTime = Date.now();
      lastRpcDispatchAt = dispatchTime;
      recentRpcTimestamps.push(dispatchTime);

      executeHeliusRpc(item.method, item.params)
        .then(item.resolve)
        .catch(() => item.resolve(null));
    }
  } catch (err) {
    console.error('⚠️ Error in Helius RPC queue processor:', err.message);
  } finally {
    isProcessingRpcQueue = false;
    if (rpcQueue.length > 0) {
      processRpcQueue();
    }
  }
}

function heliusRpcCall(method, params, options = {}) {
  const { priority = 1, maxQueueForMethod = Infinity, shouldExecute = null } = options;

  return new Promise((resolve) => {
    try {
      if (maxQueueForMethod < Infinity) {
        const queuedCount = rpcQueue.filter((item) => item.method === method).length;
        if (queuedCount >= maxQueueForMethod) {
          resolve(null);
          return;
        }
      }

      rpcQueue.push({
        method,
        params,
        priority,
        enqueuedAt: Date.now(),
        shouldExecute,
        resolve,
      });

      // ترتيب الطابور بحيث تتقدم فحوصات الأمان عالية الأولوية على getTransaction
      rpcQueue.sort((a, b) => b.priority - a.priority || a.enqueuedAt - b.enqueuedAt);

      processRpcQueue();
    } catch (err) {
      console.error(`⚠️ Error enqueuing Helius RPC (${method}):`, err.message);
      resolve(null);
    }
  });
}

async function analyzeTopHolders(token) {
  try {
    const [largestResult, supplyResult] = await Promise.all([
      heliusRpcCall('getTokenLargestAccounts', [token.mint], { priority: 1 }),
      heliusRpcCall('getTokenSupply', [token.mint], { priority: 1 }),
    ]);

    const accounts = largestResult?.value;
    if (!Array.isArray(accounts) || accounts.length === 0) {
      return null;
    }

    const totalSupply = Number(supplyResult?.value?.uiAmount) || 1_000_000_000;
    const candidateAccounts = accounts.slice(0, 15);
    const tokenAccountAddresses = candidateAccounts.map((acc) => acc.address);

    const tokenAccountsInfo = await heliusRpcCall(
      'getMultipleAccounts',
      [tokenAccountAddresses, { encoding: 'jsonParsed' }],
      { priority: 1 }
    );

    const parsedInfos = tokenAccountsInfo?.value || [];
    const ownerAddresses = [];
    const accountOwnersMap = new Map();

    for (let i = 0; i < candidateAccounts.length; i++) {
      const ataAddress = candidateAccounts[i].address;
      const ownerWallet = parsedInfos[i]?.data?.parsed?.info?.owner || null;
      accountOwnersMap.set(ataAddress, ownerWallet);
      if (ownerWallet) {
        ownerAddresses.push(ownerWallet);
      }
    }

    const uniqueOwners = [...new Set(ownerAddresses)];
    const ownerProgramMap = new Map();

    if (uniqueOwners.length > 0) {
      const ownersMeta = await heliusRpcCall(
        'getMultipleAccounts',
        [uniqueOwners, { encoding: 'base64', dataSlice: { offset: 0, length: 0 } }],
        { priority: 1 }
      );
      const metaValues = ownersMeta?.value || [];
      for (let i = 0; i < uniqueOwners.length; i++) {
        const programOwner = metaValues[i]?.owner || null;
        ownerProgramMap.set(uniqueOwners[i], programOwner);
      }
    }

    const realHolders = [];

    for (const acc of candidateAccounts) {
      const uiAmount = Number(acc.uiAmount) || 0;
      if (uiAmount <= 0) continue;

      const ataAddress = acc.address;
      const walletOwner = accountOwnersMap.get(ataAddress);
      const walletProgramOwner = walletOwner ? ownerProgramMap.get(walletOwner) : null;

      const isBondingCurveOrLp =
        (token.bondingCurveKey &&
          (ataAddress === token.bondingCurveKey || walletOwner === token.bondingCurveKey)) ||
        (walletOwner && KNOWN_LP_AUTHORITIES.has(walletOwner)) ||
        (walletProgramOwner && KNOWN_DEX_PROGRAMS.has(walletProgramOwner));

      if (isBondingCurveOrLp) {
        continue;
      }

      const percent = (uiAmount / totalSupply) * 100;
      realHolders.push({
        address: walletOwner || ataAddress,
        percent,
      });

      if (realHolders.length >= 10) break;
    }

    if (realHolders.length === 0) {
      return { top10Percent: 0, holders: [] };
    }

    const top10Percent = realHolders.reduce((sum, h) => sum + h.percent, 0);

    return {
      top10Percent,
      holders: realHolders,
    };
  } catch (err) {
    console.error(`⚠️ Error in analyzeTopHolders for ${token.mint}:`, err.message);
    return null;
  }
}

// ==========================================
// 6. فك تشفير صفقات Pump.fun و PumpSwap محلياً من السجلات (Zero RPC!)
// ==========================================
function matchEventDiscriminator(buf, targetDisc) {
  try {
    if (buf.length >= 8 && buf.subarray(0, 8).equals(targetDisc)) {
      return 8;
    }
    if (
      buf.length >= 16 &&
      buf.subarray(0, 8).equals(ANCHOR_CPI_EVENT_DISC) &&
      buf.subarray(8, 16).equals(targetDisc)
    ) {
      return 16;
    }
    return -1;
  } catch (err) {
    return -1;
  }
}

function decodeTradesFromLogs(logs, expectedMint) {
  const decodedTrades = [];
  let hasUnparsedSwap = false;

  try {
    if (!Array.isArray(logs)) return { decodedTrades, hasUnparsedSwap };

    let touchesRaydiumOrPumpSwap = false;

    for (const line of logs) {
      if (typeof line !== 'string') continue;

      if (
        line.includes(RAYDIUM_V4_PROGRAM_ID) ||
        line.includes(RAYDIUM_CPMM_PROGRAM_ID)
      ) {
        touchesRaydiumOrPumpSwap = true;
      }

      if (!line.startsWith('Program data: ')) continue;

      const b64 = line.slice(14).trim();
      const buf = Buffer.from(b64, 'base64');

      // 1) Pump.fun TradeEvent (bddb7fd34ee661ee)
      const pumpOffset = matchEventDiscriminator(buf, PUMP_TRADE_EVENT_DISC);
      if (pumpOffset !== -1 && buf.length >= pumpOffset + 105) {
        const mint = encodeBase58(buf.subarray(pumpOffset, pumpOffset + 32));
        if (mint === expectedMint) {
          const solLamports = buf.readBigUInt64LE(pumpOffset + 32);
          const isBuy = buf.readUInt8(pumpOffset + 48) !== 0;
          const user = encodeBase58(buf.subarray(pumpOffset + 49, pumpOffset + 81));
          const virtualSolReserves = buf.readBigUInt64LE(pumpOffset + 89);
          const virtualTokenReserves = buf.readBigUInt64LE(pumpOffset + 97);

          let marketCapSol = 0;
          if (virtualSolReserves > 0n && virtualTokenReserves > 0n) {
            const vSol = Number(virtualSolReserves) / 1e9;
            const vTokens = Number(virtualTokenReserves) / 1e6;
            if (vTokens > 0) {
              marketCapSol = (vSol / vTokens) * 1_000_000_000;
            }
          }

          decodedTrades.push({
            txType: isBuy ? 'buy' : 'sell',
            solAmount: Number(solLamports) / 1e9,
            trader: user,
            marketCapSol,
          });
        }
        continue;
      }

      // 2) PumpSwap BuyEvent ([103, 244, 82, 31, 44, 245, 119, 119])
      const psBuyOffset = matchEventDiscriminator(buf, PUMPSWAP_BUY_EVENT_DISC);
      if (psBuyOffset !== -1 && buf.length >= psBuyOffset + 176) {
        const poolBaseReserves = buf.readBigUInt64LE(psBuyOffset + 40);
        const poolQuoteReserves = buf.readBigUInt64LE(psBuyOffset + 48);
        const userQuoteAmountIn = buf.readBigUInt64LE(psBuyOffset + 104);
        const user = encodeBase58(buf.subarray(psBuyOffset + 144, psBuyOffset + 176));

        let marketCapSol = 0;
        if (poolQuoteReserves > 0n && poolBaseReserves > 0n) {
          const qSol = Number(poolQuoteReserves) / 1e9;
          const bTokens = Number(poolBaseReserves) / 1e6;
          if (bTokens > 0) {
            marketCapSol = (qSol / bTokens) * 1_000_000_000;
          }
        }

        decodedTrades.push({
          txType: 'buy',
          solAmount: Number(userQuoteAmountIn) / 1e9,
          trader: user,
          marketCapSol,
        });
        continue;
      }

      // 3) PumpSwap SellEvent (نلتقط وجود بيع عبر التوقيع فقط إذا كانت العملة متخرجة)
      const psSellOffset = matchEventDiscriminator(buf, PUMPSWAP_SELL_EVENT_DISC);
      if (psSellOffset !== -1) {
        touchesRaydiumOrPumpSwap = true;
      }
    }

    if (decodedTrades.length === 0 && touchesRaydiumOrPumpSwap) {
      hasUnparsedSwap = true;
    }
  } catch (err) {
    console.error('⚠️ Error in decodeTradesFromLogs:', err.message);
  }

  return { decodedTrades, hasUnparsedSwap };
}

// خطة احتياطية نادرة جداً لصفقات Raydium أو PumpSwap SellEvent على العملات المتخرجة النشطة (< 15 دقيقة فقط)
async function inspectMigratedTransactionFallback(signature, token) {
  try {
    const isEligibleForGetTx = () => {
      if (!token || !token.migrated || alertedTokens.has(token.mint)) return false;
      const ageMinutes = (Date.now() - token.createdAt) / (60 * 1000);
      return ageMinutes < MAX_GET_TX_AGE_MINUTES;
    };

    if (!isEligibleForGetTx()) return;

    const tx = await heliusRpcCall(
      'getTransaction',
      [
        signature,
        { encoding: 'jsonParsed', maxSupportedTransactionVersion: 0, commitment: 'confirmed' },
      ],
      {
        priority: 0,
        maxQueueForMethod: MAX_TX_QUEUE_BACKLOG,
        shouldExecute: isEligibleForGetTx,
      }
    );

    if (!tx || tx.meta?.err) return;

    const accountKeys = (tx.transaction?.message?.accountKeys || []).map((k) =>
      typeof k === 'string' ? k : k.pubkey
    );
    const trader = accountKeys[0] || null;
    if (!trader) return;

    const preSol = tx.meta?.preBalances?.[0] || 0;
    const postSol = tx.meta?.postBalances?.[0] || 0;
    const solDiff = (preSol - postSol) / 1e9;

    const preTokens = tx.meta?.preTokenBalances || [];
    const postTokens = tx.meta?.postTokenBalances || [];

    let tokenDelta = 0;
    for (const post of postTokens) {
      if (post.mint === token.mint && post.owner === trader) {
        const pre = preTokens.find(
          (p) => p.mint === token.mint && p.owner === trader
        );
        const preAmt = Number(pre?.uiTokenAmount?.uiAmount) || 0;
        const postAmt = Number(post?.uiTokenAmount?.uiAmount) || 0;
        tokenDelta = postAmt - preAmt;
        break;
      }
    }

    if (tokenDelta < 0 && token.dev && trader === token.dev) {
      token.devSold = true;
      return;
    }

    if (tokenDelta > 0 && solDiff > 0.005) {
      recordTrade(token, {
        txType: 'buy',
        solAmount: solDiff,
        trader,
        marketCapSol: 0,
      });
    }
  } catch (err) {
    console.error(`⚠️ Error in inspectMigratedTransactionFallback (${signature}):`, err.message);
  }
}

// ==========================================
// 7. إرسال تنبيه تيليجرام بصيغة HTML
// ==========================================
async function sendTelegramAlert(data) {
  try {
    const {
      token,
      buyVolumeSol,
      buyCount,
      uniqueBuyersCount,
      marketCapUsd,
      ageMinutes,
      holderAnalysis,
    } = data;

    const safeName = escapeHtml(token.name || 'Unknown Token');
    const safeSymbol = escapeHtml(token.symbol || 'UNKNOWN');
    const mint = token.mint;

    const devStatus = token.devSold ? '✅ (Sold)' : '⚠️ (Holding)';
    const stageBadge = token.migrated ? `🔄 Migrated (${escapeHtml(token.pool)})` : '⚡ Pump.fun Curve';

    const topHoldersDetails = holderAnalysis.holders
      .map((h) => `${h.percent.toFixed(1)}%`)
      .join(' | ');

    const message = [
      `🚨 <b>STRONG MOMENTUM ALERT: ${safeName} ($${safeSymbol})</b>`,
      `📌 <i>${stageBadge}</i>`,
      ``,
      `💰 <b>Buy Volume (Last 3m):</b> <code>${buyVolumeSol.toFixed(2)} SOL</code>`,
      `📊 <b>Buy Txs:</b> <code>${buyCount}</code> | 👛 <b>Unique Buyers:</b> <code>${uniqueBuyersCount}</code>`,
      `💎 <b>Market Cap (MC):</b> <code>${formatUsd(marketCapUsd)}</code>`,
      `⏱ <b>Token Age:</b> <code>${ageMinutes.toFixed(1)} min</code>`,
      ``,
      `🛡 <b>Top 10 Holders:</b> <code>${holderAnalysis.top10Percent.toFixed(2)}%</code>`,
      `└ <i>Breakdown:</i> <code>${topHoldersDetails || 'N/A'}</code>`,
      `👨‍💻 <b>Dev Status:</b> ${devStatus}`,
      ``,
      `📋 <b>Contract Address (CA):</b>`,
      `<code>${mint}</code>`,
      ``,
      `🔗 <b>Quick Links:</b>`,
      `<a href="https://pump.fun/coin/${mint}">Pump.fun</a> • ` +
        `<a href="https://photon-sol.tinyastro.io/en/lp/${mint}">Photon</a> • ` +
        `<a href="https://gmgn.ai/sol/token/${mint}">GMGN</a> • ` +
        `<a href="https://neo.bullx.io/terminal?chainId=1399811149&address=${mint}">BullX</a>`,
    ].join('\n');

    const url = `https://api.telegram.org/bot${TELEGRAM_BOT_TOKEN}/sendMessage`;
    await axios.post(
      url,
      {
        chat_id: TELEGRAM_CHAT_ID,
        text: message,
        parse_mode: 'HTML',
        disable_web_page_preview: true,
      },
      { timeout: 8000 }
    );

    console.log(`✅ Telegram alert sent for token: ${token.symbol} (${mint})`);
    return true;
  } catch (err) {
    console.error(
      '❌ Failed to send Telegram message:',
      err.response?.data?.description || err.message
    );
    return false;
  }
}

// ==========================================
// 8. تسجيل الصفقات ومحرك الفلترة
// ==========================================
function calculateMarketCapSol(token) {
  try {
    if (token.marketCapSol > 0) return token.marketCapSol;
    if (token.vSolInBondingCurve > 0 && token.vTokensInBondingCurve > 0) {
      const pricePerTokenSol = token.vSolInBondingCurve / token.vTokensInBondingCurve;
      return pricePerTokenSol * 1_000_000_000;
    }
    return 0;
  } catch (err) {
    return 0;
  }
}

function recordTrade(token, trade) {
  try {
    const now = Date.now();
    if (trade.marketCapSol > 0) {
      token.marketCapSol = trade.marketCapSol;
    }

    if (trade.txType === 'sell' && token.dev && trade.trader === token.dev) {
      token.devSold = true;
    }

    token.trades.push({
      txType: trade.txType,
      solAmount: Number(trade.solAmount) || 0,
      trader: trade.trader || null,
      timestamp: now,
    });

    if (trade.txType === 'buy' && !alertedTokens.has(token.mint)) {
      evaluateToken(token);
    }
  } catch (err) {
    console.error('⚠️ Error in recordTrade:', err.message);
  }
}

async function evaluateToken(token) {
  const mint = token?.mint;
  if (!mint) return;

  try {
    if (alertedTokens.has(mint) || pendingChecks.has(mint)) return;

    const now = Date.now();
    const ageMinutes = (now - token.createdAt) / (60 * 1000);
    if (ageMinutes >= MAX_TOKEN_AGE_MINUTES) {
      unsubscribeMintOnHelius(mint);
      return;
    }

    // الإبقاء فقط على صفقات آخر 3 دقائق
    token.trades = token.trades.filter((t) => now - t.timestamp <= MOMENTUM_WINDOW_MS);

    const recentBuys = token.trades.filter((t) => t.txType === 'buy' && t.solAmount > 0);
    const buyVolumeSol = recentBuys.reduce((sum, t) => sum + t.solAmount, 0);
    if (buyVolumeSol <= MIN_BUY_VOLUME_SOL) return;

    const uniqueBuyers = new Set(recentBuys.map((t) => t.trader).filter(Boolean));
    if (uniqueBuyers.size < MIN_UNIQUE_BUYERS) return;

    if (now - token.lastSecurityCheckAt < SECURITY_CHECK_COOLDOWN_MS) return;

    pendingChecks.add(mint);
    token.lastSecurityCheckAt = now;

    const [holderAnalysis, solPriceUsd] = await Promise.all([
      analyzeTopHolders(token),
      getSolPriceUsd(),
    ]);

    if (!holderAnalysis) {
      console.log(`⚠️ Skipped ${token.symbol} (${mint}): Unable to fetch top holders data`);
      return;
    }

    if (holderAnalysis.top10Percent > MAX_TOP10_PERCENT) {
      console.log(
        `🚫 Security rejected ${token.symbol} (${mint}): Top 10 = ${holderAnalysis.top10Percent.toFixed(2)}% (> ${MAX_TOP10_PERCENT}%)`
      );
      return;
    }

    if (alertedTokens.has(mint)) return;

    const mcSol = calculateMarketCapSol(token);
    const marketCapUsd = mcSol * solPriceUsd;

    const sent = await sendTelegramAlert({
      token,
      buyVolumeSol,
      buyCount: recentBuys.length,
      uniqueBuyersCount: uniqueBuyers.size,
      marketCapUsd,
      ageMinutes,
      holderAnalysis,
    });

    if (sent) {
      alertedTokens.add(mint);
      unsubscribeMintOnHelius(mint);
    }
  } catch (err) {
    console.error(`⚠️ Error in evaluateToken (${mint}):`, err.message);
  } finally {
    pendingChecks.delete(mint);
  }
}

// ==========================================
// 9. معالجة رسائل PumpPortal (الاكتشاف والتخرج فقط)
// ==========================================
function handleTokenCreate(data) {
  try {
    const mint = data.mint;
    if (!mint) return;

    const now = Date.now();
    if (!tokens.has(mint)) {
      const newToken = {
        mint,
        name: data.name || 'Unknown',
        symbol: data.symbol || 'UNKNOWN',
        dev: data.traderPublicKey || null,
        bondingCurveKey: data.bondingCurveKey || null,
        createdAt: now,
        marketCapSol: Number(data.marketCapSol) || 0,
        vSolInBondingCurve: Number(data.vSolInBondingCurve) || 0,
        vTokensInBondingCurve: Number(data.vTokensInBondingCurve) || 0,
        migrated: false,
        pool: 'Pump.fun',
        devSold: false,
        trades: [],
        seenSignatures: new Set(),
        lastSecurityCheckAt: 0,
      };

      const initialSol = Number(data.solAmount) || 0;
      if (initialSol > 0 && data.traderPublicKey) {
        if (data.signature) newToken.seenSignatures.add(data.signature);
        newToken.trades.push({
          txType: 'buy',
          solAmount: initialSol,
          trader: data.traderPublicKey,
          timestamp: now,
        });
      }

      tokens.set(mint, newToken);
      subscribeMintOnHelius(mint);
    }
  } catch (err) {
    console.error('⚠️ Error in handleTokenCreate:', err.message);
  }
}

function handleTokenMigration(data) {
  try {
    const mint = data.mint;
    if (!mint) return;

    const now = Date.now();
    const poolName = data.pool || 'PumpSwap/Raydium';

    if (tokens.has(mint)) {
      const token = tokens.get(mint);
      token.migrated = true;
      token.pool = poolName;
      if (!alertedTokens.has(mint) && (now - token.createdAt) / 60000 < MAX_TOKEN_AGE_MINUTES) {
        subscribeMintOnHelius(mint);
      }
    } else {
      tokens.set(mint, {
        mint,
        name: data.name || 'Migrated Token',
        symbol: data.symbol || 'MIGRATED',
        dev: data.traderPublicKey || data.creator || null,
        bondingCurveKey: data.bondingCurveKey || null,
        createdAt: now,
        marketCapSol: Number(data.marketCapSol) || 0,
        vSolInBondingCurve: 0,
        vTokensInBondingCurve: 0,
        migrated: true,
        pool: poolName,
        devSold: false,
        trades: [],
        seenSignatures: new Set(),
        lastSecurityCheckAt: 0,
      });

      subscribeMintOnHelius(mint);
    }
  } catch (err) {
    console.error('⚠️ Error in handleTokenMigration:', err.message);
  }
}

function handlePumpPortalMessage(rawMessage) {
  try {
    const data = JSON.parse(rawMessage.toString());

    if (data.message && !data.mint) {
      console.log('ℹ️ PumpPortal:', data.message);
      return;
    }
    if (data.errors) {
      console.warn('⚠️ PumpPortal warning:', JSON.stringify(data.errors));
      return;
    }

    if (data.txType === 'create') {
      handleTokenCreate(data);
    } else if (data.txType === 'migrate' || (data.mint && data.pool && !data.txType)) {
      handleTokenMigration(data);
    }
  } catch (err) {
    console.error('⚠️ Error parsing PumpPortal message:', err.message);
  }
}

// ==========================================
// 10. معالجة رسائل Helius WebSocket (الصفقات اللحظية)
// ==========================================
function handleHeliusMessage(rawMessage) {
  try {
    const msg = JSON.parse(rawMessage.toString());

    if (msg.id && pendingSubRequests.has(msg.id)) {
      const mint = pendingSubRequests.get(msg.id);
      pendingSubRequests.delete(msg.id);

      if (typeof msg.result === 'number') {
        subIdToMint.set(msg.result, mint);
        mintToSubId.set(mint, msg.result);
      } else if (msg.error) {
        console.warn(`⚠️ Helius subscription failed for ${mint}:`, msg.error.message);
      }
      return;
    }

    if (msg.method === 'logsNotification' && msg.params?.result?.value) {
      const subId = msg.params.subscription;
      const mint = subIdToMint.get(subId);
      if (!mint) return;

      const token = tokens.get(mint);
      if (!token || alertedTokens.has(mint)) {
        unsubscribeMintOnHelius(mint);
        return;
      }

      const { signature, err: txErr, logs } = msg.params.result.value;
      if (txErr) return;

      if (signature) {
        if (token.seenSignatures.has(signature)) return;
        token.seenSignatures.add(signature);
        if (token.seenSignatures.size > 500) {
          const firstKey = token.seenSignatures.values().next().value;
          token.seenSignatures.delete(firstKey);
        }
      }

      const { decodedTrades, hasUnparsedSwap } = decodeTradesFromLogs(logs, mint);

      if (decodedTrades.length > 0) {
        for (const trade of decodedTrades) {
          recordTrade(token, trade);
        }
      } else if (
        hasUnparsedSwap &&
        token.migrated &&
        signature &&
        (Date.now() - token.createdAt) / (60 * 1000) < MAX_GET_TX_AGE_MINUTES
      ) {
        // لا نستدعي getTransaction إلا للعملات المتخرجة النشطة (< 15 دقيقة فقط)
        inspectMigratedTransactionFallback(signature, token);
      }
    }
  } catch (err) {
    console.error('⚠️ Error in handleHeliusMessage:', err.message);
  }
}

// ==========================================
// 11. إدارة الاتصال وإعادة الاتصال التلقائي (PumpPortal + Helius)
// ==========================================
function schedulePumpReconnect() {
  try {
    if (pumpPingInterval) {
      clearInterval(pumpPingInterval);
      pumpPingInterval = null;
    }
    if (pumpReconnectTimer) return;

    console.log(`🔄 Reconnecting to PumpPortal in ${RECONNECT_DELAY_MS / 1000}s...`);
    pumpReconnectTimer = setTimeout(() => {
      pumpReconnectTimer = null;
      connectPumpPortalWs();
    }, RECONNECT_DELAY_MS);
  } catch (err) {
    console.error('⚠️ Error in schedulePumpReconnect:', err.message);
  }
}

function connectPumpPortalWs() {
  try {
    if (pumpWs) {
      try {
        pumpWs.removeAllListeners();
        pumpWs.terminate();
      } catch (_) {}
      pumpWs = null;
    }

    console.log('🔌 Connecting to PumpPortal (Discovery & Migration only)...');
    pumpWs = new WebSocket(PUMP_WS_URL);

    pumpWs.on('open', () => {
      try {
        console.log('🟢 Connected successfully to PumpPortal WebSocket');
        sendPumpWsPayload({ method: 'subscribeNewToken' });
        sendPumpWsPayload({ method: 'subscribeMigration' });

        if (pumpPingInterval) clearInterval(pumpPingInterval);
        pumpPingInterval = setInterval(() => {
          try {
            if (pumpWs && pumpWs.readyState === WebSocket.OPEN) {
              pumpWs.ping();
            }
          } catch (_) {}
        }, 45000);
      } catch (err) {
        console.error('⚠️ Error in PumpPortal open handler:', err.message);
      }
    });

    pumpWs.on('message', handlePumpPortalMessage);

    pumpWs.on('close', (code) => {
      console.warn(`🔴 PumpPortal WebSocket closed (Code: ${code})`);
      schedulePumpReconnect();
    });

    pumpWs.on('error', (err) => {
      console.error('❌ PumpPortal WebSocket error:', err.message);
      try {
        pumpWs.close();
      } catch (_) {
        schedulePumpReconnect();
      }
    });
  } catch (err) {
    console.error('❌ Failed to initialize PumpPortal WebSocket:', err.message);
    schedulePumpReconnect();
  }
}

function scheduleHeliusReconnect() {
  try {
    if (heliusPingInterval) {
      clearInterval(heliusPingInterval);
      heliusPingInterval = null;
    }
    if (heliusReconnectTimer) return;

    console.log(`🔄 Reconnecting to Helius WebSocket in ${RECONNECT_DELAY_MS / 1000}s...`);
    heliusReconnectTimer = setTimeout(() => {
      heliusReconnectTimer = null;
      connectHeliusWs();
    }, RECONNECT_DELAY_MS);
  } catch (err) {
    console.error('⚠️ Error in scheduleHeliusReconnect:', err.message);
  }
}

function connectHeliusWs() {
  try {
    if (heliusWs) {
      try {
        heliusWs.removeAllListeners();
        heliusWs.terminate();
      } catch (_) {}
      heliusWs = null;
    }

    pendingSubRequests.clear();
    subIdToMint.clear();
    mintToSubId.clear();

    console.log('🔌 Connecting to Helius WebSocket for trade monitoring...');
    heliusWs = new WebSocket(HELIUS_WS_URL);

    heliusWs.on('open', () => {
      try {
        console.log('🟢 Connected successfully to Helius WebSocket');

        const now = Date.now();
        for (const [mint, token] of tokens.entries()) {
          if (!alertedTokens.has(mint) && (now - token.createdAt) / 60000 < MAX_TOKEN_AGE_MINUTES) {
            subscribeMintOnHelius(mint);
          }
        }

        if (heliusPingInterval) clearInterval(heliusPingInterval);
        heliusPingInterval = setInterval(() => {
          try {
            if (heliusWs && heliusWs.readyState === WebSocket.OPEN) {
              heliusWs.ping();
            }
          } catch (_) {}
        }, 45000);
      } catch (err) {
        console.error('⚠️ Error in Helius open handler:', err.message);
      }
    });

    heliusWs.on('message', handleHeliusMessage);

    heliusWs.on('close', (code) => {
      console.warn(`🔴 Helius WebSocket closed (Code: ${code})`);
      scheduleHeliusReconnect();
    });

    heliusWs.on('error', (err) => {
      console.error('❌ Helius WebSocket error:', err.message);
      try {
        heliusWs.close();
      } catch (_) {
        scheduleHeliusReconnect();
      }
    });
  } catch (err) {
    console.error('❌ Failed to initialize Helius WebSocket:', err.message);
    scheduleHeliusReconnect();
  }
}

// ==========================================
// 12. تنظيف الذاكرة وإلغاء الاشتراكات المنتهية
// ==========================================
function startMemoryCleanup() {
  setInterval(() => {
    try {
      const now = Date.now();
      for (const mint of mintToSubId.keys()) {
        const token = tokens.get(mint);
        if (!token || alertedTokens.has(mint) || (now - token.createdAt) / 60000 >= MAX_TOKEN_AGE_MINUTES) {
          unsubscribeMintOnHelius(mint);
        }
      }
    } catch (err) {
      console.error('⚠️ Error pruning expired subscriptions:', err.message);
    }
  }, SUB_PRUNE_INTERVAL_MS);

  setInterval(() => {
    try {
      const now = Date.now();
      let deletedCount = 0;

      for (const [mint, token] of tokens.entries()) {
        if (now - token.createdAt > MAX_TOKEN_RETENTION_MS) {
          unsubscribeMintOnHelius(mint);
          tokens.delete(mint);
          deletedCount++;
        }
      }

      console.log(
        `🧹 Memory cleanup: Removed ${deletedCount} expired tokens | Tracked: ${tokens.size} | Active Helius Subs: ${mintToSubId.size} | RPC Queue: ${rpcQueue.length} | Alerts Sent: ${alertedTokens.size}`
      );
    } catch (err) {
      console.error('⚠️ Error in memory cleanup:', err.message);
    }
  }, CLEANUP_INTERVAL_MS);
}

// ==========================================
// 13. حماية البوت من التوقف + خادم فحص الحالة للاستضافات السحابية
// ==========================================
process.on('uncaughtException', (err) => {
  console.error('🛡️ Uncaught Exception caught:', err.message);
});

process.on('unhandledRejection', (reason) => {
  console.error('🛡️ Unhandled Rejection caught:', reason);
});

if (process.env.PORT) {
  try {
    const server = http.createServer((req, res) => {
      res.writeHead(200, { 'Content-Type': 'application/json' });
      res.end(
        JSON.stringify({
          status: 'ok',
          trackedTokens: tokens.size,
          activeHeliusSubscriptions: mintToSubId.size,
          rpcQueueLength: rpcQueue.length,
          alertedCount: alertedTokens.size,
          uptimeSeconds: Math.floor(process.uptime()),
        })
      );
    });
    server.listen(process.env.PORT, () => {
      console.log(`🌐 Health check server listening on port ${process.env.PORT}`);
    });
  } catch (err) {
    console.error('⚠️ Unable to start health check server:', err.message);
  }
}

// ==========================================
// 14. نقطة انطلاق البوت
// ==========================================
async function startBot() {
  try {
    console.log('🚀 Starting bot (PumpPortal Discovery + Helius WebSocket Trades)...');
    await getSolPriceUsd();
    startMemoryCleanup();
    connectHeliusWs();
    connectPumpPortalWs();
  } catch (err) {
    console.error('❌ Startup error:', err.message);
  }
}

startBot();
