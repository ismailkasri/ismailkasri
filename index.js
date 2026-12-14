require('dotenv').config();
const WebSocket = require('ws');
const axios = require('axios');
const http = require('http');

// ==========================================
// 1. Configuration & Constants
// ==========================================
const TELEGRAM_BOT_TOKEN = process.env.TELEGRAM_BOT_TOKEN;
const TELEGRAM_CHAT_ID = process.env.TELEGRAM_CHAT_ID;
const HELIUS_API_KEY = process.env.HELIUS_API_KEY;

if (!TELEGRAM_BOT_TOKEN || !TELEGRAM_CHAT_ID || !HELIUS_API_KEY) {
  console.error('❌ Error: Missing required environment variables: TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID, HELIUS_API_KEY');
  process.exit(1);
}

const PORT = process.env.PORT || 10000;
const PUMP_WS_URL = 'wss://pumpportal.fun/api/data';
const HELIUS_WS_URL = `wss://mainnet.helius-rpc.com/?api-key=${HELIUS_API_KEY}`;
const HELIUS_RPC_URL = `https://mainnet.helius-rpc.com/?api-key=${HELIUS_API_KEY}`;

const SOL_MINT = 'So11111111111111111111111111111111111111112';
const JUPITER_PRICE_V2_BASE_URL = 'https://api.jup.ag/price/v2';
const JUPITER_PRICE_V3_BASE_URL = 'https://api.jup.ag/price/v3';
const RUGCHECK_BASE_URL = 'https://api.rugcheck.xyz/v1/tokens';

// Top 1 of 8 Batch & Safety Filter Thresholds
const MOMENTUM_WINDOW_MS = 3 * 60 * 1000;         // 3-minute sliding window
const PREFILTER_MIN_BUY_TXS = 8;                  // Candidate threshold: >= 8 buys in 3m
const MIN_UNIQUE_BUYERS = 8;                      // Safety filter: >= 8 unique wallets
const MAX_TOP10_PERCENT = 25;                     // Safety filter: Top 10 < 25%
const MAX_TOKEN_AGE_MINUTES = 45;                 // Max token age to evaluate

// RugCheck Liquidity & LP Thresholds
const MIN_LIQUIDITY_USD = 10000;                  // Reject if totalMarketLiquidity < $10,000
const MIN_LP_LOCKED_PCT = 90;                     // Reject migrated pools if lpLockedPct < 90%

// Batch & Sleep Timers
const MAX_BATCH_CHECKS = 8;                       // Inspect up to 8 candidate coins per batch
const BATCH_MAX_DURATION_MS = 5 * 60 * 1000;      // Max 5 minutes per batch cycle
const HARD_PAUSE_DURATION_MS = 20 * 60 * 1000;    // 20 minutes hard sleep after sending winner
const BATCH_REST_DURATION_MS = 3 * 60 * 1000;     // 3 minutes rest if no candidate passes

// Multiplier Tracker Settings (100% Free Jupiter API)
const MULTIPLIER_LEVELS = [1.5, 2, 3, 5, 8, 10, 15, 20, 50];
const MULTIPLIER_CHECK_INTERVAL_MS = 30 * 1000;
const MULTIPLIER_TRACK_DURATION_MS = 3 * 60 * 60 * 1000; // 3 hours
const JUPITER_BATCH_SIZE = 50;

// Helius RPC Rate Limiter (Max 4 RPS)
const HELIUS_MAX_RPS = 4;
const HELIUS_MIN_INTERVAL_MS = 260;

// Memory & Reconnect Settings
const RECONNECT_DELAY_MS = 5000;
const CLEANUP_INTERVAL_MS = 10 * 60 * 1000;
const SUB_PRUNE_INTERVAL_MS = 2 * 60 * 1000;
const MAX_TOKEN_RETENTION_MS = 60 * 60 * 1000;
const MAX_HELIUS_SUBSCRIPTIONS = 900;

// Solana Program IDs & Anchor Event Discriminators
const PUMP_PROGRAM_ID = '6EF8rrecthR5Dkzon8Nwu78hRvfCKubJ14M5uBEwF6P';
const PUMPSWAP_PROGRAM_ID = 'pAMMBay6oceH9fJKBRHGP5D4bD4sWpmSwMn52FMfXEA';
const RAYDIUM_V4_PROGRAM_ID = '675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8';
const RAYDIUM_CPMM_PROGRAM_ID = 'CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C';

const ANCHOR_CPI_EVENT_DISC = Buffer.from('e445a52e51cb9a1d', 'hex');
const PUMP_TRADE_EVENT_DISC = Buffer.from('bddb7fd34ee661ee', 'hex');
const PUMPSWAP_BUY_EVENT_DISC = Buffer.from([103, 244, 82, 31, 44, 245, 119, 119]);
const PUMPSWAP_SELL_EVENT_DISC = Buffer.from([62, 47, 55, 10, 165, 3, 220, 42]);

const KNOWN_DEX_PROGRAMS = new Set([
  PUMP_PROGRAM_ID,
  PUMPSWAP_PROGRAM_ID,
  RAYDIUM_V4_PROGRAM_ID,
  RAYDIUM_CPMM_PROGRAM_ID,
  'CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK',
  'LanMV9sAd7wArD4vJFi2qDdfnVhFxYSUg6eADduJ3uj',
  'LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo',
  'Eo7WjKq67rjJQSZxS6z3YkapzY3eMj6Xy8X5EQVn5UaB',
]);

const KNOWN_LP_AUTHORITIES = new Set([
  '5Q544fKrFoe6tsEbD7S8EmxGTJYAKtTVhAW5Q5pge4j1',
  '39azUYFWPz3VHgKCf3VChUwbpURdCHRxjWVowf5jUJjg',
]);

// In-Memory Stores & Batch State
const tokens = new Map();
const alertedTokens = new Set();
const trackedTokens = new Map();        // Multiplier tracker (runs continuously)

const batchCheckedMints = new Set();    // Inspected candidate mints in current batch (max 8)
const batchQualifiedCandidates = [];    // Qualified candidates competing for Top 1 SOL volume

let batchStartedAt = 0;
let batchTimeoutTimer = null;
let batchDeadlineReached = false;
let isFinalizingBatch = false;

let isSleeping = false;
let sleepUntil = 0;
let sleepReason = 'none';               // 'alert_pause_20m' | 'batch_rest_3m' | 'none'
let sleepTimer = null;

let isInspectingToken = false;
let isCheckingMultipliers = false;

// Helius RPC Queue State
const rpcQueue = [];
let isProcessingRpcQueue = false;
let lastRpcDispatchAt = 0;
let rpcRateLimitCooldownUntil = 0;
const recentRpcTimestamps = [];

// Helius WebSocket Subscription Maps
let rpcReqId = 1;
const pendingSubRequests = new Map();
const subIdToMint = new Map();
const mintToSubId = new Map();

// WebSocket Instances
let pumpWs = null;
let pumpReconnectTimer = null;
let pumpPingInterval = null;

let heliusWs = null;
let heliusReconnectTimer = null;
let heliusPingInterval = null;

// SOL Price Cache
let cachedSolPrice = { price: 0, updatedAt: 0 };

// ==========================================
// 2. Helper Functions
// ==========================================
const BASE58_ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';

function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

function getSleepRemainingMinutes() {
  if (!isSleeping || sleepUntil <= Date.now()) return 0;
  return Number(((sleepUntil - Date.now()) / 60000).toFixed(1));
}

function getBatchRemainingMinutes() {
  if (isSleeping || batchStartedAt <= 0) return 0;
  const remaining = BATCH_MAX_DURATION_MS - (Date.now() - batchStartedAt);
  return Math.max(0, Number((remaining / 60000).toFixed(1)));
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

function formatMultiplierMc(amount) {
  try {
    if (!Number.isFinite(amount) || amount <= 0) return '0';
    if (amount >= 1_000_000) return `${(amount / 1_000_000).toFixed(1)}M`;
    if (amount >= 1_000) return `${(amount / 1_000).toFixed(1)}K`;
    return `${amount.toFixed(0)}`;
  } catch (err) {
    return '0';
  }
}

function formatElapsedTime(alertTime) {
  try {
    const totalMinutes = Math.max(0, Math.floor((Date.now() - alertTime) / 60000));
    const hours = Math.floor(totalMinutes / 60);
    const minutes = totalMinutes % 60;
    if (hours > 0) {
      return `${hours}h:${minutes}m`;
    }
    return `${minutes}m`;
  } catch (err) {
    return '0m';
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
// 3. Batch Cycle, Sleep Control & Helius Subscriptions
// ==========================================
function subscribeMintOnHelius(mint) {
  try {
    if (isSleeping || batchDeadlineReached || isFinalizingBatch || !mint || alertedTokens.has(mint)) return;
    if (batchCheckedMints.has(mint) || batchCheckedMints.size >= MAX_BATCH_CHECKS) return;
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

function unsubscribeAllFromHelius() {
  try {
    const activeMints = [...mintToSubId.keys()];
    for (const mint of activeMints) {
      unsubscribeMintOnHelius(mint);
    }
    pendingSubRequests.clear();
    if (activeMints.length > 0) {
      console.log(`🧊 Unsubscribed ${activeMints.length} Helius streams to save credits.`);
    }
  } catch (err) {
    console.error('⚠️ Error in unsubscribeAllFromHelius:', err.message);
  }
}

function evictOldestSubscription() {
  try {
    for (const [, mint] of subIdToMint.entries()) {
      unsubscribeMintOnHelius(mint);
      return;
    }
  } catch (err) {
    console.error('⚠️ Error in evictOldestSubscription:', err.message);
  }
}

function startNewSearchCycle() {
  try {
    if (batchTimeoutTimer) {
      clearTimeout(batchTimeoutTimer);
      batchTimeoutTimer = null;
    }
    if (sleepTimer) {
      clearTimeout(sleepTimer);
      sleepTimer = null;
    }

    isSleeping = false;
    sleepUntil = 0;
    sleepReason = 'none';
    batchDeadlineReached = false;
    isFinalizingBatch = false;
    batchCheckedMints.clear();
    batchQualifiedCandidates.length = 0;
    batchStartedAt = Date.now();

    batchTimeoutTimer = setTimeout(() => {
      onBatchTimeout();
    }, BATCH_MAX_DURATION_MS);

    console.log(
      `🔥 Started new Top-1-of-${MAX_BATCH_CHECKS} batch cycle (max ${BATCH_MAX_DURATION_MS / 60000}m duration).`
    );
  } catch (err) {
    console.error('⚠️ Error in startNewSearchCycle:', err.message);
  }
}

function onBatchTimeout() {
  try {
    batchTimeoutTimer = null;
    if (isSleeping || isFinalizingBatch) return;

    batchDeadlineReached = true;
    console.log(
      `⏰ 5-minute batch deadline reached (${batchCheckedMints.size}/${MAX_BATCH_CHECKS} checked, ${batchQualifiedCandidates.length} qualified).`
    );

    if (!isInspectingToken) {
      finalizeBatch();
    }
  } catch (err) {
    console.error('⚠️ Error in onBatchTimeout:', err.message);
  }
}

function enterSleepMode(durationMs, reason) {
  try {
    if (batchTimeoutTimer) {
      clearTimeout(batchTimeoutTimer);
      batchTimeoutTimer = null;
    }

    isSleeping = true;
    sleepUntil = Date.now() + durationMs;
    sleepReason = reason;
    batchDeadlineReached = false;
    isFinalizingBatch = false;

    unsubscribeAllFromHelius();

    while (rpcQueue.length > 0) {
      const item = rpcQueue.shift();
      if (item && typeof item.resolve === 'function') {
        item.resolve(null);
      }
    }

    tokens.clear();
    batchCheckedMints.clear();
    batchQualifiedCandidates.length = 0;

    if (sleepTimer) {
      clearTimeout(sleepTimer);
    }

    const minutes = Math.round(durationMs / 60000);
    console.log(
      `😴 Sleep mode activated (${reason}) for ${minutes} minutes. Zero Helius RPC/WS credits will be used. Multiplier tracker remains active.`
    );

    sleepTimer = setTimeout(() => {
      sleepTimer = null;
      startNewSearchCycle();
    }, durationMs);
  } catch (err) {
    console.error('⚠️ Error in enterSleepMode:', err.message);
  }
}

// ==========================================
// 4. Free Jupiter Price API (SOL & Batch Token Prices)
// ==========================================
async function getSolPriceUsd() {
  try {
    const now = Date.now();
    if (cachedSolPrice.price > 0 && now - cachedSolPrice.updatedAt < 60 * 1000) {
      return cachedSolPrice.price;
    }

    try {
      const resV2 = await axios.get(`${JUPITER_PRICE_V2_BASE_URL}?ids=${SOL_MINT}`, { timeout: 5000 });
      const priceV2 = Number(resV2?.data?.data?.[SOL_MINT]?.price);
      if (priceV2 > 0) {
        cachedSolPrice = { price: priceV2, updatedAt: now };
        return priceV2;
      }
    } catch (_) {}

    try {
      const resV3 = await axios.get(`${JUPITER_PRICE_V3_BASE_URL}?ids=${SOL_MINT}`, { timeout: 5000 });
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

async function fetchBatchTokenPricesUsd(mints) {
  const priceMap = new Map();
  try {
    if (!Array.isArray(mints) || mints.length === 0) return priceMap;

    for (let i = 0; i < mints.length; i += JUPITER_BATCH_SIZE) {
      const chunk = mints.slice(i, i + JUPITER_BATCH_SIZE);
      const idsParam = chunk.join(',');
      let fetchedFromV2 = false;

      try {
        const resV2 = await axios.get(`${JUPITER_PRICE_V2_BASE_URL}?ids=${idsParam}`, {
          timeout: 7000,
        });
        const dataObj = resV2?.data?.data;
        if (dataObj && typeof dataObj === 'object') {
          for (const mint of chunk) {
            const p = Number(dataObj[mint]?.price);
            if (Number.isFinite(p) && p > 0) {
              priceMap.set(mint, p);
              fetchedFromV2 = true;
            }
          }
        }
      } catch (_) {}

      if (!fetchedFromV2) {
        try {
          const resV3 = await axios.get(`${JUPITER_PRICE_V3_BASE_URL}?ids=${idsParam}`, {
            timeout: 7000,
          });
          const dataObj = resV3?.data;
          if (dataObj && typeof dataObj === 'object') {
            for (const mint of chunk) {
              const p = Number(dataObj[mint]?.usdPrice);
              if (Number.isFinite(p) && p > 0) {
                priceMap.set(mint, p);
              }
            }
          }
        } catch (v3Err) {
          console.error('⚠️ Failed to fetch batch token prices from Jupiter:', v3Err.message);
        }
      }
    }
  } catch (err) {
    console.error('⚠️ Error in fetchBatchTokenPricesUsd:', err.message);
  }
  return priceMap;
}

// ==========================================
// 5. Free RugCheck API Liquidity & Safety Check
// ==========================================
async function checkRugCheckLiquidityAndSafety(token) {
  try {
    const mint = token.mint;
    const summaryUrl = `${RUGCHECK_BASE_URL}/${mint}/report/summary`;
    const summaryRes = await axios.get(summaryUrl, {
      headers: { Accept: 'application/json' },
      timeout: 8000,
    });

    const summary = summaryRes?.data || {};
    let risks = Array.isArray(summary.risks) ? summary.risks : [];
    let lpLockedPct =
      summary.lpLockedPct !== undefined && summary.lpLockedPct !== null
        ? Number(summary.lpLockedPct)
        : null;
    let totalMarketLiquidity =
      summary.totalMarketLiquidity !== undefined && summary.totalMarketLiquidity !== null
        ? Number(summary.totalMarketLiquidity)
        : null;

    // Fail fast if summary already contains a "danger" risk
    const summaryDanger = risks.find((r) => String(r?.level || '').toLowerCase() === 'danger');
    if (summaryDanger) {
      return {
        passed: false,
        reason: `RugCheck danger risk: ${summaryDanger.name || summaryDanger.description || 'Unknown'}`,
      };
    }

    // RugCheck /report/summary typically omits totalMarketLiquidity; fetch full /report if missing
    let reportMarkets = [];
    if (totalMarketLiquidity === null || !Number.isFinite(totalMarketLiquidity)) {
      const fullReportRes = await axios.get(`${RUGCHECK_BASE_URL}/${mint}/report`, {
        headers: { Accept: 'application/json' },
        timeout: 8000,
      });
      const fullReport = fullReportRes?.data || {};

      if (Number.isFinite(Number(fullReport.totalMarketLiquidity))) {
        totalMarketLiquidity = Number(fullReport.totalMarketLiquidity);
      }

      if (Array.isArray(fullReport.risks) && fullReport.risks.length > 0) {
        risks = fullReport.risks;
        const fullDanger = risks.find((r) => String(r?.level || '').toLowerCase() === 'danger');
        if (fullDanger) {
          return {
            passed: false,
            reason: `RugCheck danger risk: ${fullDanger.name || fullDanger.description || 'Unknown'}`,
          };
        }
      }

      if (Array.isArray(fullReport.markets)) {
        reportMarkets = fullReport.markets;
        if (lpLockedPct === null || !Number.isFinite(lpLockedPct)) {
          const marketWithLock = reportMarkets.find(
            (m) => m?.lp && Number.isFinite(Number(m.lp.lpLockedPct))
          );
          if (marketWithLock) {
            lpLockedPct = Number(marketWithLock.lp.lpLockedPct);
          }
        }
      }
    }

    // 1. Reject immediately if totalMarketLiquidity < $10,000
    if (!Number.isFinite(totalMarketLiquidity) || totalMarketLiquidity < MIN_LIQUIDITY_USD) {
      return {
        passed: false,
        reason: `Low liquidity ($${Number(totalMarketLiquidity || 0).toFixed(0)} < $${MIN_LIQUIDITY_USD})`,
      };
    }

    // 2. For migrated pools (Raydium / PumpSwap), require lpLockedPct >= 90% when reported
    const hasAmmMarket = reportMarkets.some((m) =>
      /raydium|pumpswap|pump_fun_amm|meteora|orca/i.test(String(m?.marketType || ''))
    );
    const isMigratedPool = Boolean(token.migrated || hasAmmMarket);

    if (
      isMigratedPool &&
      lpLockedPct !== null &&
      Number.isFinite(lpLockedPct) &&
      lpLockedPct < MIN_LP_LOCKED_PCT
    ) {
      return {
        passed: false,
        reason: `Low LP lock/burn (${lpLockedPct.toFixed(1)}% < ${MIN_LP_LOCKED_PCT}%)`,
      };
    }

    return {
      passed: true,
      totalMarketLiquidity,
      lpLockedPct,
      isMigratedPool,
    };
  } catch (err) {
    return {
      passed: false,
      reason: `RugCheck API error: ${err.message}`,
    };
  }
}

// ==========================================
// 6. Helius RPC Rate Limiter Queue (Max 4 RPS)
// ==========================================
async function executeHeliusRpc(method, params) {
  try {
    if (isSleeping) return null;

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
      if (isSleeping) {
        const item = rpcQueue.shift();
        if (item) item.resolve(null);
        continue;
      }

      const now = Date.now();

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

      if (isSleeping || (typeof item.shouldExecute === 'function' && !item.shouldExecute())) {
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
  const { shouldExecute = null } = options;

  return new Promise((resolve) => {
    try {
      if (isSleeping) {
        resolve(null);
        return;
      }

      rpcQueue.push({
        method,
        params,
        shouldExecute,
        resolve,
      });

      processRpcQueue();
    } catch (err) {
      console.error(`⚠️ Error enqueuing Helius RPC (${method}):`, err.message);
      resolve(null);
    }
  });
}

// ==========================================
// 7. Transaction Inspection & Holder Security Analysis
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

function classifyLogNotification(logs, expectedMint, token) {
  let isBuySignal = false;

  try {
    if (!Array.isArray(logs)) return false;

    for (const line of logs) {
      if (typeof line !== 'string') continue;

      if (
        line.includes(RAYDIUM_V4_PROGRAM_ID) ||
        line.includes(RAYDIUM_CPMM_PROGRAM_ID)
      ) {
        if (line.includes('Instruction: Swap') || line.includes('ray_log')) {
          isBuySignal = true;
        }
      }

      if (!line.startsWith('Program data: ')) continue;

      const b64 = line.slice(14).trim();
      const buf = Buffer.from(b64, 'base64');

      // 1) Pump.fun TradeEvent
      const pumpOffset = matchEventDiscriminator(buf, PUMP_TRADE_EVENT_DISC);
      if (pumpOffset !== -1 && buf.length >= pumpOffset + 105) {
        const mint = encodeBase58(buf.subarray(pumpOffset, pumpOffset + 32));
        if (mint === expectedMint) {
          const isBuy = buf.readUInt8(pumpOffset + 48) !== 0;
          const user = encodeBase58(buf.subarray(pumpOffset + 49, pumpOffset + 81));
          const virtualSolReserves = buf.readBigUInt64LE(pumpOffset + 89);
          const virtualTokenReserves = buf.readBigUInt64LE(pumpOffset + 97);

          if (virtualSolReserves > 0n && virtualTokenReserves > 0n) {
            const vSol = Number(virtualSolReserves) / 1e9;
            const vTokens = Number(virtualTokenReserves) / 1e6;
            if (vTokens > 0) {
              token.marketCapSol = (vSol / vTokens) * 1_000_000_000;
            }
          }

          if (isBuy) {
            isBuySignal = true;
          } else if (token.dev && user === token.dev) {
            token.devSold = true;
          }
        }
        continue;
      }

      // 2) PumpSwap BuyEvent
      const psBuyOffset = matchEventDiscriminator(buf, PUMPSWAP_BUY_EVENT_DISC);
      if (psBuyOffset !== -1 && buf.length >= psBuyOffset + 176) {
        const poolBaseReserves = buf.readBigUInt64LE(psBuyOffset + 40);
        const poolQuoteReserves = buf.readBigUInt64LE(psBuyOffset + 48);

        if (poolQuoteReserves > 0n && poolBaseReserves > 0n) {
          const qSol = Number(poolQuoteReserves) / 1e9;
          const bTokens = Number(poolBaseReserves) / 1e6;
          if (bTokens > 0) {
            token.marketCapSol = (qSol / bTokens) * 1_000_000_000;
          }
        }

        isBuySignal = true;
        continue;
      }

      // 3) PumpSwap SellEvent
      const psSellOffset = matchEventDiscriminator(buf, PUMPSWAP_SELL_EVENT_DISC);
      if (psSellOffset !== -1) {
        return false;
      }
    }
  } catch (err) {
    console.error('⚠️ Error in classifyLogNotification:', err.message);
  }

  return isBuySignal;
}

async function fetchAndParseTransaction(signature, token, timestamp) {
  try {
    if (isSleeping) return null;

    if (token.inspectedTxs.has(signature)) {
      return token.inspectedTxs.get(signature);
    }

    const tx = await heliusRpcCall(
      'getTransaction',
      [
        signature,
        { encoding: 'jsonParsed', maxSupportedTransactionVersion: 0, commitment: 'confirmed' },
      ],
      {
        shouldExecute: () => !isSleeping && !alertedTokens.has(token.mint),
      }
    );

    if (!tx || tx.meta?.err) {
      const invalid = { timestamp, isBuy: false, solAmount: 0, trader: null };
      token.inspectedTxs.set(signature, invalid);
      return invalid;
    }

    const accountKeys = tx.transaction?.message?.accountKeys || [];
    let signerIdx = accountKeys.findIndex((k) => typeof k === 'object' && k.signer);
    if (signerIdx === -1) signerIdx = 0;

    const signerEntry = accountKeys[signerIdx];
    const trader = typeof signerEntry === 'string' ? signerEntry : signerEntry?.pubkey || null;
    if (!trader) {
      const invalid = { timestamp, isBuy: false, solAmount: 0, trader: null };
      token.inspectedTxs.set(signature, invalid);
      return invalid;
    }

    const preSol = tx.meta?.preBalances?.[signerIdx] || 0;
    const postSol = tx.meta?.postBalances?.[signerIdx] || 0;
    const fee = tx.meta?.fee || 0;
    const nativeSolSpent = Math.max(0, (preSol - postSol - fee) / 1e9);

    const preTokens = tx.meta?.preTokenBalances || [];
    const postTokens = tx.meta?.postTokenBalances || [];

    let preTokenAmt = 0;
    let postTokenAmt = 0;
    let preWsolAmt = 0;
    let postWsolAmt = 0;

    for (const pre of preTokens) {
      if (pre.owner !== trader) continue;
      if (pre.mint === token.mint) {
        preTokenAmt += Number(pre?.uiTokenAmount?.uiAmount) || 0;
      } else if (pre.mint === SOL_MINT) {
        preWsolAmt += Number(pre?.uiTokenAmount?.uiAmount) || 0;
      }
    }

    for (const post of postTokens) {
      if (post.owner !== trader) continue;
      if (post.mint === token.mint) {
        postTokenAmt += Number(post?.uiTokenAmount?.uiAmount) || 0;
      } else if (post.mint === SOL_MINT) {
        postWsolAmt += Number(post?.uiTokenAmount?.uiAmount) || 0;
      }
    }

    const tokenDelta = postTokenAmt - preTokenAmt;
    const wsolSpent = Math.max(0, preWsolAmt - postWsolAmt);
    const solSpent = wsolSpent > 0.001 && nativeSolSpent < 0.005 ? wsolSpent : nativeSolSpent;

    if (tokenDelta < 0 && token.dev && trader === token.dev) {
      token.devSold = true;
    }

    const parsed = {
      timestamp,
      isBuy: tokenDelta > 0 && solSpent > 0.001,
      solAmount: tokenDelta > 0 ? solSpent : 0,
      trader,
    };

    token.inspectedTxs.set(signature, parsed);
    return parsed;
  } catch (err) {
    console.error(`⚠️ Error in fetchAndParseTransaction (${signature}):`, err.message);
    return null;
  }
}

async function analyzeTopHolders(token) {
  try {
    if (isSleeping) return null;

    const [largestResult, supplyResult] = await Promise.all([
      heliusRpcCall('getTokenLargestAccounts', [token.mint]),
      heliusRpcCall('getTokenSupply', [token.mint]),
    ]);

    const accounts = largestResult?.value;
    if (!Array.isArray(accounts) || accounts.length === 0) {
      return null;
    }

    const totalSupply = Number(supplyResult?.value?.uiAmount) || 1_000_000_000;
    const candidateAccounts = accounts.slice(0, 15);
    const tokenAccountAddresses = candidateAccounts.map((acc) => acc.address);

    const tokenAccountsInfo = await heliusRpcCall('getMultipleAccounts', [
      tokenAccountAddresses,
      { encoding: 'jsonParsed' },
    ]);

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
      const ownersMeta = await heliusRpcCall('getMultipleAccounts', [
        uniqueOwners,
        { encoding: 'base64', dataSlice: { offset: 0, length: 0 } },
      ]);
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
// 8. Telegram Alerts & Free 30s Multiplier Tracker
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
      rugCheck,
      batchCheckedCount,
      batchQualifiedCount,
    } = data;

    const safeName = escapeHtml(token.name || 'Unknown Token');
    const safeSymbol = escapeHtml(token.symbol || 'UNKNOWN');
    const mint = token.mint;

    const devStatus = token.devSold ? '✅ (Sold)' : '⚠️ (Holding)';
    const stageBadge = token.migrated ? `🔄 Migrated (${escapeHtml(token.pool)})` : '⚡ Pump.fun Curve';

    const topHoldersDetails = holderAnalysis.holders
      .map((h) => `${h.percent.toFixed(1)}%`)
      .join(' | ');

    let lpStatusLabel = '🔥 Burned / Safe';
    if (rugCheck.lpLockedPct !== null && Number.isFinite(rugCheck.lpLockedPct) && rugCheck.lpLockedPct >= MIN_LP_LOCKED_PCT) {
      lpStatusLabel = `🔥 Burned / Locked ${rugCheck.lpLockedPct.toFixed(0)}%`;
    } else if (!rugCheck.isMigratedPool) {
      lpStatusLabel = '⚡ Pump.fun Curve / Safe';
    }

    const liquidityDisplay = `$${formatMultiplierMc(rugCheck.totalMarketLiquidity)} (${lpStatusLabel})`;

    const message = [
      `🏆 <b>TOP 1 OF ${batchCheckedCount} BATCH WINNER: ${safeName} ($${safeSymbol})</b>`,
      `📌 <i>${stageBadge} • Best of ${batchQualifiedCount} qualified</i>`,
      ``,
      `💰 <b>Buy Volume (Last 3m):</b> <code>${buyVolumeSol.toFixed(2)} SOL</code>`,
      `📊 <b>Buy Txs:</b> <code>${buyCount}</code> | 👛 <b>Unique Buyers:</b> <code>${uniqueBuyersCount}</code>`,
      `💎 <b>Market Cap (MC):</b> <code>${formatUsd(marketCapUsd)}</code>`,
      `💧 <b>Liquidity:</b> <code>${liquidityDisplay}</code>`,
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
    const response = await axios.post(
      url,
      {
        chat_id: TELEGRAM_CHAT_ID,
        text: message,
        parse_mode: 'HTML',
        disable_web_page_preview: true,
      },
      { timeout: 8000 }
    );

    const messageId = response?.data?.result?.message_id || null;
    console.log(`✅ Winner alert sent for ${token.symbol} (${mint}) [msg_id: ${messageId}]`);
    return messageId;
  } catch (err) {
    console.error(
      '❌ Failed to send Telegram message:',
      err.response?.data?.description || err.message
    );
    return null;
  }
}

async function sendMultiplierReply(mint, tracker, multiplier, currentMC) {
  try {
    const elapsed = formatElapsedTime(tracker.alertTime);
    const safeSymbol = escapeHtml(tracker.symbol || 'UNKNOWN');
    const text = `$${safeSymbol} ${multiplier.toFixed(1)}x 💹 ${formatMultiplierMc(tracker.initialMC)} ↗️ ${formatMultiplierMc(currentMC)} in ${elapsed}`;

    const url = `https://api.telegram.org/bot${TELEGRAM_BOT_TOKEN}/sendMessage`;
    await axios.post(
      url,
      {
        chat_id: TELEGRAM_CHAT_ID,
        text,
        parse_mode: 'HTML',
        reply_to_message_id: tracker.messageId,
        allow_sending_without_reply: true,
        disable_web_page_preview: true,
      },
      { timeout: 8000 }
    );

    console.log(`🚀 Multiplier alert sent: $${tracker.symbol} ${multiplier.toFixed(1)}x (${mint})`);
    return true;
  } catch (err) {
    console.error(
      `❌ Failed to send multiplier reply for $${tracker.symbol} (${mint}):`,
      err.response?.data?.description || err.message
    );
    return false;
  }
}

async function checkAllMultipliers() {
  if (isCheckingMultipliers) return;
  isCheckingMultipliers = true;

  try {
    const now = Date.now();
    const activeMints = [];

    for (const [mint, tracker] of trackedTokens.entries()) {
      if (now - tracker.alertTime >= MULTIPLIER_TRACK_DURATION_MS) {
        trackedTokens.delete(mint);
        console.log(`⏹️ Multiplier tracking ended (3h limit) for $${tracker.symbol} (${mint})`);
      } else {
        activeMints.push(mint);
      }
    }

    if (activeMints.length === 0) return;

    const pricesMap = await fetchBatchTokenPricesUsd(activeMints);
    if (pricesMap.size === 0) return;

    for (const mint of activeMints) {
      const tracker = trackedTokens.get(mint);
      if (!tracker || tracker.initialMC <= 0) continue;

      const currentPrice = pricesMap.get(mint);
      if (!currentPrice || currentPrice <= 0) continue;

      const currentMC = currentPrice * 1_000_000_000;

      let targetLevel = null;
      for (const level of MULTIPLIER_LEVELS) {
        if (level > tracker.lastMultiplier && currentMC >= tracker.initialMC * level) {
          targetLevel = level;
        }
      }

      if (targetLevel !== null) {
        const sent = await sendMultiplierReply(mint, tracker, targetLevel, currentMC);
        if (sent) {
          tracker.lastMultiplier = targetLevel;
        }
        await sleep(300);
      }
    }
  } catch (err) {
    console.error('⚠️ Error in checkAllMultipliers:', err.message);
  } finally {
    isCheckingMultipliers = false;
  }
}

function startMultiplierTracker() {
  setInterval(() => {
    checkAllMultipliers();
  }, MULTIPLIER_CHECK_INTERVAL_MS);
  console.log('📈 Free multiplier tracker started (30s Jupiter batch interval, always active)');
}

// ==========================================
// 9. Top 1 of 8 Batch Evaluation & RugCheck Finalization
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

async function resolveCurrentMarketCapUsd(token) {
  try {
    const solPriceUsd = await getSolPriceUsd();
    const mcSol = calculateMarketCapSol(token);
    if (mcSol > 0 && solPriceUsd > 0) {
      return mcSol * solPriceUsd;
    }

    const pricesMap = await fetchBatchTokenPricesUsd([token.mint]);
    const tokenPriceUsd = pricesMap.get(token.mint);
    if (tokenPriceUsd > 0) {
      return tokenPriceUsd * 1_000_000_000;
    }
    return 0;
  } catch (err) {
    return 0;
  }
}

async function finalizeBatch() {
  if (isSleeping || isFinalizingBatch) return;
  isFinalizingBatch = true;

  try {
    if (batchTimeoutTimer) {
      clearTimeout(batchTimeoutTimer);
      batchTimeoutTimer = null;
    }

    unsubscribeAllFromHelius();

    const checkedCount = batchCheckedMints.size;
    const qualifiedCount = batchQualifiedCandidates.length;

    if (qualifiedCount === 0) {
      console.log(
        `📉 Batch complete (${checkedCount}/${MAX_BATCH_CHECKS} inspected): 0 tokens passed safety filters (< ${MAX_TOP10_PERCENT}% Top 10 & >= ${MIN_UNIQUE_BUYERS} buyers). Resting for 3 minutes...`
      );
      enterSleepMode(BATCH_REST_DURATION_MS, 'batch_rest_3m');
      return;
    }

    // Sort candidates by highest SOL buy volume descending
    batchQualifiedCandidates.sort((a, b) => b.buyVolumeSol - a.buyVolumeSol);

    // Validate top candidates sequentially via RugCheck (fall back to 2nd/3rd best if rejected)
    let winner = null;
    let winnerRugCheck = null;

    for (let i = 0; i < batchQualifiedCandidates.length; i++) {
      const candidate = batchQualifiedCandidates[i];
      const rugCheck = await checkRugCheckLiquidityAndSafety(candidate.token);

      if (!rugCheck.passed) {
        console.log(
          `🚫 RugCheck rejected #${i + 1} candidate $${candidate.token.symbol} (${candidate.token.mint}): ${rugCheck.reason}`
        );
        await sleep(300);
        continue;
      }

      winner = candidate;
      winnerRugCheck = rugCheck;
      break;
    }

    if (!winner || !winnerRugCheck) {
      console.log(
        `📉 Batch complete (${checkedCount}/${MAX_BATCH_CHECKS} inspected): All ${qualifiedCount} qualified candidates failed RugCheck liquidity/safety filters. Resting for 3 minutes...`
      );
      enterSleepMode(BATCH_REST_DURATION_MS, 'rugcheck_rest_3m');
      return;
    }

    const winnerToken = winner.token;

    console.log(
      `🏆 Batch Winner Selected: $${winnerToken.symbol} (${winnerToken.mint}) | Vol: ${winner.buyVolumeSol.toFixed(2)} SOL | Liq: $${winnerRugCheck.totalMarketLiquidity.toFixed(0)}`
    );

    const marketCapUsd = await resolveCurrentMarketCapUsd(winnerToken);
    const currentAgeMinutes = (Date.now() - winnerToken.createdAt) / (60 * 1000);

    const messageId = await sendTelegramAlert({
      token: winnerToken,
      buyVolumeSol: winner.buyVolumeSol,
      buyCount: winner.buyCount,
      uniqueBuyersCount: winner.uniqueBuyersCount,
      marketCapUsd,
      ageMinutes: currentAgeMinutes,
      holderAnalysis: winner.holderAnalysis,
      rugCheck: winnerRugCheck,
      batchCheckedCount: checkedCount,
      batchQualifiedCount: qualifiedCount,
    });

    if (messageId) {
      alertedTokens.add(winnerToken.mint);

      if (marketCapUsd > 0) {
        trackedTokens.set(winnerToken.mint, {
          messageId,
          symbol: winnerToken.symbol || 'UNKNOWN',
          initialMC: marketCapUsd,
          alertTime: Date.now(),
          lastMultiplier: 1,
        });
      }

      // Hard Pause: Stop all Helius monitoring & checks for 20 minutes
      enterSleepMode(HARD_PAUSE_DURATION_MS, 'alert_pause_20m');
    } else {
      enterSleepMode(BATCH_REST_DURATION_MS, 'telegram_error_rest_3m');
    }
  } catch (err) {
    console.error('⚠️ Error in finalizeBatch:', err.message);
    enterSleepMode(BATCH_REST_DURATION_MS, 'batch_error_rest_3m');
  } finally {
    isFinalizingBatch = false;
  }
}

function triggerNextWaitingCandidate() {
  try {
    if (isSleeping || batchDeadlineReached || isFinalizingBatch || isInspectingToken) return;
    if (batchCheckedMints.size >= MAX_BATCH_CHECKS) return;

    const now = Date.now();
    for (const [mint, token] of tokens.entries()) {
      if (alertedTokens.has(mint) || batchCheckedMints.has(mint)) continue;
      if ((now - token.createdAt) / 60000 >= MAX_TOKEN_AGE_MINUTES) continue;

      token.recentBuyTxs = token.recentBuyTxs.filter((tx) => now - tx.timestamp <= MOMENTUM_WINDOW_MS);
      if (token.recentBuyTxs.length >= PREFILTER_MIN_BUY_TXS) {
        evaluateTokenCandidate(token);
        break;
      }
    }
  } catch (err) {
    console.error('⚠️ Error in triggerNextWaitingCandidate:', err.message);
  }
}

async function evaluateTokenCandidate(token) {
  const mint = token?.mint;
  if (!mint) return;

  if (
    isSleeping ||
    batchDeadlineReached ||
    isFinalizingBatch ||
    isInspectingToken ||
    alertedTokens.has(mint) ||
    batchCheckedMints.has(mint) ||
    batchCheckedMints.size >= MAX_BATCH_CHECKS
  ) {
    return;
  }

  const now = Date.now();
  const ageMinutes = (now - token.createdAt) / (60 * 1000);
  if (ageMinutes >= MAX_TOKEN_AGE_MINUTES) {
    unsubscribeMintOnHelius(mint);
    return;
  }

  token.recentBuyTxs = token.recentBuyTxs.filter((tx) => now - tx.timestamp <= MOMENTUM_WINDOW_MS);
  if (token.recentBuyTxs.length < PREFILTER_MIN_BUY_TXS) return;

  isInspectingToken = true;
  batchCheckedMints.add(mint);
  unsubscribeMintOnHelius(mint);

  const checkNumber = batchCheckedMints.size;

  try {
    console.log(
      `🔍 [Batch ${checkNumber}/${MAX_BATCH_CHECKS}] Inspecting ${token.symbol} (${mint}) with ${token.recentBuyTxs.length} buy logs in 3m...`
    );

    const txResults = await Promise.all(
      token.recentBuyTxs.map((tx) => fetchAndParseTransaction(tx.signature, token, tx.timestamp))
    );

    if (isSleeping) return;

    const cutoff = Date.now() - MOMENTUM_WINDOW_MS;
    const validBuys = txResults.filter(
      (tx) => tx && tx.isBuy && tx.solAmount > 0 && tx.timestamp >= cutoff
    );

    const exactBuyVolumeSol = validBuys.reduce((sum, tx) => sum + tx.solAmount, 0);
    const uniqueBuyers = new Set(validBuys.map((tx) => tx.trader).filter(Boolean));

    if (uniqueBuyers.size < MIN_UNIQUE_BUYERS) {
      console.log(
        `⏭️ [Batch ${checkNumber}/${MAX_BATCH_CHECKS}] Rejected ${token.symbol} (${mint}): Unique Buyers = ${uniqueBuyers.size} (req >= ${MIN_UNIQUE_BUYERS}) | Volume = ${exactBuyVolumeSol.toFixed(2)} SOL`
      );
      return;
    }

    const holderAnalysis = await analyzeTopHolders(token);
    if (!holderAnalysis) {
      console.log(`⚠️ [Batch ${checkNumber}/${MAX_BATCH_CHECKS}] Skipped ${token.symbol} (${mint}): Unable to fetch top holders data`);
      return;
    }

    if (holderAnalysis.top10Percent >= MAX_TOP10_PERCENT) {
      console.log(
        `🚫 [Batch ${checkNumber}/${MAX_BATCH_CHECKS}] Security rejected ${token.symbol} (${mint}): Top 10 = ${holderAnalysis.top10Percent.toFixed(2)}% (req < ${MAX_TOP10_PERCENT}%)`
      );
      return;
    }

    batchQualifiedCandidates.push({
      token,
      buyVolumeSol: exactBuyVolumeSol,
      buyCount: validBuys.length,
      uniqueBuyersCount: uniqueBuyers.size,
      holderAnalysis,
    });

    console.log(
      `✅ [Batch ${checkNumber}/${MAX_BATCH_CHECKS}] Qualified ${token.symbol} (${mint}): Volume = ${exactBuyVolumeSol.toFixed(2)} SOL | Buyers = ${uniqueBuyers.size} | Top 10 = ${holderAnalysis.top10Percent.toFixed(2)}%`
    );
  } catch (err) {
    console.error(`⚠️ Error in evaluateTokenCandidate (${mint}):`, err.message);
  } finally {
    isInspectingToken = false;

    if (!isSleeping && !isFinalizingBatch) {
      if (batchDeadlineReached || batchCheckedMints.size >= MAX_BATCH_CHECKS) {
        finalizeBatch();
      } else {
        setImmediate(() => triggerNextWaitingCandidate());
      }
    }
  }
}

// ==========================================
// 10. PumpPortal Message Handlers (Discovery & Migration Only)
// ==========================================
function handleTokenCreate(data) {
  try {
    if (isSleeping || batchDeadlineReached || batchCheckedMints.size >= MAX_BATCH_CHECKS) return;

    const mint = data.mint;
    if (!mint || alertedTokens.has(mint) || batchCheckedMints.has(mint)) return;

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
        recentBuyTxs: [],
        seenSignatures: new Set(),
        inspectedTxs: new Map(),
      };

      const initialSol = Number(data.solAmount) || 0;
      if (initialSol > 0 && data.signature) {
        newToken.seenSignatures.add(data.signature);
        newToken.recentBuyTxs.push({
          signature: data.signature,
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
    if (isSleeping || batchDeadlineReached || batchCheckedMints.size >= MAX_BATCH_CHECKS) return;

    const mint = data.mint;
    if (!mint || alertedTokens.has(mint) || batchCheckedMints.has(mint)) return;

    const now = Date.now();
    const poolName = data.pool || 'PumpSwap/Raydium';

    if (tokens.has(mint)) {
      const token = tokens.get(mint);
      token.migrated = true;
      token.pool = poolName;
      if ((now - token.createdAt) / 60000 < MAX_TOKEN_AGE_MINUTES) {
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
        recentBuyTxs: [],
        seenSignatures: new Set(),
        inspectedTxs: new Map(),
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

    if (isSleeping || batchDeadlineReached) return;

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
// 11. Helius WebSocket Message Handler (Buy Counter Only)
// ==========================================
function handleHeliusMessage(rawMessage) {
  try {
    const msg = JSON.parse(rawMessage.toString());

    if (msg.id && pendingSubRequests.has(msg.id)) {
      const mint = pendingSubRequests.get(msg.id);
      pendingSubRequests.delete(msg.id);

      if (typeof msg.result === 'number') {
        if (isSleeping || batchDeadlineReached || isFinalizingBatch) {
          sendHeliusWsPayload({
            jsonrpc: '2.0',
            id: rpcReqId++,
            method: 'logsUnsubscribe',
            params: [msg.result],
          });
          return;
        }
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
      if (
        !token ||
        isSleeping ||
        batchDeadlineReached ||
        isFinalizingBatch ||
        alertedTokens.has(mint) ||
        batchCheckedMints.has(mint) ||
        batchCheckedMints.size >= MAX_BATCH_CHECKS
      ) {
        unsubscribeMintOnHelius(mint);
        return;
      }

      const { signature, err: txErr, logs } = msg.params.result.value;
      if (txErr || !signature) return;

      if (token.seenSignatures.has(signature)) return;
      token.seenSignatures.add(signature);
      if (token.seenSignatures.size > 500) {
        const firstKey = token.seenSignatures.values().next().value;
        token.seenSignatures.delete(firstKey);
      }

      const isBuySignal = classifyLogNotification(logs, mint, token);
      if (!isBuySignal) return;

      const now = Date.now();
      token.recentBuyTxs.push({ signature, timestamp: now });
      token.recentBuyTxs = token.recentBuyTxs.filter((tx) => now - tx.timestamp <= MOMENTUM_WINDOW_MS);

      if (token.recentBuyTxs.length >= PREFILTER_MIN_BUY_TXS) {
        evaluateTokenCandidate(token);
      }
    }
  } catch (err) {
    console.error('⚠️ Error in handleHeliusMessage:', err.message);
  }
}

// ==========================================
// 12. WebSocket Connections & Auto-Reconnect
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

    console.log('🔌 Connecting to Helius WebSocket (Buy Counter)...');
    heliusWs = new WebSocket(HELIUS_WS_URL);

    heliusWs.on('open', () => {
      try {
        console.log('🟢 Connected successfully to Helius WebSocket');

        if (!isSleeping && !batchDeadlineReached && batchCheckedMints.size < MAX_BATCH_CHECKS) {
          const now = Date.now();
          for (const [mint, token] of tokens.entries()) {
            if (
              !alertedTokens.has(mint) &&
              !batchCheckedMints.has(mint) &&
              (now - token.createdAt) / 60000 < MAX_TOKEN_AGE_MINUTES
            ) {
              subscribeMintOnHelius(mint);
            }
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
// 13. Memory Cleanup & Subscription Pruning
// ==========================================
function startMemoryCleanup() {
  setInterval(() => {
    try {
      if (isSleeping) {
        if (mintToSubId.size > 0) unsubscribeAllFromHelius();
        return;
      }

      const now = Date.now();
      for (const mint of mintToSubId.keys()) {
        const token = tokens.get(mint);
        if (
          !token ||
          alertedTokens.has(mint) ||
          batchCheckedMints.has(mint) ||
          (now - token.createdAt) / 60000 >= MAX_TOKEN_AGE_MINUTES
        ) {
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

      const statusLabel = isSleeping
        ? `Sleeping (${sleepReason}, ${getSleepRemainingMinutes()}m left)`
        : `Batch Hunting (Checked: ${batchCheckedMints.size}/${MAX_BATCH_CHECKS}, Qualified: ${batchQualifiedCandidates.length}, ${getBatchRemainingMinutes()}m left)`;

      console.log(
        `🧹 Memory cleanup [${statusLabel}]: Removed ${deletedCount} expired | Discovered: ${tokens.size} | Multiplier Tracked: ${trackedTokens.size} | Helius Subs: ${mintToSubId.size} | RPC Queue: ${rpcQueue.length} | Alerts Sent: ${alertedTokens.size}`
      );
    } catch (err) {
      console.error('⚠️ Error in memory cleanup:', err.message);
    }
  }, CLEANUP_INTERVAL_MS);
}

// ==========================================
// 14. Process Protection & Keep-Alive HTTP Server (Render)
// ==========================================
process.on('uncaughtException', (err) => {
  console.error('🛡️ Uncaught Exception caught:', err.message);
});

process.on('unhandledRejection', (reason) => {
  console.error('🛡️ Unhandled Rejection caught:', reason);
});

try {
  const server = http.createServer((req, res) => {
    res.writeHead(200, { 'Content-Type': 'application/json' });
    res.end(
      JSON.stringify({
        status: 'ok',
        chain: 'Solana',
        isSleeping,
        sleepReason,
        sleepRemainingMinutes: getSleepRemainingMinutes(),
        batchChecksUsed: batchCheckedMints.size,
        maxBatchChecks: MAX_BATCH_CHECKS,
        batchQualifiedCount: batchQualifiedCandidates.length,
        batchRemainingMinutes: getBatchRemainingMinutes(),
        discoveredTokens: tokens.size,
        trackedMultipliers: trackedTokens.size,
        activeHeliusSubscriptions: mintToSubId.size,
        rpcQueueLength: rpcQueue.length,
        alertedCount: alertedTokens.size,
        uptimeSeconds: Math.floor(process.uptime()),
      })
    );
  });

  server.listen(PORT, () => {
    console.log(`🌐 Keep-alive HTTP server listening on port ${PORT}`);
  });
} catch (err) {
  console.error('⚠️ Unable to start HTTP server:', err.message);
}

// ==========================================
// 15. Start Bot
// ==========================================
async function startBot() {
  try {
    console.log('🚀 Starting Top-1-of-8 Batch Solana Sniper Bot (with RugCheck Liquidity Filter & 20m hard sleep)...');
    await getSolPriceUsd();
    startMemoryCleanup();
    startMultiplierTracker();
    startNewSearchCycle();
    connectHeliusWs();
    connectPumpPortalWs();
  } catch (err) {
    console.error('❌ Startup error:', err.message);
  }
}

startBot();
