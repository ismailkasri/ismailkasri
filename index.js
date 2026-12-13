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
  console.error('❌ خطأ: تأكد من ضبط المتغيرات البيئية: TELEGRAM_BOT_TOKEN و TELEGRAM_CHAT_ID و HELIUS_API_KEY');
  process.exit(1);
}

const PUMP_WS_URL = 'wss://pumpportal.fun/api/data';
const HELIUS_RPC_URL = `https://mainnet.helius-rpc.com/?api-key=${HELIUS_API_KEY}`;
const SOL_MINT = 'So11111111111111111111111111111111111111112';
const JUPITER_PRICE_V2_URL = `https://api.jup.ag/price/v2?ids=${SOL_MINT}`;
const JUPITER_PRICE_V3_URL = `https://api.jup.ag/price/v3?ids=${SOL_MINT}`;

// معايير الفلترة
const MIN_BUY_VOLUME_SOL = 60;             // الحد الأدنى لحجم الشراء خلال 3 دقائق
const MOMENTUM_WINDOW_MS = 3 * 60 * 1000;  // نافذة 3 دقائق
const MIN_UNIQUE_BUYERS = 20;              // الحد الأدنى لعدد المحافظ المشترية المختلفة
const MAX_TOKEN_AGE_MINUTES = 45;          // الحد الأقصى لعمر العملة بالدقائق
const MAX_TOP10_PERCENT = 28;              // الحد الأقصى لنسبة أكبر 10 حاملين

// إدارة الذاكرة وإعادة الاتصال
const RECONNECT_DELAY_MS = 5000;           // إعادة الاتصال كل 5 ثوانٍ
const CLEANUP_INTERVAL_MS = 10 * 60 * 1000;// تنظيف الذاكرة كل 10 دقائق
const MAX_TOKEN_RETENTION_MS = 60 * 60 * 1000; // حذف العملات الأقدم من ساعة
const SECURITY_CHECK_COOLDOWN_MS = 15 * 1000;  // مهلة قبل إعادة فحص عملة مرفوضة أمنياً

// برامج السيولة ومنصات التداول المعروفة على سولانا (لاستبعاد محافظ الـ LP والـ Bonding Curve)
const KNOWN_DEX_PROGRAMS = new Set([
  '6EF8rrecthR5Dkzon8Nwu78hRvfCKubJ14M5uBEwF6P', // Pump.fun Bonding Curve Program
  'pAMMBay6oceH9fJKBRHGP5D4bD4sWpmSwMn52FMfXEA', // PumpSwap AMM
  '675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8', // Raydium Liquidity Pool V4
  'CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C', // Raydium CPMM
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

let ws = null;
let reconnectTimer = null;
let pingInterval = null;

// كاش سعر SOL
let cachedSolPrice = { price: 0, updatedAt: 0 };

// ==========================================
// 2. دوال مساعدة (Formatting & Helpers)
// ==========================================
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

function sendWsPayload(payload) {
  try {
    if (ws && ws.readyState === WebSocket.OPEN) {
      ws.send(JSON.stringify(payload));
    }
  } catch (err) {
    console.error('⚠️ خطأ أثناء إرسال رسالة عبر WebSocket:', err.message);
  }
}

// ==========================================
// 3. جلب سعر عملة SOL بالدولار (Jupiter API)
// ==========================================
async function getSolPriceUsd() {
  try {
    const now = Date.now();
    // استخدام الكاش لمدة 60 ثانية لتسريع التنبيهات وتجنب Rate Limit
    if (cachedSolPrice.price > 0 && now - cachedSolPrice.updatedAt < 60 * 1000) {
      return cachedSolPrice.price;
    }

    // المحاولة الأساسية عبر Jupiter Price V2
    try {
      const resV2 = await axios.get(JUPITER_PRICE_V2_URL, { timeout: 5000 });
      const priceV2 = Number(resV2?.data?.data?.[SOL_MINT]?.price);
      if (priceV2 > 0) {
        cachedSolPrice = { price: priceV2, updatedAt: now };
        return priceV2;
      }
    } catch (_) {
      // الانتقال للخطة الاحتياطية في حال عدم توفر V2
    }

    // خطة احتياطية 1: Jupiter Price V3
    try {
      const resV3 = await axios.get(JUPITER_PRICE_V3_URL, { timeout: 5000 });
      const priceV3 = Number(resV3?.data?.[SOL_MINT]?.usdPrice);
      if (priceV3 > 0) {
        cachedSolPrice = { price: priceV3, updatedAt: now };
        return priceV3;
      }
    } catch (_) {
      // الانتقال للخطة الاحتياطية الثانية
    }

    // خطة احتياطية 2: CoinGecko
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
    } catch (_) {
      // تجاهل واستخدام آخر سعر محفوظ
    }

    return cachedSolPrice.price || 0;
  } catch (err) {
    console.error('⚠️ خطأ غير متوقع في getSolPriceUsd:', err.message);
    return cachedSolPrice.price || 0;
  }
}

// ==========================================
// 4. التحليل الأمني لحاملي العملة عبر Helius RPC
// ==========================================
async function heliusRpcCall(method, params) {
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
    console.error(`⚠️ فشل استدعاء Helius RPC (${method}):`, err.message);
    return null;
  }
}

async function analyzeTopHolders(token) {
  try {
    // 1. جلب أكبر حسابات حاملة للعملة + إجمالي المعروض بالتوازي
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

    // 2. جلب مالك كل حساب توكن (ATA Owner)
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

    // 3. التحقق من البرنامج المالك لمحافظ الحاملين لاكتشاف محافظ الـ LP / Bonding Curve تلقائياً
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

    // 4. فلترة المحافظ الحقيقية واستبعاد محفظة السيولة / Bonding Curve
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
        continue; // استبعاد محفظة السيولة الأولى / Bonding Curve / Pool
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
    console.error(`⚠️ خطأ في analyzeTopHolders للعملة ${token.mint}:`, err.message);
    return null;
  }
}

// ==========================================
// 5. إرسال تنبيه تيليجرام بصيغة HTML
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
      `🚨 <b>تنبيه زخم قوي: ${safeName} ($${safeSymbol})</b>`,
      `📌 <i>${stageBadge}</i>`,
      ``,
      `💰 <b>حجم الشراء (آخر 3 دقائق):</b> <code>${buyVolumeSol.toFixed(2)} SOL</code>`,
      `📊 <b>عدد صفقات الشراء:</b> <code>${buyCount}</code> | 👛 <b>المحافظ:</b> <code>${uniqueBuyersCount}</code>`,
      `💎 <b>القيمة السوقية (MC):</b> <code>${formatUsd(marketCapUsd)}</code>`,
      `⏱ <b>عمر العملة:</b> <code>${ageMinutes.toFixed(1)} دقيقة</code>`,
      ``,
      `🛡 <b>أكبر 10 حاملين (Top 10):</b> <code>${holderAnalysis.top10Percent.toFixed(2)}%</code>`,
      `└ <i>التفصيل:</i> <code>${topHoldersDetails || 'غير متاح'}</code>`,
      `👨‍💻 <b>حالة المطور (Dev):</b> ${devStatus}`,
      ``,
      `📋 <b>عنوان العقد (CA):</b>`,
      `<code>${mint}</code>`,
      ``,
      `🔗 <b>روابط سريعة:</b>`,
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

    console.log(`✅ تم إرسال تنبيه تيليجرام للعملة: ${token.symbol} (${mint})`);
    return true;
  } catch (err) {
    console.error(
      '❌ فشل إرسال رسالة تيليجرام:',
      err.response?.data?.description || err.message
    );
    return false;
  }
}

// ==========================================
// 6. محرك الفلترة وتقييم العملات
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

async function evaluateToken(token) {
  const mint = token?.mint;
  if (!mint) return;

  try {
    // 1. عدم التكرار ومنع الفحص المتزامن
    if (alertedTokens.has(mint) || pendingChecks.has(mint)) return;

    const now = Date.now();

    // 2. التحقق من عمر العملة (< 45 دقيقة)
    const ageMinutes = (now - token.createdAt) / (60 * 1000);
    if (ageMinutes >= MAX_TOKEN_AGE_MINUTES) return;

    // 3. تنظيف الصفقات الأقدم من 3 دقائق وحساب الزخم وتنوع المشترين
    token.trades = token.trades.filter((t) => now - t.timestamp <= MOMENTUM_WINDOW_MS);

    const recentBuys = token.trades.filter((t) => t.txType === 'buy' && t.solAmount > 0);
    const buyVolumeSol = recentBuys.reduce((sum, t) => sum + t.solAmount, 0);
    if (buyVolumeSol <= MIN_BUY_VOLUME_SOL) return;

    const uniqueBuyers = new Set(recentBuys.map((t) => t.trader).filter(Boolean));
    if (uniqueBuyers.size < MIN_UNIQUE_BUYERS) return;

    // 4. مهلة قصيرة إذا تم فحص العملة أمنياً ورُفضت للتو
    if (now - token.lastSecurityCheckAt < SECURITY_CHECK_COOLDOWN_MS) return;

    // قفل العملة أثناء الاستعلام الشبكي
    pendingChecks.add(mint);
    token.lastSecurityCheckAt = now;

    // 5. جلب التحليل الأمني وسعر SOL بالتوازي
    const [holderAnalysis, solPriceUsd] = await Promise.all([
      analyzeTopHolders(token),
      getSolPriceUsd(),
    ]);

    // إذا فشل تحليل الحاملين أو تجاوزت نسبة أكبر 10 حاملين 28% -> رفض فوري
    if (!holderAnalysis) {
      console.log(`⚠️ تم تخطي ${token.symbol} (${mint}): تعذر جلب بيانات أكبر الحاملين`);
      return;
    }

    if (holderAnalysis.top10Percent > MAX_TOP10_PERCENT) {
      console.log(
        `🚫 مرفوض أمنياً ${token.symbol} (${mint}): نسبة Top 10 = ${holderAnalysis.top10Percent.toFixed(2)}% (> ${MAX_TOP10_PERCENT}%)`
      );
      return;
    }

    // تحقق نهائي قبل الإرسال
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
    }
  } catch (err) {
    console.error(`⚠️ خطأ في evaluateToken (${mint}):`, err.message);
  } finally {
    pendingChecks.delete(mint);
  }
}

// ==========================================
// 7. معالجة رسائل WebSocket من PumpPortal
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

      // تسجيل الشراء الابتدائي للمطور إن وجد ضمن رسالة الإنشاء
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

      // الاشتراك الفوري في صفقات العملة الجديدة
      sendWsPayload({
        method: 'subscribeTokenTrade',
        keys: [mint],
      });
    }
  } catch (err) {
    console.error('⚠️ خطأ في handleTokenCreate:', err.message);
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
    } else {
      // في حال تخرجت عملة أُنشئت قبل تشغيل البوت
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

      sendWsPayload({
        method: 'subscribeTokenTrade',
        keys: [mint],
      });
    }
  } catch (err) {
    console.error('⚠️ خطأ في handleTokenMigration:', err.message);
  }
}

function handleTokenTrade(data) {
  try {
    const mint = data.mint;
    if (!mint) return;

    const token = tokens.get(mint);
    if (!token) return;

    // منع تكرار احتساب نفس التوقيع
    if (data.signature) {
      if (token.seenSignatures.has(data.signature)) return;
      token.seenSignatures.add(data.signature);
      if (token.seenSignatures.size > 500) {
        const firstKey = token.seenSignatures.values().next().value;
        token.seenSignatures.delete(firstKey);
      }
    }

    const now = Date.now();

    // تحديث القيمة السوقية والسيولة
    if (Number(data.marketCapSol) > 0) {
      token.marketCapSol = Number(data.marketCapSol);
    }
    if (Number(data.vSolInBondingCurve) > 0) {
      token.vSolInBondingCurve = Number(data.vSolInBondingCurve);
    }
    if (Number(data.vTokensInBondingCurve) > 0) {
      token.vTokensInBondingCurve = Number(data.vTokensInBondingCurve);
    }

    // تتبع محفظة المطور (Dev)
    if (data.txType === 'sell' && token.dev && data.traderPublicKey === token.dev) {
      token.devSold = true;
    }

    const solAmount = Number(data.solAmount) || 0;
    token.trades.push({
      txType: data.txType,
      solAmount,
      trader: data.traderPublicKey || null,
      timestamp: now,
    });

    // تقييم الشروط فقط عند صفقات الشراء إذا لم يتم التنبيه مسبقاً
    if (data.txType === 'buy' && !alertedTokens.has(mint)) {
      evaluateToken(token);
    }
  } catch (err) {
    console.error('⚠️ خطأ في handleTokenTrade:', err.message);
  }
}

function handleWsMessage(rawMessage) {
  try {
    const data = JSON.parse(rawMessage.toString());

    // تجاهل رسائل التأكيد أو الحالة
    if (data.message && !data.mint) {
      console.log('ℹ️ PumpPortal:', data.message);
      return;
    }
    if (data.errors) {
      console.warn('⚠️ تحذير من PumpPortal:', JSON.stringify(data.errors));
      return;
    }

    if (data.txType === 'create') {
      handleTokenCreate(data);
    } else if (data.txType === 'buy' || data.txType === 'sell') {
      handleTokenTrade(data);
    } else if (data.txType === 'migrate' || (data.mint && data.pool && !data.txType)) {
      handleTokenMigration(data);
    }
  } catch (err) {
    console.error('⚠️ خطأ في قراءة رسالة WebSocket:', err.message);
  }
}

// ==========================================
// 8. الاتصال بـ WebSocket وإعادة الاتصال التلقائي
// ==========================================
function scheduleReconnect() {
  try {
    if (pingInterval) {
      clearInterval(pingInterval);
      pingInterval = null;
    }
    if (reconnectTimer) return;

    console.log(`🔄 إعادة الاتصال بـ PumpPortal خلال ${RECONNECT_DELAY_MS / 1000} ثوانٍ...`);
    reconnectTimer = setTimeout(() => {
      reconnectTimer = null;
      connectWebSocket();
    }, RECONNECT_DELAY_MS);
  } catch (err) {
    console.error('⚠️ خطأ في scheduleReconnect:', err.message);
  }
}

function connectWebSocket() {
  try {
    if (ws) {
      try {
        ws.removeAllListeners();
        ws.terminate();
      } catch (_) {}
      ws = null;
    }

    console.log('🔌 جارٍ الاتصال بالبث المباشر PumpPortal...');
    ws = new WebSocket(PUMP_WS_URL);

    ws.on('open', () => {
      try {
        console.log('🟢 تم الاتصال بنجاح بـ PumpPortal WebSocket');

        // الاشتراك الفوري في العملات الجديدة والتخرج
        sendWsPayload({ method: 'subscribeNewToken' });
        sendWsPayload({ method: 'subscribeMigration' });

        // إعادة الاشتراك في صفقات العملات النشطة حالياً بعد انقطاع الاتصال
        const now = Date.now();
        const activeMints = [];
        for (const [mint, token] of tokens.entries()) {
          if (!alertedTokens.has(mint) && (now - token.createdAt) / 60000 < MAX_TOKEN_AGE_MINUTES) {
            activeMints.push(mint);
          }
        }
        for (let i = 0; i < activeMints.length; i += 50) {
          sendWsPayload({
            method: 'subscribeTokenTrade',
            keys: activeMints.slice(i, i + 50),
          });
        }

        // فحص نبض الاتصال كل 30 ثانية
        if (pingInterval) clearInterval(pingInterval);
        pingInterval = setInterval(() => {
          try {
            if (ws && ws.readyState === WebSocket.OPEN) {
              ws.ping();
            }
          } catch (_) {}
        }, 30000);
      } catch (err) {
        console.error('⚠️ خطأ أثناء حدث open:', err.message);
      }
    });

    ws.on('message', handleWsMessage);

    ws.on('close', (code, reason) => {
      console.warn(`🔴 انقطع اتصال WebSocket (Code: ${code}, Reason: ${reason || 'N/A'})`);
      scheduleReconnect();
    });

    ws.on('error', (err) => {
      console.error('❌ خطأ في WebSocket:', err.message);
      try {
        ws.close();
      } catch (_) {
        scheduleReconnect();
      }
    });
  } catch (err) {
    console.error('❌ فشل إنشاء اتصال WebSocket:', err.message);
    scheduleReconnect();
  }
}

// ==========================================
// 9. تنظيف الذاكرة التلقائي (كل 10 دقائق)
// ==========================================
function startMemoryCleanup() {
  setInterval(() => {
    try {
      const now = Date.now();
      const expiredMints = [];

      for (const [mint, token] of tokens.entries()) {
        if (now - token.createdAt > MAX_TOKEN_RETENTION_MS) {
          tokens.delete(mint);
          expiredMints.push(mint);
        }
      }

      // إلغاء الاشتراك في العملات المنتهية لتخفيف الحمل على الشبكة
      if (expiredMints.length > 0 && ws && ws.readyState === WebSocket.OPEN) {
        for (let i = 0; i < expiredMints.length; i += 50) {
          sendWsPayload({
            method: 'unsubscribeTokenTrade',
            keys: expiredMints.slice(i, i + 50),
          });
        }
      }

      console.log(
        `🧹 تنظيف الذاكرة: تم حذف ${expiredMints.length} عملة قديمة | العملات المراقبة حالياً: ${tokens.size} | التنبيهات المرسلة: ${alertedTokens.size}`
      );
    } catch (err) {
      console.error('⚠️ خطأ في دالة تنظيف الذاكرة:', err.message);
    }
  }, CLEANUP_INTERVAL_MS);
}

// ==========================================
// 10. حماية البوت من التوقف + خادم فحص صحة اختياري للاستضافات السحابية
// ==========================================
process.on('uncaughtException', (err) => {
  console.error('🛡️ تم التقاط استثناء غير متوقع (uncaughtException):', err.message);
});

process.on('unhandledRejection', (reason) => {
  console.error('🛡️ تم التقاط وعد مرفوض (unhandledRejection):', reason);
});

if (process.env.PORT) {
  try {
    const server = http.createServer((req, res) => {
      res.writeHead(200, { 'Content-Type': 'application/json' });
      res.end(
        JSON.stringify({
          status: 'ok',
          trackedTokens: tokens.size,
          alertedCount: alertedTokens.size,
          uptimeSeconds: Math.floor(process.uptime()),
        })
      );
    });
    server.listen(process.env.PORT, () => {
      console.log(`🌐 خادم فحص الحالة يعمل على المنفذ ${process.env.PORT}`);
    });
  } catch (err) {
    console.error('⚠️ تعذر تشغيل خادم فحص الحالة:', err.message);
  }
}

// ==========================================
// 11. نقطة انطلاق البوت
// ==========================================
async function startBot() {
  try {
    console.log('🚀 جارٍ تشغيل بوت مراقبة Pump.fun & Raydium/PumpSwap...');
    await getSolPriceUsd();
    startMemoryCleanup();
    connectWebSocket();
  } catch (err) {
    console.error('❌ خطأ في بدء التشغيل:', err.message);
  }
}

startBot();
