try {
  require('dotenv').config();
} catch (_) {}

const axios = require('axios');
const http = require('http');

// ==========================================
// 1. Configuration & Constants
// ==========================================
const TELEGRAM_BOT_TOKEN = process.env.TELEGRAM_BOT_TOKEN;
const TELEGRAM_CHAT_ID = process.env.TELEGRAM_CHAT_ID;
const HELIUS_API_KEY = process.env.HELIUS_API_KEY;

if (!TELEGRAM_BOT_TOKEN || !TELEGRAM_CHAT_ID || !HELIUS_API_KEY) {
  console.error(
    '❌ Error: Missing required environment variables: TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID, HELIUS_API_KEY'
  );
  process.exit(1);
}

const PORT = process.env.PORT || 10000;
const DEXSCREENER_USER_AGENT = 'Mozilla/5.0 (Solana-Helius-Bot)';
const HELIUS_RPC_URL = `https://mainnet.helius-rpc.com/?api-key=${HELIUS_API_KEY}`;

// Free Discovery & Security APIs
const DEXSCREENER_BOOSTS_URL = 'https://api.dexscreener.com/token-boosts/latest/v1';
const DEXSCREENER_PROFILES_URL = 'https://api.dexscreener.com/token-profiles/latest/v1';
const DEXSCREENER_SEARCH_PUMP_URL = 'https://api.dexscreener.com/latest/dex/search?q=pump';
const DEXSCREENER_TOKENS_URL = 'https://api.dexscreener.com/latest/dex/tokens';
const RUGCHECK_BASE_URL = 'https://api.rugcheck.xyz/v1/tokens';

// Gate 1: Golden Filter (Age 14m - 28m)
const DISCOVERY_INTERVAL_MS = 80 * 1000;          // 80s interval to prevent DexScreener 429
const GATE1_MIN_AGE_MINUTES = 14;                 // Min age: 14 minutes
const GATE1_MAX_AGE_MINUTES = 28;                 // Max age: 28 minutes
const GATE1_MIN_H1_BUYS = 150;                    // >= 150 buys in 1h
const GATE1_MIN_H1_VOLUME_USD = 35000;            // > $35,000 volume in 1h
const GATE1_MIN_LIQUIDITY_USD = 7000;             // >= $7,000 liquidity (Raydium/PumpSwap/etc.)
const GATE1_MIN_PUMPFUN_LIQ_USD = 3500;           // >= $3,500 liquidity (Pump.fun curve)

// Gate 2: Helius + RugCheck Thresholds
const MIN_LP_LOCKED_PCT = 90;                     // >= 90% LP locked/burned for migrated pools
const MAX_TOP10_PERCENT = 27;                     // Top 10 <= 27%
const MAX_TOP1_PERCENT = 5;                       // Top 1 whale <= 5%
const MAX_DEV_HOLDING_PERCENT = 5;                // Dev holding <= 5%

// DexScreener Anti-429 Guard
const DEX_MIN_CALL_SPACING_MS = 2000;
const DEX_429_COOLDOWN_MS = 90 * 1000;
const DEXSCREENER_MAX_BATCH = 30;                 // Max 30 addresses in 1 single HTTP request

// Hard Sleep & Cache Settings
const HARD_PAUSE_DURATION_MS = 15 * 60 * 1000;    // 15-minute hard sleep after sending alert
const REJECT_COOLDOWN_MS = 15 * 60 * 1000;        // Avoid re-checking failed coins for 15m
const CLEANUP_INTERVAL_MS = 10 * 60 * 1000;

// Helius RPC Rate Limiter (Max 4 RPS)
const HELIUS_MAX_RPS = 4;
const HELIUS_MIN_INTERVAL_MS = 260;

// Multiplier Tracker Settings (80s via DexScreener)
const MULTIPLIER_LEVELS = [1.5, 2, 3, 5, 8, 10, 15, 20, 50];
const MULTIPLIER_CHECK_INTERVAL_MS = 80 * 1000;
const MULTIPLIER_TRACK_DURATION_MS = 3 * 60 * 60 * 1000; // 3 hours

// Known Program & Authority Addresses (to Exclude from Whale / Dev Checks)
const PUMP_PROGRAM_ID = '6EF8rrecthR5Dkzon8Nwu78hRvfCKubJ14M5uBEwF6P';
const PUMP_MINT_AUTHORITY = 'TSLvdd1pWpHVjahSpsvCXUbgwsL3JAcvokwaKt1eokM';
const PUMPSWAP_PROGRAM_ID = 'pAMMBay6oceH9fJKBRHGP5D4bD4sWpmSwMn52FMfXEA';
const RAYDIUM_V4_PROGRAM_ID = '675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8';
const RAYDIUM_CPMM_PROGRAM_ID = 'CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C';

const KNOWN_DEX_PROGRAMS = new Set([
  PUMP_PROGRAM_ID,
  PUMP_MINT_AUTHORITY,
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

// In-Memory State
const alertedTokens = new Set();
const rejectedTokensCache = new Map();            // mint -> rejectedAt
const trackedTokens = new Map();                  // mint -> { messageId, symbol, initialMC, initialPriceUsd, alertTime, lastMultiplier }

let isSleeping = false;
let sleepUntil = 0;
let sleepTimer = null;

let isScanningDexScreener = false;
let isCheckingMultipliers = false;

// DexScreener Serialized Pacing & 429 Guard
let lastDexCallAt = 0;
let dexRateLimitUntil = 0;
let dexRequestLock = Promise.resolve();

// Helius RPC Queue State
const rpcQueue = [];
let isProcessingRpcQueue = false;
let lastRpcDispatchAt = 0;
let rpcRateLimitCooldownUntil = 0;
const recentRpcTimestamps = [];

// ==========================================
// 2. Helper Functions
// ==========================================
function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

function getSleepRemainingMinutes() {
  if (!isSleeping || sleepUntil <= Date.now()) return 0;
  return Number(((sleepUntil - Date.now()) / 60000).toFixed(1));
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
    if (amount >= 1_000) return `$${(amount / 1_000).toFixed(1)}K`;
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

// ==========================================
// 3. Hard Sleep Control (15 Minutes After Alert)
// ==========================================
function activateHardSleep() {
  try {
    if (isSleeping) return;

    isSleeping = true;
    sleepUntil = Date.now() + HARD_PAUSE_DURATION_MS;

    while (rpcQueue.length > 0) {
      const item = rpcQueue.shift();
      if (item && typeof item.resolve === 'function') {
        item.resolve(null);
      }
    }

    if (sleepTimer) {
      clearTimeout(sleepTimer);
    }

    console.log(
      `😴 15-minute hard sleep activated. Discovery & Helius RPC paused; DexScreener multiplier tracker remains active.`
    );

    sleepTimer = setTimeout(() => {
      try {
        isSleeping = false;
        sleepUntil = 0;
        sleepTimer = null;
        console.log('🔥 15-minute sleep ended! Resuming Solana Helius Golden Filter scanning...');
      } catch (err) {
        console.error('⚠️ Error waking up from sleep:', err.message);
      }
    }, HARD_PAUSE_DURATION_MS);
  } catch (err) {
    console.error('⚠️ Error in activateHardSleep:', err.message);
  }
}

// ==========================================
// 4. Helius RPC Rate Limiter Queue (Max 4 RPS)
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
        timeout: 8000,
      }
    );

    if (response.data?.error) {
      throw new Error(response.data.error.message || 'Helius RPC Error');
    }
    return response.data?.result;
  } catch (err) {
    if (err.response?.status === 429) {
      rpcRateLimitCooldownUntil = Date.now() + 2500;
      console.error(`⚠️ Helius RPC 429 on ${method}. Pausing queue for 2.5s...`);
    } else {
      console.error(`⚠️ Helius RPC failed (${method}):`, err.message);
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

      if (isSleeping) {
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
    console.error('⚠️ Error in Helius RPC queue:', err.message);
  } finally {
    isProcessingRpcQueue = false;
    if (rpcQueue.length > 0) {
      processRpcQueue();
    }
  }
}

function heliusRpcCall(method, params) {
  return new Promise((resolve) => {
    try {
      if (isSleeping) {
        resolve(null);
        return;
      }
      rpcQueue.push({ method, params, resolve });
      processRpcQueue();
    } catch (err) {
      console.error(`⚠️ Error enqueuing Helius RPC (${method}):`, err.message);
      resolve(null);
    }
  });
}

// ==========================================
// 5. DexScreener Discovery (Boosts + Profiles + Organic Search) & Single-Batch Fetch
// ==========================================
function dexScreenerGet(url) {
  const run = async () => {
    try {
      const now = Date.now();
      if (now < dexRateLimitUntil) {
        const waitSec = Math.ceil((dexRateLimitUntil - now) / 1000);
        console.log(`⏳ Skipping DexScreener call (429 cooldown: ${waitSec}s left)`);
        return null;
      }

      const elapsed = now - lastDexCallAt;
      if (elapsed < DEX_MIN_CALL_SPACING_MS) {
        await sleep(DEX_MIN_CALL_SPACING_MS - elapsed);
      }

      if (Date.now() < dexRateLimitUntil) {
        return null;
      }

      lastDexCallAt = Date.now();
      const response = await axios.get(url, {
        headers: {
          'User-Agent': DEXSCREENER_USER_AGENT,
          Accept: 'application/json',
        },
        timeout: 8000,
      });

      return response.data;
    } catch (err) {
      if (err.response?.status === 429) {
        dexRateLimitUntil = Date.now() + DEX_429_COOLDOWN_MS;
        console.warn(
          `⚠️ DexScreener 429 Too Many Requests. Cooling down for ${DEX_429_COOLDOWN_MS / 1000}s...`
        );
      } else {
        console.error('⚠️ DexScreener request failed:', err.message);
      }
      return null;
    }
  };

  const next = dexRequestLock.then(run, run);
  dexRequestLock = next.catch(() => null);
  return next;
}

function mergeSolanaPairsIntoMap(pairs, targetMap) {
  if (!Array.isArray(pairs)) return;

  for (const pair of pairs) {
    if (String(pair?.chainId || '').toLowerCase() !== 'solana') continue;
    const mint = pair?.baseToken?.address;
    if (!mint) continue;

    const liquidityUsd = Number(pair?.liquidity?.usd) || 0;
    const volumeH1 = Number(pair?.volume?.h1) || 0;
    const existing = targetMap.get(mint);

    if (
      !existing ||
      liquidityUsd > existing.liquidityUsd ||
      (liquidityUsd === existing.liquidityUsd && volumeH1 > existing.volumeH1)
    ) {
      targetMap.set(mint, {
        mint,
        pairAddress: pair.pairAddress || '',
        dexId: String(pair.dexId || '').toLowerCase(),
        name: pair?.baseToken?.name || 'Unknown Token',
        symbol: pair?.baseToken?.symbol || 'UNKNOWN',
        priceUsd: Number(pair.priceUsd) || 0,
        marketCapUsd: Number(pair.marketCap) || Number(pair.fdv) || 0,
        liquidityUsd,
        volumeH1,
        buysH1: Number(pair?.txns?.h1?.buys) || 0,
        sellsH1: Number(pair?.txns?.h1?.sells) || 0,
        pairCreatedAt: Number(pair.pairCreatedAt) || 0,
      });
    }
  }
}

// Single HTTP request for up to 30 Solana mints (NO loop)
async function fetchSolanaPairsBatch(mints) {
  const bestPairsByMint = new Map();
  try {
    if (!Array.isArray(mints) || mints.length === 0) return bestPairsByMint;

    const batch = [...new Set(mints.filter(Boolean))].slice(0, DEXSCREENER_MAX_BATCH);
    if (batch.length === 0) return bestPairsByMint;

    const data = await dexScreenerGet(`${DEXSCREENER_TOKENS_URL}/${batch.join(',')}`);
    mergeSolanaPairsIntoMap(data?.pairs, bestPairsByMint);
  } catch (err) {
    console.error('⚠️ Error in fetchSolanaPairsBatch:', err.message);
  }
  return bestPairsByMint;
}

async function discoverAndBatchSolanaPairs() {
  const allPairsMap = new Map();

  try {
    const boostsData = await dexScreenerGet(DEXSCREENER_BOOSTS_URL);
    const profilesData = await dexScreenerGet(DEXSCREENER_PROFILES_URL);
    const organicSearchData = await dexScreenerGet(DEXSCREENER_SEARCH_PUMP_URL);

    const now = Date.now();
    const isEligibleForBatch = (mint) => {
      if (!mint || alertedTokens.has(mint)) return false;
      const rejectedAt = rejectedTokensCache.get(mint);
      if (rejectedAt && now - rejectedAt < REJECT_COOLDOWN_MS) return false;
      return true;
    };

    const priorityMints = new Set(); // Boosts & Profiles mints (must be fetched via tokens endpoint)
    const addMintsFromList = (list) => {
      if (!Array.isArray(list)) return;
      for (const item of list) {
        if (String(item?.chainId || '').toLowerCase() !== 'solana' || !item?.tokenAddress) continue;
        const mint = String(item.tokenAddress).trim();
        if (isEligibleForBatch(mint)) {
          priorityMints.add(mint);
        }
      }
    };

    addMintsFromList(boostsData);
    addMintsFromList(profilesData);

    // Extract organic Solana pairs from search?q=pump and include their mints in the batch
    const organicPairs = Array.isArray(organicSearchData?.pairs) ? organicSearchData.pairs : [];
    mergeSolanaPairsIntoMap(organicPairs, allPairsMap);

    const combinedBatchMints = [...priorityMints];
    for (const pair of organicPairs) {
      if (String(pair?.chainId || '').toLowerCase() !== 'solana') continue;
      const mint = pair?.baseToken?.address;
      if (isEligibleForBatch(mint) && !priorityMints.has(mint)) {
        combinedBatchMints.push(mint);
      }
    }

    // Fetch up to 30 unique mints in 1 single HTTP request and merge freshest data
    if (combinedBatchMints.length > 0) {
      const batchPairs = await fetchSolanaPairsBatch(combinedBatchMints);
      for (const [mint, pairObj] of batchPairs.entries()) {
        allPairsMap.set(mint, pairObj);
      }
    }
  } catch (err) {
    console.error('⚠️ Error in discoverAndBatchSolanaPairs:', err.message);
  }

  return allPairsMap;
}

// ==========================================
// 6. Gate 2: RugCheck + Helius RPC Analysis (Economy Mode)
// ==========================================
async function analyzeRugCheckAndAuthorities(candidate) {
  try {
    const mint = candidate.mint;
    const isOnPumpFunCurve =
      candidate.dexId === 'pumpfun' || candidate.dexId === 'pump.fun';

    const [summaryRes, mintAccountRes] = await Promise.all([
      axios
        .get(`${RUGCHECK_BASE_URL}/${mint}/report/summary`, {
          headers: { 'User-Agent': DEXSCREENER_USER_AGENT, Accept: 'application/json' },
          timeout: 8000,
        })
        .catch(() => null),
      heliusRpcCall('getAccountInfo', [mint, { encoding: 'jsonParsed' }]),
    ]);

    const mintParsed = mintAccountRes?.value?.data?.parsed?.info;
    if (mintParsed) {
      if (mintParsed.mintAuthority !== null && mintParsed.mintAuthority !== undefined) {
        return { passed: false, reason: 'Mint Authority is NOT revoked' };
      }
      if (mintParsed.freezeAuthority !== null && mintParsed.freezeAuthority !== undefined) {
        return { passed: false, reason: 'Freeze Authority is NOT revoked' };
      }
    }

    const summary = summaryRes?.data || {};
    const risks = Array.isArray(summary.risks) ? summary.risks : [];
    const dangerRisk = risks.find((r) => String(r?.level || '').toLowerCase() === 'danger');
    if (dangerRisk) {
      return {
        passed: false,
        reason: `RugCheck danger risk: ${dangerRisk.name || dangerRisk.description || 'Unknown'}`,
      };
    }

    let lpLockedPct =
      summary.lpLockedPct !== undefined && summary.lpLockedPct !== null
        ? Number(summary.lpLockedPct)
        : null;
    let creatorFromRugCheck = null;

    if (!isOnPumpFunCurve || lpLockedPct === null) {
      try {
        const fullRes = await axios.get(`${RUGCHECK_BASE_URL}/${mint}/report`, {
          headers: { 'User-Agent': DEXSCREENER_USER_AGENT, Accept: 'application/json' },
          timeout: 8000,
        });
        const full = fullRes?.data || {};
        creatorFromRugCheck = full.creator || null;

        if (Array.isArray(full.risks)) {
          const fullDanger = full.risks.find((r) => String(r?.level || '').toLowerCase() === 'danger');
          if (fullDanger) {
            return {
              passed: false,
              reason: `RugCheck danger risk: ${fullDanger.name || 'Unknown'}`,
            };
          }
        }
        if (Array.isArray(full.markets) && (lpLockedPct === null || !Number.isFinite(lpLockedPct))) {
          const lockMarket = full.markets.find((m) => m?.lp && Number.isFinite(Number(m.lp.lpLockedPct)));
          if (lockMarket) lpLockedPct = Number(lockMarket.lp.lpLockedPct);
        }
      } catch (_) {}
    }

    if (!isOnPumpFunCurve) {
      if (lpLockedPct === null || !Number.isFinite(lpLockedPct) || lpLockedPct < MIN_LP_LOCKED_PCT) {
        return {
          passed: false,
          reason: `LP lock/burn below 90% (${lpLockedPct !== null ? lpLockedPct.toFixed(1) : 'N/A'}%)`,
        };
      }
    }

    const lpStatusLabel = isOnPumpFunCurve
      ? 'Pump.fun 🔒'
      : `Locked 🔒 (${lpLockedPct.toFixed(0)}%)`;

    return {
      passed: true,
      lpLockedPct: lpLockedPct ?? 100,
      lpStatusLabel,
      creatorFromRugCheck,
    };
  } catch (err) {
    return { passed: false, reason: `RugCheck error: ${err.message}` };
  }
}

async function analyzeTopHoldersWithHelius(candidate) {
  try {
    const [largestResult, supplyResult] = await Promise.all([
      heliusRpcCall('getTokenLargestAccounts', [candidate.mint]),
      heliusRpcCall('getTokenSupply', [candidate.mint]),
    ]);

    const accounts = largestResult?.value;
    if (!Array.isArray(accounts) || accounts.length === 0) {
      return { passed: false, reason: 'Unable to fetch token largest accounts' };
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
      if (ownerWallet) ownerAddresses.push(ownerWallet);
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
        ownerProgramMap.set(uniqueOwners[i], metaValues[i]?.owner || null);
      }
    }

    const realHolders = [];
    for (const acc of candidateAccounts) {
      const uiAmount = Number(acc.uiAmount) || 0;
      if (uiAmount <= 0) continue;

      const ataAddress = acc.address;
      const walletOwner = accountOwnersMap.get(ataAddress);
      const walletProgramOwner = walletOwner ? ownerProgramMap.get(walletOwner) : null;

      const isLiquidityOrDexPool =
        (candidate.pairAddress &&
          (ataAddress === candidate.pairAddress || walletOwner === candidate.pairAddress)) ||
        (walletOwner && KNOWN_LP_AUTHORITIES.has(walletOwner)) ||
        (walletProgramOwner && KNOWN_DEX_PROGRAMS.has(walletProgramOwner));

      if (isLiquidityOrDexPool) continue;

      realHolders.push({
        address: walletOwner || ataAddress,
        percent: (uiAmount / totalSupply) * 100,
      });

      if (realHolders.length >= 10) break;
    }

    const top1Pct = realHolders.length > 0 ? realHolders[0].percent : 0;
    const top10Pct = realHolders.reduce((s, h) => s + h.percent, 0);

    if (top10Pct > MAX_TOP10_PERCENT) {
      return {
        passed: false,
        reason: `Top 10 holders exceed limit (${top10Pct.toFixed(2)}% > ${MAX_TOP10_PERCENT}%)`,
      };
    }

    if (top1Pct > MAX_TOP1_PERCENT) {
      return {
        passed: false,
        reason: `Top 1 whale exceeds limit (${top1Pct.toFixed(2)}% > ${MAX_TOP1_PERCENT}%)`,
      };
    }

    return {
      passed: true,
      top1Pct,
      top10Pct,
      totalSupply,
    };
  } catch (err) {
    return { passed: false, reason: `Holders check error: ${err.message}` };
  }
}

async function analyzeDevWithHeliusDAS(mint, totalSupply, creatorFromRugCheck) {
  try {
    let devAddress = creatorFromRugCheck || null;

    if (!devAddress) {
      const asset = await heliusRpcCall('getAsset', { id: mint });
      if (asset) {
        const creators = Array.isArray(asset.creators) ? asset.creators : [];
        const validCreator = creators.find(
          (c) => c?.address && !KNOWN_DEX_PROGRAMS.has(c.address)
        );
        if (validCreator?.address) {
          devAddress = validCreator.address;
        } else if (Array.isArray(asset.authorities)) {
          const validAuth = asset.authorities.find(
            (a) => a?.address && !KNOWN_DEX_PROGRAMS.has(a.address)
          );
          if (validAuth?.address) {
            devAddress = validAuth.address;
          }
        }
      }
    }

    if (!devAddress || KNOWN_DEX_PROGRAMS.has(devAddress)) {
      return {
        passed: true,
        devStatus: 'Renounced / N/A',
        devHoldingPct: 0,
      };
    }

    const devAccs = await heliusRpcCall('getTokenAccountsByOwner', [
      devAddress,
      { mint },
      { encoding: 'jsonParsed' },
    ]);

    let devTokensHeld = 0;
    for (const acc of devAccs?.value || []) {
      devTokensHeld += Number(acc?.account?.data?.parsed?.info?.tokenAmount?.uiAmount) || 0;
    }

    const devHoldingPct = totalSupply > 0 ? (devTokensHeld / totalSupply) * 100 : 0;

    if (devHoldingPct > MAX_DEV_HOLDING_PERCENT) {
      return {
        passed: false,
        reason: `Dev holds too much (${devHoldingPct.toFixed(2)}% > ${MAX_DEV_HOLDING_PERCENT}%)`,
      };
    }

    const devStatus =
      devHoldingPct < 0.05
        ? 'Sold ✅'
        : `Holding ${devHoldingPct.toFixed(2)}% (<=${MAX_DEV_HOLDING_PERCENT}% ✅)`;

    return {
      passed: true,
      devStatus,
      devHoldingPct,
    };
  } catch (err) {
    return {
      passed: false,
      reason: `Dev check error: ${err.message}`,
    };
  }
}

// ==========================================
// 7. Telegram Alert & 80s DexScreener Multiplier Tracker
// ==========================================
async function sendTelegramAlert({ candidate, security, holders, dev }) {
  try {
    const safeName = escapeHtml(candidate.name || 'Unknown Token');
    const safeSymbol = escapeHtml(candidate.symbol || 'UNKNOWN');
    const mint = candidate.mint;
    const totalTxs = Math.max(1, candidate.buysH1 + candidate.sellsH1);
    const buyRatioPct = (candidate.buysH1 / totalTxs) * 100;

    const message = [
      `🟣🚨 <b>SOLANA HELIUS ALPHA ALERT!</b> 🚨🟣`,
      `🏆 <b>${safeName} ($${safeSymbol})</b>`,
      ``,
      `💎 <b>MC:</b> <code>${formatUsd(candidate.marketCapUsd)}</code> | ⏱ <b>Age:</b> <code>${candidate.ageMinutes.toFixed(1)}m</code> | 🛡 <b>LP:</b> <code>${formatUsd(candidate.liquidityUsd)} ${escapeHtml(security.lpStatusLabel)}</code>`,
      `💰 <b>Vol (1h):</b> <code>${formatUsd(candidate.volumeH1)}</code> | 📊 <b>Buys/Sells:</b> <code>${candidate.buysH1}/${candidate.sellsH1}</code> (<code>${buyRatioPct.toFixed(0)}%</code>)`,
      ``,
      `👥 <b>Top 10 Holders:</b> <code>${holders.top10Pct.toFixed(1)}%</code> | 🐳 <b>Top 1 Whale:</b> <code>${holders.top1Pct.toFixed(2)}%</code>`,
      `👨‍💻 <b>Dev:</b> <code>${escapeHtml(dev.devStatus)}</code>`,
      ``,
      `📋 <b>CA:</b> <code>${mint}</code>`,
      ``,
      `🔗 <a href="https://pump.fun/coin/${mint}">Pump.fun</a> • ` +
        `<a href="https://photon-sol.tinyastro.io/en/lp/${mint}">Photon</a> • ` +
        `<a href="https://neo.bullx.io/terminal?chainId=1399811149&address=${mint}">BullX</a> • ` +
        `<a href="https://gmgn.ai/sol/token/${mint}">GMGN</a>`,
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
    console.log(
      `✅ SOLANA HELIUS ALERT SENT: $${candidate.symbol} (${mint}) | MC: ${formatUsd(candidate.marketCapUsd)} [msg_id: ${messageId}]`
    );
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
    const text = `🟣 $${safeSymbol} ${multiplier.toFixed(1)}x 💹 ${formatMultiplierMc(tracker.initialMC)} ↗️ ${formatMultiplierMc(currentMC)} in ${elapsed}`;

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

    console.log(`🚀 Solana Multiplier alert sent: $${tracker.symbol} ${multiplier.toFixed(1)}x (${mint})`);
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
  // Never contact DexScreener when there are no tracked tokens
  if (trackedTokens.size === 0 || isCheckingMultipliers) return;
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

    if (trackedTokens.size === 0 || activeMints.length === 0) return;

    const pairsMap = await fetchSolanaPairsBatch(activeMints);
    if (pairsMap.size === 0) return;

    for (const mint of activeMints) {
      const tracker = trackedTokens.get(mint);
      if (!tracker || tracker.initialMC <= 0) continue;

      const pairInfo = pairsMap.get(mint);
      if (!pairInfo) continue;

      let currentMC = pairInfo.marketCapUsd;
      if (currentMC <= 0 && pairInfo.priceUsd > 0 && tracker.initialPriceUsd > 0) {
        currentMC = tracker.initialMC * (pairInfo.priceUsd / tracker.initialPriceUsd);
      }
      if (currentMC <= 0) continue;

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

// ==========================================
// 8. Golden Filter Scanner (Every 80s: Boosts + Profiles + Organic Search)
// ==========================================
async function scanSolanaGoldenFilter() {
  if (isSleeping || isScanningDexScreener) return;
  isScanningDexScreener = true;

  try {
    const pairsMap = await discoverAndBatchSolanaPairs();
    if (pairsMap.size === 0) return;

    const now = Date.now();
    const goldenCandidates = [];

    for (const pair of pairsMap.values()) {
      if (alertedTokens.has(pair.mint)) continue;

      const rejectedAt = rejectedTokensCache.get(pair.mint);
      if (rejectedAt && now - rejectedAt < REJECT_COOLDOWN_MS) continue;

      if (!pair.pairCreatedAt || pair.marketCapUsd <= 0) continue;

      const ageMinutes = (now - pair.pairCreatedAt) / 60000;
      if (ageMinutes < GATE1_MIN_AGE_MINUTES || ageMinutes > GATE1_MAX_AGE_MINUTES) continue;

      if (pair.buysH1 < GATE1_MIN_H1_BUYS) continue;
      if (pair.buysH1 <= pair.sellsH1) continue;
      if (pair.volumeH1 <= GATE1_MIN_H1_VOLUME_USD) continue;

      const isOnPumpFun = pair.dexId === 'pumpfun' || pair.dexId === 'pump.fun';
      const minLiq = isOnPumpFun ? GATE1_MIN_PUMPFUN_LIQ_USD : GATE1_MIN_LIQUIDITY_USD;
      if (pair.liquidityUsd < minLiq) continue;

      goldenCandidates.push({
        ...pair,
        ageMinutes,
      });
    }

    if (goldenCandidates.length === 0) {
      console.log(`🔎 Scanned ${pairsMap.size} Solana pairs (boosted + organic): 0 passed Golden Filter (14-28m).`);
      return;
    }

    goldenCandidates.sort((a, b) => b.volumeH1 - a.volumeH1);
    console.log(
      `🎯 Gate 1 Passed (${goldenCandidates.length} tokens in 14-28m Golden Window). Verifying via RugCheck & Helius...`
    );

    for (const candidate of goldenCandidates) {
      if (isSleeping) break;

      // 1. RugCheck + Mint/Freeze Authority + LP Lock check
      const security = await analyzeRugCheckAndAuthorities(candidate);
      if (!security.passed) {
        console.log(`🚫 Security rejected $${candidate.symbol} (${candidate.mint}): ${security.reason}`);
        rejectedTokensCache.set(candidate.mint, Date.now());
        continue;
      }

      // 2. Top 10 (<= 27%) & Top 1 (<= 5%) via Helius
      const holders = await analyzeTopHoldersWithHelius(candidate);
      if (!holders.passed) {
        console.log(`🚫 Holders rejected $${candidate.symbol} (${candidate.mint}): ${holders.reason}`);
        rejectedTokensCache.set(candidate.mint, Date.now());
        continue;
      }

      // 3. Dev <= 5% check via Helius DAS getAsset + getTokenAccountsByOwner
      const dev = await analyzeDevWithHeliusDAS(
        candidate.mint,
        holders.totalSupply,
        security.creatorFromRugCheck
      );
      if (!dev.passed) {
        console.log(`🚫 Dev rejected $${candidate.symbol} (${candidate.mint}): ${dev.reason}`);
        rejectedTokensCache.set(candidate.mint, Date.now());
        continue;
      }

      // 4. Send Telegram Alert & Enter 15-Minute Hard Sleep
      const messageId = await sendTelegramAlert({
        candidate,
        security,
        holders,
        dev,
      });

      if (messageId) {
        alertedTokens.add(candidate.mint);

        if (candidate.marketCapUsd > 0) {
          trackedTokens.set(candidate.mint, {
            messageId,
            symbol: candidate.symbol || 'UNKNOWN',
            initialMC: candidate.marketCapUsd,
            initialPriceUsd: candidate.priceUsd,
            alertTime: Date.now(),
            lastMultiplier: 1,
          });
        }

        activateHardSleep();
        break;
      }
    }
  } catch (err) {
    console.error('⚠️ Error in scanSolanaGoldenFilter:', err.message);
  } finally {
    isScanningDexScreener = false;
  }
}

function startSchedulers() {
  setTimeout(() => {
    scanSolanaGoldenFilter();
  }, 2000);

  // Run Golden Filter scan every 80 seconds
  setInterval(() => {
    scanSolanaGoldenFilter();
  }, DISCOVERY_INTERVAL_MS);

  // Stagger Multiplier Tracker by 40s and run every 80 seconds
  setTimeout(() => {
    checkAllMultipliers();
    setInterval(() => {
      checkAllMultipliers();
    }, MULTIPLIER_CHECK_INTERVAL_MS);
  }, 40 * 1000);

  console.log('⏱️ Schedulers started: Solana Golden Filter (80s) & Multiplier Tracker (80s, staggered by 40s)');
}

// ==========================================
// 9. Memory Cleanup (Every 10 Minutes)
// ==========================================
function startMemoryCleanup() {
  setInterval(() => {
    try {
      const now = Date.now();
      let clearedRejects = 0;

      for (const [mint, rejectedAt] of rejectedTokensCache.entries()) {
        if (now - rejectedAt > REJECT_COOLDOWN_MS) {
          rejectedTokensCache.delete(mint);
          clearedRejects++;
        }
      }

      const statusLabel = isSleeping
        ? `Sleeping (${getSleepRemainingMinutes()}m left)`
        : 'Scanning Active';

      console.log(
        `🧹 Memory cleanup [${statusLabel}]: Cleared ${clearedRejects} rejected cache | Multipliers: ${trackedTokens.size} | RPC Queue: ${rpcQueue.length} | Alerts Sent: ${alertedTokens.size}`
      );
    } catch (err) {
      console.error('⚠️ Error in memory cleanup:', err.message);
    }
  }, CLEANUP_INTERVAL_MS);
}

// ==========================================
// 10. Process Protection & Keep-Alive HTTP Server (Render)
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
        strategy: 'Helius Golden Filter (Boosted + Organic | 14m-28m | >=150 buys | >$35K vol | >=$7K liq)',
        pollingIntervalSeconds: DISCOVERY_INTERVAL_MS / 1000,
        isSleeping,
        sleepRemainingMinutes: getSleepRemainingMinutes(),
        trackedMultipliers: trackedTokens.size,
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
// 11. Start Bot
// ==========================================
function startBot() {
  try {
    console.log('🚀 Starting Solana Helius Golden Filter Bot (80s polling | Boosted + Organic | Top10 <=27% | Dev <=5% | 15m sleep)...');
    startMemoryCleanup();
    startSchedulers();
  } catch (err) {
    console.error('❌ Startup error:', err.message);
  }
}

startBot();
