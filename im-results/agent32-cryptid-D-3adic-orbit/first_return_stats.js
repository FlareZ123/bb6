#!/usr/bin/env node
"use strict";

// Enumerate the first-return code to the empty suffix and compare it with
// the I9 root's empirical first-return codeword frequencies.
// All counts are exact BigInts; only displayed probabilities are floating point.

const DEPTH = 80;
const ROOT_RETURNS = 100_000;
const RULES = [
  [1, 1, 1], [0, 1, 4],
  [1, -1, 2], [0, 1, 0],
  [1, -1, 0], [1, -1, 3],
  [1, -1, 2], [1, -1, 5],
  [0, -1, 2], [0, -1, 1],
  [1, -1, 4], null,
];
const D = [3n, 4n, 2n];
const exitCache = new Map();
const stepCache = new Map();

function trim0(w) {
  let i = w.length;
  while (i > 0 && w[i - 1] === "0") i--;
  return w.slice(0, i);
}
function canon(w) {
  w = trim0(w);
  let i = 0;
  while (i < w.length && w[i] === "1") i++;
  return [i, w.slice(i)];
}
function firstExit(q, w) {
  const key = q + "|" + w;
  if (exitCache.has(key)) return exitCache.get(key);
  const left = [];
  for (;;) {
    const bit = w.length ? Number(w[0]) : 0;
    const rest = w.length ? w.slice(1) : "";
    const ins = RULES[2 * q + bit];
    if (ins === null) {
      exitCache.set(key, null);
      return null;
    }
    let [write, dir, next] = ins;
    write = String(write);
    q = next;
    if (dir === 1) {
      left.push(write);
      w = rest;
    } else {
      const y = write + rest;
      if (left.length === 0) {
        const ans = [q, trim0(y)];
        exitCache.set(key, ans);
        return ans;
      }
      w = left.pop() + y;
    }
  }
}
function eStep(w) {
  const key = "E|" + w;
  if (stepCache.has(key)) return stepCache.get(key);
  let q = 4;
  const guard = "00101010";
  for (let p = 0; p <= guard.length; p++) {
    if (p >= 2 && p % 2 === 0 && (q === 1 || q === 3) && !w.startsWith("1")) {
      const [l, s] = canon(w.slice(1));
      const ans = [11 - p + l, s];
      stepCache.set(key, ans);
      return ans;
    }
    if (q === 5 && w.startsWith("1")) {
      stepCache.set(key, null);
      return null;
    }
    if (p === guard.length) throw new Error("E guard exhausted");
    const a = firstExit(q, w);
    if (a === null) {
      stepCache.set(key, null);
      return null;
    }
    q = a[0];
    w = trim0(guard[p] + a[1]);
  }
  throw new Error("unreachable");
}
function step(w, r) {
  const key = r + "|" + w;
  if (stepCache.has(key)) return stepCache.get(key);
  let ans;
  if (r === 2) {
    const [l, s] = canon(w.slice(1));
    ans = [9 + l, s];
  } else if (r === 1) {
    ans = eStep(w);
  } else {
    let v = w.slice(1);
    let c = 0;
    while (v.startsWith("1")) {
      const z = v + "000";
      if (z.startsWith("10")) {
        v = v.slice(2);
        c += 2;
      } else if (z.startsWith("111")) {
        v = v.slice(3);
        c += 8;
      } else {
        const e = eStep(trim0("0" + v.slice(3)));
        ans = e === null ? null : [e[0] + c + 2, e[1]];
        stepCache.set(key, ans);
        return ans;
      }
    }
    const [l, s] = canon(v.slice(1));
    ans = [11 + c + l, s];
  }
  stepCache.set(key, ans);
  return ans;
}

// Suffix-only prefix tree. A frontier entry counts all ternary residue
// prefixes of the current depth that reach the same nonempty suffix without
// first returning to empty or halting.
let frontier = new Map([["", 1n]]);
const returnCounts = Array(DEPTH + 1).fill(0n);
const haltCounts = Array(DEPTH + 1).fill(0n);
const activeCounts = Array(DEPTH + 1).fill(0n);
const stateCounts = Array(DEPTH + 1).fill(0);

for (let depth = 1; depth <= DEPTH; depth++) {
  const next = new Map();
  for (const [w, count] of frontier) {
    for (let r = 0; r < 3; r++) {
      const result = step(w, r);
      if (result === null) {
        haltCounts[depth] += count;
      } else if (result[1] === "") {
        returnCounts[depth] += count;
      } else {
        next.set(result[1], (next.get(result[1]) || 0n) + count);
      }
    }
  }
  frontier = next;
  activeCounts[depth] = [...frontier.values()].reduce((a, b) => a + b, 0n);
  stateCounts[depth] = frontier.size;
}

// I9 root: collect completed first-return residue words.
let n = 9n;
let w = "";
let block = "";
let blocks = 0;
const rootLengthCounts = new Map();
const rootWordCounts = new Map();
const rootDigits = [];
let terminalAt = null;

for (let t = 0; t < ROOT_RETURNS; t++) {
  const r = Number(n % 3n);
  rootDigits.push(r);
  block += String(r);
  const result = step(w, r);
  if (result === null) {
    terminalAt = t;
    break;
  }
  const c = BigInt(result[0]);
  const nextW = result[1];
  const delta = 3n * c - 8n * D[r];
  const nextN = 8n * ((n - D[r]) / 3n) + c;
  if (3n * nextN !== 8n * n + delta) {
    throw new Error("affine recurrence identity failed");
  }
  n = nextN;
  w = nextW;
  if (w === "") {
    blocks++;
    rootLengthCounts.set(block.length, (rootLengthCounts.get(block.length) || 0) + 1);
    rootWordCounts.set(block, (rootWordCounts.get(block) || 0) + 1);
    block = "";
  }
}

const itineraryBlockStats = [];
const digitString = rootDigits.join("");
for (let k = 1; k <= 8; k++) {
  const counts = new Map();
  for (let i = 0; i + k <= digitString.length; i++) {
    const word = digitString.slice(i, i + k);
    counts.set(word, (counts.get(word) || 0) + 1);
  }
  const total = digitString.length - k + 1;
  const bins = 3 ** k;
  const expected = total / bins;
  let chiSquare = 0;
  let min = Infinity;
  let max = -Infinity;
  let zeroBins = 0;
  for (let j = 0; j < bins; j++) {
    const word = j.toString(3).padStart(k, "0");
    const observed = counts.get(word) || 0;
    min = Math.min(min, observed);
    max = Math.max(max, observed);
    if (observed === 0) zeroBins++;
    chiSquare += (observed - expected) ** 2 / expected;
  }
  itineraryBlockStats.push({ k, total, bins, min, max, zeroBins, chiSquare });
}

const totalAtDepth = 3n ** BigInt(DEPTH);
let returnNumerator = 0n;
let haltNumerator = 0n;
let returnKraft = 0;
let haltKraft = 0;
for (let m = 1; m <= DEPTH; m++) {
  const extensionFactor = 3n ** BigInt(DEPTH - m);
  returnNumerator += returnCounts[m] * extensionFactor;
  haltNumerator += haltCounts[m] * extensionFactor;
  returnKraft += Number(returnCounts[m]) / Math.pow(3, m);
  haltKraft += Number(haltCounts[m]) / Math.pow(3, m);
}
const active = activeCounts[DEPTH];
if (returnNumerator + haltNumerator + active !== totalAtDepth) {
  throw new Error("prefix-tree mass accounting failed");
}

const lengthTable = [];
for (let m = 1; m <= Math.min(16, DEPTH); m++) {
  const expected = Number(returnCounts[m]) / Math.pow(3, m);
  const observed = rootLengthCounts.get(m) || 0;
  lengthTable.push({
    length: m,
    firstReturnCodewords: String(returnCounts[m]),
    haarLengthProbability: expected,
    rootCount: observed,
    rootFrequency: blocks ? observed / blocks : 0,
  });
}

const report = {
  firstReturnTree: {
    depth: DEPTH,
    activeSuffixStates: stateCounts[DEPTH],
    activeResiduePrefixes: String(active),
    activePrefixesAtMost2PowDepth: active <= 2n ** BigInt(DEPTH),
    survivalProbability: Number(active) / Number(totalAtDepth),
    returnKraftMassThroughDepth: returnKraft,
    haltKraftMassThroughDepth: haltKraft,
    massAccountingExact: true,
    terminalWordsByDepth: haltCounts.slice(1).map(String),
  },
  I9Root: {
    requestedReturns: ROOT_RETURNS,
    completedFirstReturnBlocks: blocks,
    terminalAt,
    itineraryBlockStats,
    unfinishedBlockAtEnd: block,
    topFirstReturnWords: [...rootWordCounts.entries()]
      .sort((a, b) => b[1] - a[1])
      .slice(0, 12)
      .map(([word, count]) => ({ word, count })),
    lengthTable,
  },
  cacheSizes: { firstExit: exitCache.size, step: stepCache.size },
};

process.stdout.write(JSON.stringify(report, null, 2) + "\n");
