#!/usr/bin/env node
"use strict";

// Reproduce a finite-prefix 3-adic orbit probe for Cryptid D's I9 section.
// This is evidence about a 100,000-return prefix, not an all-time proof.

const LIMIT = 100_000;
const MAX_K = 8;
const D = [3n, 4n, 2n];
const RULES = [
  [1, 1, 1], [0, 1, 4],
  [1, -1, 2], [0, 1, 0],
  [1, -1, 0], [1, -1, 3],
  [1, -1, 2], [1, -1, 5],
  [0, -1, 2], [0, -1, 1],
  [1, -1, 4], null,
];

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

const moduli = Array.from({ length: MAX_K }, (_, i) => 3n ** BigInt(i + 1));
const allSeen = moduli.map(() => new Set());
const emptySeen = moduli.map(() => new Set());
const suffixes = new Set();

let n = 9n;
let w = "";
let emptyVisits = 0;
let maxSuffixLength = 0;
let terminalAt = null;

for (let t = 0; t < LIMIT; t++) {
  suffixes.add(w);
  maxSuffixLength = Math.max(maxSuffixLength, w.length);
  const r = Number(n % 3n);
  const result = step(w, r);
  if (result === null) {
    terminalAt = t;
    break;
  }

  for (let j = 0; j < moduli.length; j++) {
    const residue = String(n % moduli[j]);
    allSeen[j].add(residue);
    if (w === "") emptySeen[j].add(residue);
  }
  if (w === "") emptyVisits++;

  const c = BigInt(result[0]);
  const nextW = result[1];
  const delta = 3n * c - 8n * D[r];
  const nextN = 8n * ((n - D[r]) / 3n) + c;
  if (3n * nextN !== 8n * n + delta) {
    throw new Error("affine recurrence identity failed");
  }
  n = nextN;
  w = nextW;
}

function missing(seen, modulus) {
  const out = [];
  for (let x = 0n; x < modulus; x++) {
    if (!seen.has(String(x))) out.push(String(x));
  }
  return out;
}

const coverage = moduli.map((m, i) => ({
  k: i + 1,
  modulus: String(m),
  allResidues: allSeen[i].size,
  allMissing: missing(allSeen[i], m),
  emptySuffixResidues: emptySeen[i].size,
  emptySuffixMissing: missing(emptySeen[i], m),
}));

const report = {
  seed: 9,
  requestedReturns: LIMIT,
  completedReturns: terminalAt === null ? LIMIT : terminalAt,
  terminalAt,
  emptySuffixVisits: emptyVisits,
  distinctSuffixes: suffixes.size,
  maxSuffixLength,
  finalNBits: n.toString(2).length,
  finalSuffix: w,
  coverage,
};

process.stdout.write(JSON.stringify(report, null, 2) + "\n");
