#!/usr/bin/env node
"use strict";

// Exhaustively enumerate every ternary residue prefix from the empty suffix.
// Paths are aggregated by exact binary suffix; all path multiplicities are
// BigInts. A null step is a terminal event. Mass is checked at every depth.

const MAX_DEPTH = 108;
const MAX_STATES = 500_000;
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

let frontier = new Map([["", 1n]]);
const haltCounts = Array(MAX_DEPTH + 1).fill(0n);
const rows = [];
const allSuffixes = new Set([""]);
let cumulativeHalts = 0n;
let firstTerminalDepth = null;
let massChecksPassed = true;
let overflow = false;

for (let depth = 1; depth <= MAX_DEPTH; depth++) {
  const next = new Map();
  let haltsAtDepth = 0n;
  for (const [w, count] of frontier) {
    for (let r = 0; r < 3; r++) {
      const result = step(w, r);
      if (result === null) {
        haltsAtDepth += count;
      } else {
        next.set(result[1], (next.get(result[1]) || 0n) + count);
        allSuffixes.add(result[1]);
      }
    }
  }
  haltCounts[depth] = haltsAtDepth;
  cumulativeHalts += haltsAtDepth;
  if (haltsAtDepth > 0n && firstTerminalDepth === null) firstTerminalDepth = depth;

  const survivors = [...next.values()].reduce((a, b) => a + b, 0n);
  let weightedHaltPrefixes = 0n;
  for (let m = 1; m <= depth; m++) {
    weightedHaltPrefixes += haltCounts[m] * 3n ** BigInt(depth - m);
  }
  const totalPrefixes = 3n ** BigInt(depth);
  if (weightedHaltPrefixes + survivors !== totalPrefixes) {
    massChecksPassed = false;
    throw new Error("prefix mass accounting failed at depth " + depth);
  }

  rows.push({
    depth,
    frontierSuffixStates: next.size,
    haltsAtDepth: String(haltsAtDepth),
    cumulativeHaltingCylinders: String(cumulativeHalts),
    survivingPrefixes: String(survivors),
    haltingDensity: Number(weightedHaltPrefixes) / Number(totalPrefixes),
  });
  frontier = next;
  if (frontier.size > MAX_STATES) {
    overflow = true;
    break;
  }
}

const last = rows[rows.length - 1];
const report = {
  initialSuffix: "",
  maximumDepthRequested: MAX_DEPTH,
  depthCompleted: last.depth,
  overflow,
  firstTerminalDepth,
  haltingCylindersAtDepth108: String(haltCounts[108]),
  survivingPrefixesAtDepth108: last.depth === 108 ? last.survivingPrefixes : null,
  haltingDensityAtDepth108: last.depth === 108 ? last.haltingDensity : null,
  massChecksPassed,
  uniqueSuffixesSeen: allSuffixes.size,
  cacheSizes: { firstExit: exitCache.size, step: stepCache.size },
  terminalLayers: rows.filter(row => row.haltsAtDepth !== "0"),
  finalLayers: rows.slice(-5),
};

process.stdout.write(JSON.stringify(report, null, 2) + "\n");
