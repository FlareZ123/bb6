'use strict';
const fs = require('fs');
const path = require('path');

const dir = __dirname;
const raw = fs.readFileSync(path.join(dir, 'e4b14-unresolved.json'), 'utf8')
  .replace(/\\n$/, '').replace(/\n$/, '');
const unresolved = JSON.parse(raw);

// Exact trace with the original interval scan. Kept as an independent
// small-instance oracle for the sparse-RMQ implementation below.
function traceSlow(p, lim = 200) {
  let q = 0, x = 0, l = 0n, r = 0n, c = 0;
  const hist = [], seen = [new Map(), new Map()];
  for (let n = 0; n <= lim; n++) {
    for (const side of [0, 1]) {
      const near = side ? r : l, far = side ? l : r, key = q + ":" + c + ":" + near;
      for (const i of seen[side].get(key) || []) {
        const [px, pl, pr] = hist[i];
        if (side ? x < px : x > px) continue;
        let ext = 0;
        for (let j = i; j < n; j++)
          ext = Math.max(ext, side ? px - hist[j][0] : hist[j][0] - px);
        if (((far ^ (side ? pl : pr)) & ((1n << BigInt(ext)) - 1n)) === 0n)
          return ["ray", side, i, n - i, ext];
      }
      if (!seen[side].has(key)) seen[side].set(key, []);
      seen[side].get(key).push(n);
    }
    const v = p[2 * q + c];
    if (v === 0) return ["halt", n];
    if (v === 25) {
      if (p.filter(x => x === 25).length === 1) {
        if (p.includes(0)) throw Error("last-hole has another halt");
        return ["last", n];
      }
      return ["split", 2 * q + c, n];
    }
    if (n === lim) break;
    hist.push([x, l, r]);
    const w = v - 1; q = w >> 2; const z = BigInt((w >> 1) & 1);
    if (w & 1) { l = l * 2n + z; c = Number(r & 1n); r = r >> 1n; x++; }
    else { r = r * 2n + z; c = Number(l & 1n); l = l >> 1n; x--; }
  }
  return ["open", lim];
}

// Same exact ray predicate, but range extrema are O(1) RMQ queries rather
// than rescanning every intervening head position for every candidate pair.
// minEnd[k][j] / maxEnd[k][j] cover the 2^k entries ending at j.
function traceFast(p, lim = 200) {
  let q = 0, x = 0, l = 0n, r = 0n, c = 0;
  const hist = [], seen = [new Map(), new Map()];
  const minEnd = [[]], maxEnd = [[]];

  function pushHistory() {
    const i = hist.length;
    hist.push([x, l, r]);
    minEnd[0][i] = x; maxEnd[0][i] = x;
    for (let k = 1; (1 << k) <= i + 1; k++) {
      const half = 1 << (k - 1);
      if (!minEnd[k]) { minEnd[k] = []; maxEnd[k] = []; }
      minEnd[k][i] = Math.min(minEnd[k - 1][i], minEnd[k - 1][i - half]);
      maxEnd[k][i] = Math.max(maxEnd[k - 1][i], maxEnd[k - 1][i - half]);
    }
  }
  function rangeMin(i, j) {
    const len = j - i + 1, k = Math.floor(Math.log2(len)), span = 1 << k;
    return Math.min(minEnd[k][i + span - 1], minEnd[k][j]);
  }
  function rangeMax(i, j) {
    const len = j - i + 1, k = Math.floor(Math.log2(len)), span = 1 << k;
    return Math.max(maxEnd[k][i + span - 1], maxEnd[k][j]);
  }

  for (let n = 0; n <= lim; n++) {
    for (const side of [0, 1]) {
      const near = side ? r : l, far = side ? l : r, stateKey = q * 2 + c;
      let byNear = seen[side].get(stateKey);
      if (!byNear) { byNear = new Map(); seen[side].set(stateKey, byNear); }
      const previous = byNear.get(near) || [];
      for (const i of previous) {
        const [px, pl, pr] = hist[i];
        if (side ? x < px : x > px) continue;
        const ext = side ? px - rangeMin(i, n - 1) : rangeMax(i, n - 1) - px;
        if (((far ^ (side ? pl : pr)) & ((1n << BigInt(ext)) - 1n)) === 0n)
          return ["ray", side, i, n - i, ext];
      }
      previous.push(n);
      byNear.set(near, previous);
    }
    const v = p[2 * q + c];
    if (v === 0) return ["halt", n];
    if (v === 25) {
      if (p.filter(x => x === 25).length === 1) {
        if (p.includes(0)) throw Error("last-hole has another halt");
        return ["last", n];
      }
      return ["split", 2 * q + c, n];
    }
    if (n === lim) break;
    pushHistory();
    const w = v - 1; q = w >> 2; const z = BigInt((w >> 1) & 1);
    if (w & 1) { l = l * 2n + z; c = Number(r & 1n); r = r >> 1n; x++; }
    else { r = r * 2n + z; c = Number(l & 1n); l = l >> 1n; x--; }
  }
  return ["open", lim];
}

// Cross-check the optimized interval-extrema query against the original
// predicate on each partial cylinder and five distinct completions.
let validationSamples = 0;
for (let i = 0; i < unresolved.length; i++) {
  const p = unresolved[i];
  const holes = p.map((v, j) => v === 25 ? j : -1).filter(j => j >= 0);
  if (holes.length !== 1)
    throw new Error("expected one hole in residual " + i + ", got " + holes.length);
  const slot = holes[0];
  const slowPartial = traceSlow(p, 1000), fastPartial = traceFast(p, 1000);
  if (JSON.stringify(slowPartial) !== JSON.stringify(fastPartial))
    throw new Error("RMQ partial mismatch " + i + ": " + JSON.stringify([slowPartial, fastPartial]));
  validationSamples++;
  for (const code of [0, 1, 7, 14, 24]) {
    const q = p.slice(); q[slot] = code;
    const slow = traceSlow(q, 1000), fast = traceFast(q, 1000);
    if (JSON.stringify(slow) !== JSON.stringify(fast))
      throw new Error("RMQ trace mismatch residual " + i + " code " + code + ": " + JSON.stringify([slow, fast]));
    validationSamples++;
  }
}

const results = [];
const cylinderCounts = {}, completionCounts = {};
let maxHalt = 0, openAt10k = 0, openAt100k = 0;
let cylindersClosed = 0, cylindersSplit = 0, completionCount = 0;
function bump(o, k) { o[k] = (o[k] || 0) + 1; }

// First extend each one-hole partial itself. A "last" result proves the
// entire 25-way cylinder (halt code included); a translated ray proves all
// completions nonhalting. Split into exact completions only when still open.
for (let i = 0; i < unresolved.length; i++) {
  const p = unresolved[i];
  const slot = p.findIndex(v => v === 25);
  const cylinder = traceFast(p, 100000);
  console.log("B1=14 residual " + i + ": partial " + JSON.stringify(cylinder));
  if (cylinder[0] !== "open") {
    cylindersClosed++;
    bump(cylinderCounts, cylinder[0]);
    if (cylinder[0] === "halt" || cylinder[0] === "last")
      maxHalt = Math.max(maxHalt, cylinder[1]);
    results.push({ kind: "cylinder", residual: i, slot, result: cylinder });
    continue;
  }
  cylindersSplit++;
  for (let code = 0; code < 25; code++) {
    const q = p.slice(); q[slot] = code;
    let r = traceFast(q, 10000);
    if (r[0] === "open") {
      openAt10k++;
      r = traceFast(q, 100000);
      if (r[0] === "open") openAt100k++;
    }
    bump(completionCounts, r[0]);
    if (r[0] === "halt") maxHalt = Math.max(maxHalt, r[1]);
    results.push({ kind: "completion", residual: i, slot, code, result: r });
    completionCount++;
  }
}
if (cylindersClosed * 25 + completionCount !== 600)
  throw new Error("cylinder/completion partition does not cover 600 cases");
const stats = {
  residualCylinders: unresolved.length,
  possibleCompletions: 600,
  cylindersClosed,
  cylindersSplit,
  completionCount,
  cylinderCounts,
  completionCounts,
  maxHalt,
  weightedBoundIfAllHalting: maxHalt + 6,
  openAt10k,
  openAt100k,
  traceEngine: "exact nested-BigInt-key sparse-RMQ ray replay with original-predicate sampling",
  validationSamples
};
fs.writeFileSync(path.join(dir, "e4b14-exhaust-stats.json"), JSON.stringify(stats, null, 2) + "\n");
fs.writeFileSync(path.join(dir, "e4b14-exhaust-results.json"), JSON.stringify(results) + "\n");
console.log(JSON.stringify(stats, null, 2));
