#!/usr/bin/env node
"use strict";

// Exact BigInt sweep of the F321 dangerous H^n F anchor family.
// No floating point, randomness, or external dependencies.
//
// The target predecessor is
//   a_k = (2^(24k+25) - 42k - 58) / 7,
// and any MiddleOdd predecessor with first counter a_k must lie in
//   2*a_k + 1 <= a + d <= 4*a_k.
//
// We follow the exact source CounterMove map from (1,1), jump complete
// High/Far runs using closed forms, and enumerate/inspect every state in
// each target band. The run-level 2-adic scan is exact up to cap 64; a
// direct state-by-state checker validates k<=100 and selected large windows.

function highGuard(a, d, j) {
  // After j High moves, A_j >= D_j+2 iff
  // a+d+4+j >= 2^(j+1) * (d+3).
  return a + d + 4n + BigInt(j) >= (2n ** BigInt(j + 1)) * (d + 3n);
}

function farGuard(a, d, j) {
  // After j Far moves, D_j >= 3*A_j+1 iff
  // d+a+7+6j >= 4^(j+1) * (a+2).
  return d + a + 7n + 6n * BigInt(j) >= (4n ** BigInt(j + 1)) * (a + 2n);
}

function maximalRunLength(guard, a, d) {
  if (!guard(a, d, 0)) return 0;
  let lo = 0, hi = 1;
  while (guard(a, d, hi)) {
    lo = hi;
    hi *= 2;
    if (hi > 1000000) throw new Error("run-length search exceeded safety bound");
  }
  // Both guard differences are strictly decreasing in j, so binary search
  // finds the first failing j, i.e. the exact number of legal moves.
  while (hi - lo > 1) {
    const mid = Math.floor((lo + hi) / 2);
    if (guard(a, d, mid)) lo = mid;
    else hi = mid;
  }
  return hi;
}

function jumpHigh(a, d, j) {
  const p = 2n ** BigInt(j);
  const c = d + 3n;
  return [a - c * (p - 1n) + BigInt(j), c * p - 3n];
}

function jumpFar(a, d, j) {
  const p = 4n ** BigInt(j);
  const c = a + 2n;
  return [c * p - 2n, d - c * (p - 1n) + 6n * BigInt(j)];
}

function step(a, d) {
  if (a >= d + 2n) return [a - d - 2n, 2n * d + 3n, "H"];
  if (a === d + 1n) return [a, d, "HALT"];
  if (a === d) return [2n * a + 4n, 1n, "E"];
  if (d >= 3n * a + 1n) return [4n * a + 6n, d - 3n * a, "F"];
  return [
    4n * a + 6n,
    (d - a) % 2n === 0n ? 2n : 1n,
    (d - a) % 2n === 0n ? "ME" : "MO"
  ];
}

function v2Capped(x, cap = 64) {
  if (x === 0n) return cap;
  let n = 0;
  while (n < cap && (x & 1n) === 0n) {
    x >>= 1n;
    n++;
  }
  return n;
}

function highFirst(a, d, j) {
  const c = d + 3n;
  const p = 2n ** BigInt(j);
  return a - c * (p - 1n) + BigInt(j);
}

function farFirst(a, j) {
  return (a + 2n) * (4n ** BigInt(j)) - 2n;
}

function intervalHasMultiple(C, start, end, r) {
  if (start > end) return false;
  const mod = 1n << BigInt(r);
  const s = BigInt(start), e = BigInt(end);
  let rem = (-C) % mod;
  if (rem < 0n) rem += mod;
  let first = rem;
  if (first < s) first += ((s - first + mod - 1n) / mod) * mod;
  return first <= e;
}

function highRunMaximumV2(a, d, target, lastJ) {
  let maximum = 0, hit = false;
  // Directly inspect the first 64 positions.
  for (let j = 0; j <= Math.min(lastJ, 63); j++) {
    const diff = highFirst(a, d, j) - target;
    const v = v2Capped(diff);
    if (v > maximum) maximum = v;
    if (diff === 0n) hit = true;
  }

  if (lastJ >= 64) {
    // For j>=64 and r<=64:
    // A_j-target == (a+d+3-target)+j (mod 2^r).
    const C = a + d + 3n - target;
    let lo = 0, hi = 65;
    while (hi - lo > 1) {
      const mid = (lo + hi) >> 1;
      if (intervalHasMultiple(C, 64, lastJ, mid)) lo = mid;
      else hi = mid;
    }
    if (lo > maximum) maximum = lo;

    // A_j is strictly decreasing, so exact equality can be checked by
    // locating its unique crossing of target.
    const first = highFirst(a, d, 0);
    const last = highFirst(a, d, lastJ);
    if (first >= target && last <= target) {
      let l = 0, h = lastJ;
      while (h - l > 1) {
        const mid = Math.floor((l + h) / 2);
        if (highFirst(a, d, mid) > target) l = mid;
        else h = mid;
      }
      if (highFirst(a, d, h) === target) hit = true;
    }
  }
  return { maximum, hit };
}

function farRunMaximumV2(a, target, lastJ) {
  let maximum = 0, hit = false;
  // For j>=32, (a+2)*4^j is divisible by 2^64, so
  // A_j-target == -2-target (mod 2^r) for every r<=64.
  for (let j = 0; j <= Math.min(lastJ, 31); j++) {
    const diff = farFirst(a, j) - target;
    const v = v2Capped(diff);
    if (v > maximum) maximum = v;
    if (diff === 0n) hit = true;
  }

  if (lastJ >= 32) {
    const v = v2Capped(-2n - target);
    if (v > maximum) maximum = v;

    // A_j is strictly increasing, so check its unique crossing of target.
    const first = farFirst(a, 0);
    const last = farFirst(a, lastJ);
    if (first <= target && last >= target) {
      let l = 0, h = lastJ;
      while (h - l > 1) {
        const mid = Math.floor((l + h) / 2);
        if (farFirst(a, mid) < target) l = mid;
        else h = mid;
      }
      if (farFirst(a, h) === target) hit = true;
    }
  }
  return { maximum, hit };
}

function enterWindow(a, d, lower) {
  // Stop at the first authentic root state with a+d >= lower.
  while (a + d < lower) {
    if (a >= d + 2n) {
      const length = maximalRunLength(highGuard, a, d);
      const need = lower - (a + d); // High increments a+d by exactly one.
      const j = need >= BigInt(length) ? length : Number(need);
      [a, d] = jumpHigh(a, d, j);
    } else if (d >= 3n * a + 1n) {
      const length = maximalRunLength(farGuard, a, d);
      const need = (lower - (a + d) + 5n) / 6n; // Far increments sum by six.
      const j = need >= BigInt(length) ? length : Number(need);
      [a, d] = jumpFar(a, d, j);
    } else {
      const [A, D, branch] = step(a, d);
      if (branch === "HALT") throw new Error("unexpected root halt");
      a = A;
      d = D;
    }
  }
  return [a, d];
}

function scanWindow(a, d, target, upper) {
  let width = 0, maximum = 0, hit = false;
  // Every state in the closed sum band is covered, including run endpoints.
  while (a + d <= upper) {
    if (a >= d + 2n) {
      const length = maximalRunLength(highGuard, a, d);
      const allowed = upper - (a + d);
      const lastJ = allowed >= BigInt(length - 1) ? length - 1 : Number(allowed);
      const result = highRunMaximumV2(a, d, target, lastJ);
      if (result.maximum > maximum) maximum = result.maximum;
      if (result.hit) hit = true;
      [a, d] = jumpHigh(a, d, lastJ + 1);
      width += lastJ + 1;
    } else if (d >= 3n * a + 1n) {
      const length = maximalRunLength(farGuard, a, d);
      const allowed = (upper - (a + d)) / 6n;
      const lastJ = allowed >= BigInt(length - 1) ? length - 1 : Number(allowed);
      const result = farRunMaximumV2(a, target, lastJ);
      if (result.maximum > maximum) maximum = result.maximum;
      if (result.hit) hit = true;
      [a, d] = jumpFar(a, d, lastJ + 1);
      width += lastJ + 1;
    } else {
      const diff = a - target;
      const v = v2Capped(diff);
      if (v > maximum) maximum = v;
      if (diff === 0n) hit = true;
      const [A, D, branch] = step(a, d);
      if (branch === "HALT") throw new Error("unexpected root halt");
      a = A;
      d = D;
      width++;
    }
  }
  return { a, d, width, maximum, hit };
}

function directWindow(a, d, target, upper) {
  let width = 0, maximum = 0, hit = false;
  while (a + d <= upper) {
    const diff = a - target;
    const v = v2Capped(diff);
    if (v > maximum) maximum = v;
    if (diff === 0n) hit = true;
    const [A, D, branch] = step(a, d);
    if (branch === "HALT") throw new Error("unexpected root halt");
    a = A;
    d = D;
    width++;
  }
  return { a, d, width, maximum, hit };
}

function targetFirstCounter(k) {
  return (2n ** BigInt(24 * k + 25) - 42n * BigInt(k) - 58n) / 7n;
}

function main() {
  const maxK = Number(process.argv[2] || 3000);
  if (!Number.isSafeInteger(maxK) || maxK < 0) throw new Error("maxK must be a nonnegative safe integer");

  let a = 1n, d = 1n, maxObserved = 0;
  const spikes = [], exactHits = [], capped = [];
  const samples = new Set([305, 1202, 2263, 2999]);
  const sampleChecks = [];

  for (let k = 0; k <= maxK; k++) {
    const target = targetFirstCounter(k);
    const lower = 2n * target + 1n;
    const upper = 4n * target;
    [a, d] = enterWindow(a, d, lower);
    const startA = a, startD = d;
    const fast = scanWindow(a, d, target, upper);
    a = fast.a;
    d = fast.d;

    if (fast.hit) exactHits.push(k);
    if (fast.maximum === 64) capped.push(k);
    if (fast.maximum > maxObserved) maxObserved = fast.maximum;
    if (fast.maximum >= 22) spikes.push({ k, maxV2: fast.maximum, width: fast.width });

    // Full direct validation for the first 101 windows and selected later
    // windows where the compressed 2-adic branch is exercised.
    if (k <= 100 || samples.has(k)) {
      const direct = directWindow(startA, startD, target, upper);
      const same = direct.width === fast.width &&
        direct.maximum === fast.maximum && direct.hit === fast.hit &&
        direct.a === fast.a && direct.d === fast.d;
      if (!same) throw new Error("direct validation mismatch at k=" + k);
      if (samples.has(k)) sampleChecks.push({ k, width: direct.width, maxV2: direct.maximum, same });
    }
  }

  const firstBeyond24 = spikes.find(x => x.maxV2 > 24) || null;
  process.stdout.write(JSON.stringify({
    maxK, maxObserved, firstBeyond24, exactHits, capped, spikes, sampleChecks
  }, null, 2) + "\n");
}

main();
