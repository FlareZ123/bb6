#!/usr/bin/env node
"use strict";

/*
 * Correctly parameterized branch-29 signed-block family checker.
 *
 * IMPORTANT: the feeder parameter in signed_tree_experiment.py is t=k+1,
 * not 3(k+1).  The raw branch-29 feeder has c=3k+4; after its forced first F,
 * the signed block state is u=48(k+1), D=96(k+1)+18.
 *
 * This script verifies two exact all-parameter closures:
 *   (1) k = 1023 + 2048*j, j >= 0;
 *   (2) k = 2047 + 4096*n, n >= 0 (the odd j+1 half of k=2047 mod 2048).
 *
 * Other roster families are reported as not closed by the fixed-fuel splitter;
 * that is not a proof that they are open.  The remaining k=4095 mod 4096
 * cylinder is also not closed by this fixed-depth method.
 */

const K31 = [
  63, 126, 254, 278, 319, 383, 398, 463, 639, 719, 767,
  870, 894, 1023, 1046, 1071, 1126, 1174, 1199, 1231,
  1327, 1382, 1430, 1599, 1638, 1678, 1855, 1934, 1967,
  2046, 2047
];

const mod = (x, m) => ((x % m) + m) % m;

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a < 0n ? -a : a;
}

function lcm(a, b) {
  return a / gcd(a, b) * b;
}

function allowed(a, b) {
  const x = mod(a, 8n), y = mod(b, 4n);
  return (x === 0n && (y === 0n || y === 2n))
    || (x === 1n && (y === 0n || y === 1n || y === 2n))
    || (x === 2n && y === 2n)
    || (x === 3n && (y === 1n || y === 2n || y === 3n))
    || (x === 4n && y === 2n)
    || x === 5n
    || (x === 6n && y === 2n)
    || (x === 7n && (y === 2n || y === 3n));
}

function badInfo(u, D) {
  const a = -u - 3n;
  const b = 6n - 4n * u - D;
  const reasons = [];
  if (!allowed(a, b)) reasons.push("not-allowed");
  if (mod(a, 2n) === 0n && mod(b, 8n) !== 2n) reasons.push("even-not-2");
  if (mod(a, 8n) === 7n && mod(b, 8n) === 7n) reasons.push("7-7");
  if ((mod(a, 16n) === 1n || mod(a, 16n) === 5n) && mod(b, 8n) === 6n)
    reasons.push("1-or-5/6");
  if (mod(a, 32n) === 5n && mod(b, 16n) === 1n) reasons.push("5/1");
  return {
    bad: reasons.length > 0,
    reasons,
    a8: Number(mod(a, 8n)),
    b4: Number(mod(b, 4n)),
    a32: Number(mod(a, 32n)),
    b16: Number(mod(b, 16n))
  };
}

function splitPeriod(f) {
  const pu = 32n / gcd(f.uA, 32n);
  const pD = 16n / gcd(f.DA, 16n);
  return lcm(pu, pD);
}

function refine(f, P, residue) {
  return {
    uA: f.uA * P,
    uB: f.uA * residue + f.uB,
    DA: f.DA * P,
    DB: f.DA * residue + f.DB
  };
}

function safeFamily(f) {
  if (f.uA < 0n || f.uB <= 0n || f.DA < 0n || f.DB < 2n) return false;
  if (f.DA === 0n) return f.DB !== 4n;
  if (f.DB === 4n) return false;
  if (f.DB < 4n) return (4n - f.DB) % f.DA !== 0n;
  return true;
}

function children(f) {
  const u = f.uB, D = f.DB;
  const uEven = u % 2n === 0n;
  const D8 = mod(D, 8n);
  const out = [];
  if (uEven) {
    out.push({
      label: "F",
      family: {
        uA: f.uA / 2n,
        uB: u / 2n,
        DA: f.DA + 3n * f.uA,
        DB: D + 3n * u + 3n
      }
    });
  }
  if (!uEven && D8 === 0n) {
    out.push({
      label: "EF",
      family: {
        uA: f.uA + f.DA / 8n,
        uB: u + (D + 8n) / 8n,
        DA: f.DA / 4n,
        DB: D / 4n + 4n
      }
    });
  }
  if (uEven && D8 === 4n) {
    out.push({
      label: "SF",
      family: {
        uA: f.uA + f.DA / 8n,
        uB: u + (D + 20n) / 8n,
        DA: f.DA / 4n,
        DB: D / 4n - 1n
      }
    });
  }
  return out;
}

function analyzeFamily(label, initial, fuel) {
  let families = 0, leaves = 0, open = 0, maxDepth = 0, safeFamiliesChecked = 0;
  let maxPeriod = 1n, maxLocalSplit = 1n;
  const terminal = [];

  function visit(f, depth, path, offset, step, remaining) {
    families++;
    maxDepth = Math.max(maxDepth, depth);
    const P = splitPeriod(f);
    if (P > maxLocalSplit) maxLocalSplit = P;
    for (let residue = 0n; residue < P; residue++) {
      const g = refine(f, P, residue);
      if (g.uA % 32n !== 0n || g.DA % 16n !== 0n)
        throw new Error(`modular refinement failed for ${label}, path=${path}`);
      const nextOffset = offset + step * residue;
      const nextStep = step * P;
      if (nextStep > maxPeriod) maxPeriod = nextStep;

      const bi = badInfo(g.uB, g.DB);
      if (bi.bad) {
        leaves++;
        terminal.push({
          path, offset: nextOffset.toString(), period: nextStep.toString(),
          depth, reasons: bi.reasons, a8: bi.a8, b4: bi.b4, a32: bi.a32, b16: bi.b16
        });
        continue;
      }

      if (remaining === 0)
        throw new Error(`fuel exhausted for ${label}, path=${path}`);
      safeFamiliesChecked++;
      if (!safeFamily(g))
        throw new Error(`Safe invariant failed for ${label}, path=${path}`);

      const cs = children(g);
      if (cs.length === 0) {
        open++;
        continue;
      }
      for (const child of cs) {
        visit(child.family, depth + 1, path + child.label,
          nextOffset, nextStep, remaining - 1);
      }
    }
  }

  visit(initial, 0, "", 0n, 1n, fuel);
  return {
    label, families, terminalLeaves: leaves, openLeaves: open, maxDepth,
    maxParameterPeriod: maxPeriod.toString(),
    maxSingleSplit: maxLocalSplit.toString(),
    safeFamiliesChecked, terminal
  };
}

function residueInitial(r) {
  // t=k+1, k=r+2048*j; start=(48*t,96*t+18).
  return {
    uA: 98304n,
    uB: 48n * BigInt(r + 1),
    DA: 196608n,
    DB: 96n * BigInt(r + 1) + 18n
  };
}

const certified = [
  analyzeFamily(
    "k=1023+2048*j",
    residueInitial(1023),
    15
  ),
  analyzeFamily(
    "k=2047+4096*n (j=2*n)",
    { uA: 196608n, uB: 98304n, DA: 393216n, DB: 196626n },
    16
  )
];

for (const x of certified) {
  if (x.openLeaves !== 0) throw new Error(`open family in ${x.label}`);
}

function attemptFamily(label, initial, fuel) {
  try {
    const x = analyzeFamily(label, initial, fuel);
    return {
      label,
      status: x.openLeaves === 0 ? "closed-within-fuel32" : "open-leaf-within-fuel32",
      openLeaves: x.openLeaves,
      maxDepth: x.maxDepth
    };
  } catch (e) {
    if (!String(e).includes("fuel exhausted")) throw e;
    return { label, status: "fuel-exhausted-within-32" };
  }
}

const unresolved = [];
for (const r of K31) {
  if (r === 1023 || r === 2047) continue;
  unresolved.push(attemptFamily(
    `k=${r}+2048*j`,
    residueInitial(r),
    32
  ));
}
unresolved.push(attemptFamily(
  "k=4095+4096*n (odd-j half of k=2047+2048*j)",
  { uA: 196608n, uB: 196608n, DA: 393216n, DB: 393234n },
  32
));

console.log(JSON.stringify({
  sourceRosterSize: K31.length,
  certifiedFamilyCount: certified.length,
  certified,
  unresolved
}, null, 2));
