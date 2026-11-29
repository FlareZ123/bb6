#!/usr/bin/env node
"use strict";

/*
 * Parametric branch-29 signed-block tree certificate.
 *
 * This is not a finite scan over k.  For each residue r in the source-rooted
 * 31/2048 roster except r=2047, it proves closure for every k=r+2048*j,
 * j>=0, by splitting j into residue classes only when the exact modular
 * guards require it.  Each family state is affine in the residual parameter.
 *
 * State (u,D) transitions:
 *   F : (u/2, D+3u+3)                         if u is even
 *   EF: (u+(D+8)/8, D/4+4)                   if u is odd, D=0 mod 8
 *   SF: (u+(D+20)/8, D/4-1)                 if u is even, D=4 mod 8
 *
 * The five Bad clauses below are the exact modular leaves used by the
 * existing signed-tree experiment.  A split period makes u mod 32 and D
 * mod 16 constant on each affine subfamily, so both guards and Bad are
 * uniform for every residual parameter value.
 *
 * The exceptional r=2047 class is deliberately excluded: its k+1 has
 * unbounded 2-adic valuation as j varies, so this finite parametric tree
 * needs a separate induction on v2(j+1).
 */

const K31 = [
  63, 126, 254, 278, 319, 383, 398, 463, 639, 719, 767,
  870, 894, 1023, 1046, 1071, 1126, 1174, 1199, 1231,
  1327, 1382, 1430, 1599, 1638, 1678, 1855, 1934, 1967,
  2046, 2047
];
const K30 = K31.filter(r => r !== 2047);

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

// A family is (uA*n+uB, DA*n+DB).  This period makes both
// u mod 32 and D mod 16 constant after splitting n modulo P.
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

function analyzeResidue(r, fuel = 32) {
  let families = 0, leaves = 0, open = 0, maxDepth = 0, safeFamiliesChecked = 0;
  let maxPeriod = 1n, maxLocalSplit = 1n;
  const terminal = [];

  function visit(f, depth, path, offset, step, remaining) {
    if (remaining === 0) throw new Error(`fuel exhausted at r=${r}, path=${path}`);
    families++;
    maxDepth = Math.max(maxDepth, depth);

    const P = splitPeriod(f);
    if (P > maxLocalSplit) maxLocalSplit = P;
    for (let residue = 0n; residue < P; residue++) {
      const g = refine(f, P, residue);
      if (g.uA % 32n !== 0n || g.DA % 16n !== 0n)
        throw new Error(`modular refinement failed at r=${r}, path=${path}`);
      const nextOffset = offset + step * residue;
      const nextStep = step * P;
      if (nextStep > maxPeriod) maxPeriod = nextStep;

      const bi = badInfo(g.uB, g.DB);
      if (bi.bad) {
        leaves++;
        terminal.push({
          path,
          offset: nextOffset.toString(),
          period: nextStep.toString(),
          depth,
          reasons: bi.reasons,
          a8: bi.a8,
          b4: bi.b4,
          a32: bi.a32,
          b16: bi.b16
        });
        continue;
      }

      const cs = children(g);
      if (cs.length === 0) {
        open++;
        continue;
      }
      for (const child of cs) {
        safeFamiliesChecked++;
        if (!safeFamily(child.family))
          throw new Error(`Safe invariant failed for r=${r}, path=${path + child.label}`);
        visit(child.family, depth + 1, path + child.label,
          nextOffset, nextStep, remaining - 1);
      }
    }
  }

  // k = r + 2048*j; t=3(k+1); u=48t; D=96t+18.
  const initial = {
    uA: 294912n,
    uB: 144n * BigInt(r + 1),
    DA: 589824n,
    DB: 288n * BigInt(r + 1) + 18n
  };
  visit(initial, 0, "", 0n, 1n, fuel);
  return {
    residue: r,
    families,
    terminalLeaves: leaves,
    openLeaves: open,
    maxDepth,
    maxParameterPeriod: maxPeriod.toString(),
    maxSingleSplit: maxLocalSplit.toString(),
    safeFamiliesChecked,
    terminal
  };
}

const results = K30.map(r => analyzeResidue(r));
const failed = results.filter(x => x.openLeaves !== 0);
if (failed.length !== 0) {
  console.error(JSON.stringify(failed, null, 2));
  process.exit(1);
}

const summary = results.map(({residue, families, terminalLeaves, maxDepth,
  maxParameterPeriod, maxSingleSplit, safeFamiliesChecked}) => ({
  residue, families, terminalLeaves, maxDepth, maxParameterPeriod, maxSingleSplit,
  safeFamiliesChecked
}));
console.log(JSON.stringify({
  sourceRosterSize: K31.length,
  parametricClosedResidues: K30.length,
  exceptionalResidue: 2047,
  openLeaves: 0,
  maxDepth: Math.max(...summary.map(x => x.maxDepth)),
  maxParameterPeriod: Math.max(...summary.map(x => Number(x.maxParameterPeriod))),
  totalFamilies: summary.reduce((n, x) => n + x.families, 0),
  totalTerminalLeaves: summary.reduce((n, x) => n + x.terminalLeaves, 0),
  safeFamiliesChecked: summary.reduce((n, x) => n + x.safeFamiliesChecked, 0),
  summary
}, null, 2));
