#!/usr/bin/env node
"use strict";

// Reproduce the finite experiment for F412's one-hole fOpenLeaf table.
// Slot order is A0,A1,B0,B1,...,F0,F1; a move is {write,right,next}.
// The Lean proof is the zipCycle certificate in F412Raw10RefinedGraft.lean;
// this script is an independent, bounded diagnostic, not the proof.

const base = [
  { write: 1, right: true,  next: 1 }, // A0 = 1RB
  { write: 0, right: false, next: 3 }, // A1 = 0LD
  { write: 1, right: false, next: 2 }, // B0 = 1LC
  { write: 0, right: true,  next: 5 }, // B1 = 0RF
  { write: 1, right: true,  next: 5 }, // C0 = 1RF
  { write: 0, right: true,  next: 3 }, // C1 = 0RD
  { write: 0, right: true,  next: 4 }, // D0 = 0RE
  { write: 1, right: false, next: 1 }, // D1 = 1LB
  { write: 1, right: true,  next: 2 }, // E0 = 1RC
  null,                                  // E1 = hole
  { write: 1, right: false, next: 3 }, // F0 = 1LD
  { write: 0, right: true,  next: 0 }, // F1 = 0RA
];

// Sparse-tape simulation keeps the 100,000-step experiment linear-time.
function simulate(e1, limit) {
  const table = base.slice();
  table[9] = e1;
  const tape = new Map();
  let state = 0, head = 0, steps = 0, e1Reads = 0;
  let periodMinHead = null, entry8 = null, return16 = null;
  while (steps < limit) {
    const bit = tape.get(head) ?? 0;
    if (state === 4 && bit === 1) e1Reads++;
    const move = table[state * 2 + bit];
    if (move === null) return { halted: true, steps, e1Reads, periodMinHead };
    tape.set(head, move.write);
    head += move.right ? 1 : -1;
    state = move.next;
    steps++;
    if (steps === 8) {
      entry8 = { state, head };
      periodMinHead = head;
    }
    if (steps > 8 && steps <= 16) periodMinHead = Math.min(periodMinHead, head);
    if (steps === 16) return16 = { state, head };
  }
  return { halted: false, steps, e1Reads, periodMinHead, entry8, return16, final: { state, head } };
}

// Exact finite zipper states for the Lean zipCycle check.
function zipStep(z, table) {
  const bit = z.left[0] ?? 0;
  const move = table[z.state * 2 + bit];
  if (move === null) return null;
  if (move.right) {
    return {
      state: move.next, head: z.head + 1,
      left: [z.right[0] ?? 0, move.write, ...z.left.slice(1)],
      right: z.right.slice(1),
    };
  }
  return {
    state: move.next, head: z.head - 1,
    left: z.left.slice(1), right: [move.write, ...z.right],
  };
}
function zipperAt(e1, limit) {
  const table = base.slice();
  table[9] = e1;
  let z = { state: 0, head: 0, left: [], right: [] };
  let entry8 = null, return16 = null;
  for (let steps = 1; steps <= limit; steps++) {
    z = zipStep(z, table);
    if (z === null) return null;
    if (steps === 8) entry8 = z;
    if (steps === 16) return16 = z;
  }
  return { entry8, return16 };
}

const completions = [null];
for (let write = 0; write <= 1; write++) {
  for (const right of [false, true]) {
    for (let next = 0; next < 6; next++) completions.push({ write, right, next });
  }
}
const runs = completions.map((e1) => ({ e1, ...simulate(e1, 100000) }));
const zipper = zipperAt(null, 16);
const c = zipper.entry8, d = zipper.return16;
const padEq = (xs, ys) => {
  const n = Math.max(xs.length, ys.length);
  for (let i = 0; i < n; i++) if ((xs[i] ?? 0) !== (ys[i] ?? 0)) return false;
  return true;
};
const retainedLeftEq =
  padEq(c.left.slice(0, c.head + 1), d.left.slice(0, d.head + 1));
const retainedRightEq = padEq(c.right, d.right);
const cycleShape =
  c.state === 3 && c.head === 0 &&
  JSON.stringify(c.left) === JSON.stringify([0, 1]) &&
  JSON.stringify(c.right) === JSON.stringify([0]) &&
  d.state === 3 && d.head === 2 &&
  JSON.stringify(d.left) === JSON.stringify([0, 0, 0, 1]) &&
  JSON.stringify(d.right) === JSON.stringify([0]) &&
  d.head - c.head === 2 && retainedLeftEq && retainedRightEq;

const summary = {
  completions: runs.length,
  stepLimit: 100000,
  allUnhalted: runs.every((r) => !r.halted),
  allAvoidE1: runs.every((r) => r.e1Reads === 0),
  allCycleStaysOnRightHalfLine: runs.every((r) => r.periodMinHead !== null && r.periodMinHead >= 0),
  cycleShape,
  retainedLeftEq,
  retainedRightEq,
  entryAfter8: c,
  returnAfter16: d,
  finalStates: [...new Set(runs.map((r) => r.final.state))],
  finalHeads: [...new Set(runs.map((r) => r.final.head))],
};

if (
  !summary.allUnhalted ||
  !summary.allAvoidE1 ||
  !summary.allCycleStaysOnRightHalfLine ||
  !summary.cycleShape
) {
  console.error(JSON.stringify(summary, null, 2));
  process.exit(1);
}
console.log(JSON.stringify(summary, null, 2));
