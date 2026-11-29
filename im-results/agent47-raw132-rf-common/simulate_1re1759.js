"use strict";

const assert = require("node:assert/strict");

// Raw132 E0=1LD/E1=1RE, residual 1759.
// The only unassigned transition is F1.
const table = [
  { write: 1, dir: 1, next: 1 },   // A0 = 1RB
  { write: 0, dir: -1, next: 3 },  // A1 = 0LD
  { write: 1, dir: 1, next: 2 },   // B0 = 1RC
  { write: 1, dir: 1, next: 2 },   // B1 = 1RC
  { write: 0, dir: 1, next: 3 },   // C0 = 0RD
  { write: 1, dir: 1, next: 5 },   // C1 = 1RF
  { write: 0, dir: 1, next: 4 },   // D0 = 0RE
  { write: 1, dir: -1, next: 0 },  // D1 = 1LA
  { write: 1, dir: -1, next: 3 },  // E0 = 1LD
  { write: 1, dir: 1, next: 4 },   // E1 = 1RE
  { write: 0, dir: -1, next: 0 },  // F0 = 0LA
  null,                             // F1 = undefined
];

const maxSteps = Number(process.argv[2] ?? 2_000_000);
assert(Number.isSafeInteger(maxSteps) && maxSteps > 0);

function hubTime(n) {
  return 48 * 2 ** n + 3 * n * n + 8 * n - 66;
}

const ones = new Set();
let state = 0; // A
let head = 0;
let fVisits = 0;
let c1Visits = 0;
let hole = null;
let lastHub = null;

for (let step = 0; step < maxSteps; step++) {
  const symbol = ones.has(head) ? 1 : 0;

  if (state === 5 && symbol === 1) {
    hole = { after: step, haltScore: step + 1, state: "F", symbol: 1, head };
    break;
  }

  if (state === 5) {
    if (fVisits >= 1) {
      const n = fVisits;
      const positions = [...ones];
      const min = Math.min(...positions);
      const max = Math.max(...positions);
      assert.equal(head, n + 6);
      assert.equal(positions.length, 2 * n + 5);
      assert.equal(min, 1 - n);
      assert.equal(max, n + 5);
      assert.equal(step, hubTime(n));
      lastHub = { n, step, head, ones: positions.length, min, max };
    }
    fVisits++;
  }

  if (state === 2 && symbol === 1) {
    c1Visits++;
    const rightmostOne = Math.max(...ones);
    assert.equal(head, rightmostOne, `C1 was not at the rightmost 1 at step ${step}`);
  }

  const tr = table[2 * state + symbol];
  if (tr === null) {
    hole = { after: step, haltScore: step + 1, state: "F", symbol: 1, head };
    break;
  }

  if (tr.write === 1) ones.add(head);
  else ones.delete(head);

  head += tr.dir;
  state = tr.next;
}

console.log(JSON.stringify({
  table: "1RB0LD1RC1RC0RD1RF0RE1LA1LD1RE0LA---",
  maxSteps,
  executed: hole ? hole.after : maxSteps,
  hole,
  fVisits,
  c1Visits,
  lastHub,
  predictedNextHubTime: lastHub ? hubTime(lastHub.n + 1) : null,
  status: hole ? "HALT-COMPLETION-FOUND" : "EMPIRICAL-NO-HOLE-WITHIN-LIMIT",
}, null, 2));
