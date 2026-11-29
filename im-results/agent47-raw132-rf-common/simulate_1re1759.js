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

const hubTime = n => 48 * 2 ** n + 3 * n * n + 8 * n - 66;
const trailingOnes = n => {
  let count = 0;
  while (n > 0 && n % 2 === 1) {
    count++;
    n = Math.floor(n / 2);
  }
  return count;
};

const ones = new Set();
let state = 0; // A
let head = 0;
let fVisits = 0;
let c1Visits = 0;
let currentN = null;
let counterCount = 0;
let lastValue = -1;
let counterStartStep = null;
let lastCounterStep = null;
let hole = null;
let lastHub = null;
const completedIntervals = [];

function finishCounterInterval(hubStep) {
  if (currentN === null) return;

  const n = currentN;
  const expectedValues = 2 ** (n + 1);
  const incrementTotal = lastCounterStep - counterStartStep;
  const overflow = hubStep - lastCounterStep;
  assert.equal(counterCount, expectedValues);
  assert.equal(lastValue, expectedValues - 1);
  assert.equal(counterStartStep - hubTime(n), 2 * n + 7);
  assert.equal(incrementTotal, 24 * 2 ** n - 4 * n - 16);
  assert.equal(overflow, 24 * 2 ** n + 8 * n + 20);
  assert.equal(hubStep - hubTime(n), 48 * 2 ** n + 6 * n + 11);
  completedIntervals.push({
    n,
    counterWidth: n + 1,
    counterValues: counterCount,
    startStep: counterStartStep,
    lastValueStep: lastCounterStep,
    nextHubStep: hubStep,
    entrySteps: counterStartStep - hubTime(n),
    incrementSteps: incrementTotal,
    secondPhaseSteps: overflow,
  });
}

for (let step = 0; step < maxSteps; step++) {
  const symbol = ones.has(head) ? 1 : 0;

  if (state === 5 && symbol === 1) {
    hole = { after: step, haltScore: step + 1, state: "F", symbol: 1, head };
    break;
  }

  if (state === 5) {
    if (fVisits >= 1) {
      finishCounterInterval(step);
      const n = fVisits;
      const positions = [...ones];
      const min = Math.min(head, ...positions);
      const max = Math.max(head, ...positions);
      assert.equal(head, n + 6);
      assert.equal(positions.length, 2 * n + 5);
      assert.equal(min, 1 - n);
      assert.equal(max, n + 5);
      assert.equal(step, hubTime(n));
      lastHub = { n, step, head, ones: positions.length, min, max };
      currentN = n;
      counterCount = 0;
      lastValue = -1;
      counterStartStep = null;
      lastCounterStep = null;
    }
    fVisits++;
  }

  // Stable counter snapshots: E scans the leading blank immediately before
  //   1 b0 1 b1 ... 1 b_n 1,
  // with b0...b_n little-endian. The leading blank is the head cell.
  if (state === 4 && symbol === 0 && currentN !== null) {
    const positions = [...ones];
    const min = Math.min(head, ...positions);
    const max = Math.max(head, ...positions);
    const n = currentN;
    const width = n + 1;

    if (head === min && min === 1 - n && max === n + 4) {
      let valid = true;
      let value = 0;
      for (let j = 0; j <= width; j++) {
        if (!ones.has(min + 2 * j + 1)) valid = false;
      }
      for (let j = 0; j < width; j++) {
        if (ones.has(min + 2 * j + 2)) value += 2 ** j;
      }

      if (valid && value !== lastValue) {
        assert.equal(value, counterCount, `counter order n=${n}, step=${step}`);
        if (counterCount === 0) {
          counterStartStep = step;
          assert.equal(step - hubTime(n), 2 * n + 7);
        } else {
          const incrementCost = step - lastCounterStep;
          assert.equal(incrementCost, 8 + 4 * trailingOnes(counterCount - 1));
        }
        lastValue = value;
        lastCounterStep = step;
        counterCount++;
      }
    }
  }

  if (state === 2 && symbol === 1) {
    c1Visits++;
    assert.equal(head, Math.max(...ones), `C1 not at rightmost 1, step=${step}`);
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

const partialInterval = currentN === null ? null : {
  n: currentN,
  expectedCounterValues: 2 ** (currentN + 1),
  observedCounterValues: counterCount,
  lastCounterValue: lastValue,
  startStep: counterStartStep,
};

console.log(JSON.stringify({
  table: "1RB0LD1RC1RC0RD1RF0RE1LA1LD1RE0LA---",
  maxSteps,
  executed: hole ? hole.after : maxSteps,
  hole,
  fVisits,
  c1Visits,
  lastHub,
  completedIntervals,
  partialInterval,
  predictedNextHubTime: lastHub ? hubTime(lastHub.n + 1) : null,
  status: hole ? "HALT-COMPLETION-FOUND" : "EMPIRICAL-NO-HOLE-WITHIN-LIMIT",
}, null, 2));
