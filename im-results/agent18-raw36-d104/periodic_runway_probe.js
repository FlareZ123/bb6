#!/usr/bin/env node
"use strict";

const assert = require("node:assert/strict");

const STEPS = 10_000_000;
const OFFSET = 1_000_000;
const SIZE = 2_000_000;

// Each entry is [writeBit, direction (+1 right / -1 left), nextState].
// State order is A,B,C,D,E,F. F0 is the sole undefined transition.
const T = [
  [[1, 1, 1], [1, -1, 3]],
  [[1, 1, 2], [0, 1, 1]],
  [[0, 1, 3], [1, 1, 5]],
  [[0, -1, 3], [0, -1, 4]],
  [[1, 1, 0], [1, -1, 4]],
  [null, [0, -1, 3]],
];

const S0 = "111011011000";
const S1 = "1111111111000";
const Q = [1, 1, 1, 1, 1, 0];

const tape = new Uint8Array(SIZE);
let head = OFFSET;
let state = 0;
let lo = head;
let hi = head;
const epochs = [];
let rightMacro = null;
let leftMacro = null;

function bits(from, to, source = tape) {
  let out = "";
  for (let p = from; p <= to; p++) out += source[p] ? "1" : "0";
  return out;
}

function verifyMacro(step, span, count, delta, scannedBit, expectedWindow, expectedChanges) {
  assert.equal(state, 0, "macro must start in A");
  assert.equal(tape[head], scannedBit, "unexpected scanned symbol");

  const before = bits(head - span, head + span);
  assert.equal(before, expectedWindow, "sampled local window changed");

  const copy = tape.slice();
  let x = head;
  let q = state;
  for (let i = 0; i < count; i++) {
    const transition = T[q][copy[x]];
    assert.notEqual(transition, null, "macro encountered the undefined F0 transition");
    copy[x] = transition[0];
    x += transition[1];
    q = transition[2];
  }

  assert.equal(q, 0, "macro must return to A");
  assert.equal(x - head, delta, "unexpected macro displacement");
  const after = bits(x - span, x + span, copy);
  assert.equal(after, before, "local window is not reproduced");

  const changed = [];
  for (let p = head - 40; p <= head + 40; p++) {
    if (copy[p] !== tape[p]) changed.push(p - head);
  }
  assert.deepEqual(changed, expectedChanges, "unexpected local write footprint");

  return {
    step,
    startState: "A",
    scannedBit,
    transitions: count,
    displacement: delta,
    windowRadius: span,
    window: before,
    changedOffsets: changed,
  };
}

function recordEpoch(step) {
  if (state !== 4 || head !== lo || tape[head] !== 1) return;

  let p = head;
  let n = 0;
  while (tape[p] === 1) {
    n++;
    p++;
  }
  assert.equal(tape[p], 0, "epoch unary prefix must end in zero");
  p++;

  let b = 0;
  while (p + 5 <= hi) {
    let matches = true;
    for (let j = 0; j < 6; j++) {
      if (tape[p + j] !== Q[j]) {
        matches = false;
        break;
      }
    }
    if (!matches) break;
    b++;
    p += 6;
  }

  epochs.push({
    step,
    head: head - OFFSET,
    n,
    b,
    suffix: bits(p, hi),
    hi: hi - OFFSET,
  });
}

const expectedEpochs = [
  [542, 8, 0, S0],
  [1320, 10, 1, S1],
  [3954, 12, 4, S0],
  [12308, 14, 9, S1],
  [42574, 16, 20, S0],
  [156112, 18, 41, S1],
  [596426, 20, 84, S0],
  [2328780, 22, 169, S1],
  [9201606, 24, 340, S0],
];

for (let i = 0; i < STEPS; i++) {
  const transition = T[state][tape[head]];
  if (transition === null) {
    throw new Error("machine halted at step " + i + " in F0");
  }
  tape[head] = transition[0];
  head += transition[1];
  state = transition[2];
  if (head < lo) lo = head;
  if (head > hi) hi = head;

  const step = i + 1;
  recordEpoch(step);

  if (step === 2_999_363) {
    leftMacro = verifyMacro(
      step, 15, 8, -6, 1,
      "1111110111110111110111110111110",
      [-7, -1]
    );
  }
  if (step === 9_999_761) {
    rightMacro = verifyMacro(
      step, 20, 18, 6, 0,
      "11101111101111101111010011101111101111101",
      [0, 1, 2, 3, 6, 7, 8, 9]
    );
  }
}

const stableEpochs = epochs.filter(e => e.suffix === S0 || e.suffix === S1);
assert.equal(stableEpochs.length, expectedEpochs.length);
for (let i = 0; i < stableEpochs.length; i++) {
  const e = stableEpochs[i];
  assert.deepEqual([e.step, e.n, e.b, e.suffix], expectedEpochs[i]);
  assert.equal(e.head, -e.n);
  assert.equal(e.hi, 6 * e.b + e.suffix.length);
  if (i + 1 < stableEpochs.length) {
    const next = stableEpochs[i + 1];
    assert.equal(next.n, e.n + 2);
    assert.equal(next.b, 2 * e.b + 1 + (i % 2));
    assert.equal(next.suffix, i % 2 === 0 ? S1 : S0);
  }
}

assert.ok(rightMacro && leftMacro, "both glider samples must have been checked");
assert.deepEqual(
  [state, head - OFFSET, lo - OFFSET, hi - OFFSET],
  [4, 1670, -26, 2140],
  "unexpected 10M final configuration"
);

const mismatchPositions = [];
for (let p = lo - OFFSET; p <= hi - OFFSET; p++) {
  const expected = ((p % 6) + 6) % 6 === 0 ? 0 : 1;
  if (tape[OFFSET + p] !== expected) mismatchPositions.push(p);
}
assert.deepEqual(mismatchPositions, [
  -23, -22, -21, -20, -19, -17, -14, -13, -12, -10, -9, -6,
  1670, 1671, 2136, 2137, 2138, 2139, 2140,
]);

for (let p = -5; p <= 2135; p++) {
  if (p === 1670 || p === 1671) continue;
  const expected = ((p % 6) + 6) % 6 === 0 ? 0 : 1;
  assert.equal(tape[OFFSET + p], expected, "periodic corridor mismatch at " + p);
}

console.log(JSON.stringify({
  steps: STEPS,
  final: {
    state: "E",
    head: head - OFFSET,
    visited: [lo - OFFSET, hi - OFFSET],
    periodicBackground: "0(11111)*",
    mismatchPositions,
  },
  epochs: stableEpochs,
  gliders: {
    right18Plus6: rightMacro,
    left8Minus6: leftMacro,
  },
}, null, 2));
