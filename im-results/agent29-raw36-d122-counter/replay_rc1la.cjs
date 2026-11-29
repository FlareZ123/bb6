#!/usr/bin/env node
"use strict";
const transitions = [
  ["1RB", "1LD"], ["1RC", "0RB"], ["0RD", null],
  ["0LD", "1RE"], ["1LA", "0RF"], ["1RC", "1LA"],
];
const args = process.argv.slice(2);
const stepArg = args.find((x) => /^\d+$/.test(x));
const stepLimit = stepArg ? Number(stepArg) : 50_000_000;
const detectCycle = args.includes("--cycle");
const ones = new Set();
const seen = detectCycle ? new Map() : null;
const first = [];
let state = 0, head = 0, halt = null, cycle = null;
let checkpoints = 0, maxAbsHead = 0, maxHead = 0, minHead = 0;
for (let step = 0; step < stepLimit; step++) {
  const read = ones.has(head) ? 1 : 0;
  const transition = transitions[state][read];
  if (transition === null) {
    halt = { step, state: "ABCDEF"[state], head, read };
    break;
  }
  const write = Number(transition[0]);
  const direction = transition[1];
  const nextState = transition.charCodeAt(2) - 65;
  if (write) ones.add(head); else ones.delete(head);
  head += direction === "R" ? 1 : -1;
  state = nextState;
  maxAbsHead = Math.max(maxAbsHead, Math.abs(head));
  maxHead = Math.max(maxHead, head);
  minHead = Math.min(minHead, head);
  if (state === 0 && head === 1 && !ones.has(1) && ones.has(0) && ones.has(2)) {
    checkpoints++;
    if (first.length < 40) {
      let rightmost = -1;
      for (const p of ones) if (p > rightmost) rightmost = p;
      let R = "";
      for (let p = 3; p <= rightmost; p++) R += ones.has(p) ? "1" : "0";
      first.push({ checkpoint: checkpoints - 1, step: step + 1, R });
    }
    if (detectCycle) {
      const key = [...ones].sort((a, b) => a - b).join(",");
      const previous = seen.get(key);
      if (previous !== undefined) {
        cycle = {
          firstStep: previous.step, repeatedStep: step + 1,
          periodSteps: step + 1 - previous.step,
          firstCheckpoint: previous.checkpoint, repeatedCheckpoint: checkpoints,
          periodCheckpoints: checkpoints - previous.checkpoint,
        };
        break;
      }
      seen.set(key, { step: step + 1, checkpoint: checkpoints });
    }
  }
}
console.log(JSON.stringify({
  stepLimit, simulatedSteps: halt?.step ?? cycle?.repeatedStep ?? stepLimit,
  halt, cycle, detectCycle, checkpoints, uniqueCanonical: seen?.size ?? null,
  maxAbsHead, minHead, maxHead, onesAtEnd: ones.size, first,
}, null, 2));
