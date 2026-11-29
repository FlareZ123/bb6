#!/usr/bin/env node
"use strict";

// Reproduce a bounded trajectory for the second literal in community group H081.
// This is experimental evidence only; it is not a nonhalting proof.
const TABLE = "1RB0RF_1RC0LB_0RD---_0RE0RA_1LE0LF_0LB1LF";
const LIMIT = Number(process.argv[2] ?? 100_000_000);
if (!Number.isSafeInteger(LIMIT) || LIMIT < 1) throw new Error("steps must be a positive safe integer");

function parseTable(table) {
  const rows = table.split("_");
  if (rows.length !== 6 || rows.some((row) => row.length !== 6)) throw new Error("expected six rows of two three-character transitions");
  const transitions = [];
  for (const row of rows) for (let symbol = 0; symbol < 2; symbol += 1) {
    const code = row.slice(3 * symbol, 3 * symbol + 3);
    if (code === "---") { transitions.push(null); continue; }
    const write = Number(code[0]);
    const move = code[1] === "R" ? 1 : code[1] === "L" ? -1 : 0;
    const next = code.charCodeAt(2) - 65;
    if ((write !== 0 && write !== 1) || move === 0 || next < 0 || next >= 6) throw new Error(`invalid transition: ${code}`);
    transitions.push({ write, move, next });
  }
  return transitions;
}

const transitions = parseTable(TABLE);
const ones = new Set();
const visits = Array.from({ length: 6 }, () => [0, 0]);
const b0Right = [0, 0]; // [blank, one] immediately to the right on B0 visits
let state = 0, head = 0, minHead = 0, maxHead = 0, halt = null, executed = 0;

for (let step = 0; step < LIMIT; step += 1) {
  const symbol = ones.has(head) ? 1 : 0;
  visits[state][symbol] += 1;
  // B0 is the sole transition into C. It writes 1 and moves right.
  if (state === 1 && symbol === 0) b0Right[ones.has(head + 1) ? 1 : 0] += 1;
  const transition = transitions[2 * state + symbol];
  if (transition === null) {
    halt = { after: step, score: step + 1, state: String.fromCharCode(65 + state), symbol, head };
    executed = step;
    break;
  }
  if (transition.write === 1) ones.add(head); else ones.delete(head);
  head += transition.move;
  state = transition.next;
  minHead = Math.min(minHead, head);
  maxHead = Math.max(maxHead, head);
  executed = step + 1;
}
const stateNames = ["A", "B", "C", "D", "E", "F"];
const visitsByState = Object.fromEntries(stateNames.map((name, i) => [name, { zero: visits[i][0], one: visits[i][1] }]));
console.log(JSON.stringify({
  table: TABLE, limit: LIMIT, executed, halt, visits: visitsByState,
  b0RightNeighbor: { blank: b0Right[0], one: b0Right[1] },
  final: { state: stateNames[state], head, minHead, maxHead, ones: ones.size },
}, null, 2));
