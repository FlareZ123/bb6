#!/usr/bin/env node
"use strict";

// Third-hole exploratory sweep over the 563 canonical eight-hole residuals.
// Candidate side cycles are not trusted until checked by Lean
// residualWitnessOK. No-cycle branches are retained as seven-hole residuals;
// a bounded search miss is never treated as a nonhalting proof.

const fs = require("node:fs");
const inputPath = "im-results/agent47-rooted-tnf/root-sibling-second-hole-quotient.json";
const outDir = "im-results/agent47-rooted-tnf";
const input = JSON.parse(fs.readFileSync(inputPath, "utf8"));
if (input.canonical_open_residuals.length !== 563)
  throw new Error("Expected the source-checked target frontier size of 563");

const slots = ["A0","A1","B0","B1","C0","C1","D0","D1","E0","E1","F0","F1"];
const moves = [..."ABCDEF"].flatMap(q =>
  [..."01"].flatMap(b => [..."LR"].map(d => b + d + q))
);
const nextState = move => "ABCDEF".indexOf(move[2]);

function sameSet(a, b) {
  return a.size === b.size && [...a].every(x => b.has(x));
}

// Same finite translated half-line recurrence search used by the second-hole
// sweep. CAP=60 is an exploration horizon, not a completeness theorem.
function findSideCycle(table, cap = 60) {
  let state = "A", head = 0;
  const ones = new Set(), history = [];
  for (let step = 0; step <= cap; step++) {
    let lo = head, hi = head;
    for (let entry = step - 1; entry >= 0; entry--) {
      const old = history[entry];
      lo = Math.min(lo, old.head);
      hi = Math.max(hi, old.head);
      if (old.state !== state) continue;
      const displacement = head - old.head;
      if (displacement >= 0) {
        const oldTail = new Set([...old.ones]
          .filter(x => x >= lo).map(x => x + displacement));
        const newTail = new Set([...ones]
          .filter(x => x - displacement >= lo));
        if (sameSet(oldTail, newTail))
          return { entry, period: step - entry, right: true,
            boundary: lo, displacement };
      }
      if (displacement <= 0) {
        const oldTail = new Set([...old.ones]
          .filter(x => x <= hi).map(x => x + displacement));
        const newTail = new Set([...ones]
          .filter(x => x - displacement <= hi));
        if (sameSet(oldTail, newTail))
          return { entry, period: step - entry, right: false,
            boundary: hi, displacement };
      }
    }
    history.push({ state, head, ones: new Set(ones) });
    const move = table[state + Number(ones.has(head))];
    if (!move) return null;
    if (move[0] === "1") ones.add(head);
    else ones.delete(head);
    head += move[1] === "R" ? 1 : -1;
    state = move[2];
  }
  return null;
}

function hasClosedABSubsystem(table) {
  return ["A","B"].every(state =>
    [0,1].every(bit => {
      const move = table[state + bit];
      return !!move && nextState(move) <= 1;
    })
  );
}

const witnesses = [], residuals = [], twoState = [];
let rawOrdinary = 0, canonicalOrdinary = 0, noncanonical = 0;
for (const base of input.canonical_open_residuals) {
  const table = {};
  for (let i = 0; i < 12; i++)
    if (base.table[i] !== null) table[slots[i]] = base.table[i];
  const cut = Math.max(base.cut, nextState(base.grandchild) + 1);

  for (const thirdMove of moves) {
    rawOrdinary++;
    if (nextState(thirdMove) > cut) {
      noncanonical++;
      continue;
    }
    canonicalOrdinary++;
    const refined = { ...table, [base.second_hole_slot]: thirdMove };
    const cycle = findSideCycle(refined, 60);
    if (cycle) {
      witnesses.push({
        parent: base.parent, child: base.child,
        grandchild: base.grandchild, third_move: thirdMove,
        entry: cycle.entry, period: cycle.period, right: cycle.right,
        boundary: cycle.boundary, displacement: cycle.displacement
      });
      continue;
    }
    if (hasClosedABSubsystem(refined)) {
      twoState.push({
        parent: base.parent, child: base.child,
        grandchild: base.grandchild, third_move: thirdMove
      });
      continue;
    }
    residuals.push({
      parent: base.parent, child: base.child,
      grandchild: base.grandchild, third_move: thirdMove,
      third_hole_slot: base.second_hole_slot, cut,
      table: slots.map(slot => refined[slot] ?? null)
    });
  }
}

const periodCounts = {};
for (const w of witnesses)
  periodCounts[w.period] = (periodCounts[w.period] || 0) + 1;

const expected = {
  rawOrdinary: 13512, canonicalOrdinary: 10516, noncanonical: 2996,
  witnesses: 4343, twoState: 0, residuals: 6173
};
const observed = {
  rawOrdinary, canonicalOrdinary, noncanonical,
  witnesses: witnesses.length, twoState: twoState.length, residuals: residuals.length
};
for (const [key, value] of Object.entries(expected))
  if (observed[key] !== value)
    throw new Error(`Count mismatch ${key}: ${observed[key]} != ${value}`);

const summary = {
  status: "bounded computational candidate; third-hole Lean validation pending",
  source_manifest: inputPath,
  side_cycle_search_cap: 60,
  method: "Expand each of the 563 canonical eight-hole residuals at its next undefined slot; test the 24 ordinary moves for a translated half-line cycle through 60 steps; retain all other canonical successors as seven-hole residuals; quotient noncanonical labels.",
  counts: {
    eight_hole_parents: 563,
    raw_ordinary_successors: rawOrdinary,
    canonical_ordinary_successors: canonicalOrdinary,
    noncanonical_successors_quotiented: noncanonical,
    side_cycle_candidates: witnesses.length,
    two_state_closures: twoState.length,
    canonical_open_seven_hole_residuals: residuals.length
  },
  side_cycle_period_counts: periodCounts,
  maximum_candidate_period: Math.max(...witnesses.map(w => w.period)),
  nominal_canonical_cylinder_mass: {
    before: 563 * 25 ** 8,
    after: residuals.length * 25 ** 7,
    delta: 563 * 25 ** 8 - residuals.length * 25 ** 7,
    remaining_fraction: residuals.length / (563 * 25),
    reduction_percent: 100 * (1 - residuals.length / (563 * 25))
  },
  lean_status: "The 4,343 cycle records are candidates only; validate each with residualWitnessOK before claiming nonhalting."
};

fs.writeFileSync(`${outDir}/root-sibling-third-hole-summary.json`,
  JSON.stringify(summary, null, 2) + "\n");
fs.writeFileSync(`${outDir}/root-sibling-third-hole-witnesses.json`,
  JSON.stringify(witnesses, null, 2) + "\n");
const shardSize = 2000;
for (let i = 0; i < residuals.length; i += shardSize) {
  const shard = String(Math.floor(i / shardSize)).padStart(3, "0");
  fs.writeFileSync(`${outDir}/root-sibling-third-hole-residuals-${shard}.json`,
    JSON.stringify(residuals.slice(i, i + shardSize), null, 2) + "\n");
}
fs.writeFileSync(`${outDir}/root-sibling-third-hole-two-state.json`,
  JSON.stringify(twoState, null, 2) + "\n");
console.log(JSON.stringify({ summary, output_files: [
  "root-sibling-third-hole-summary.json",
  "root-sibling-third-hole-witnesses.json",
  "root-sibling-third-hole-residuals-000.json",
  "root-sibling-third-hole-residuals-001.json",
  "root-sibling-third-hole-residuals-002.json",
  "root-sibling-third-hole-residuals-003.json",
  "root-sibling-third-hole-two-state.json"
]}, null, 2));
