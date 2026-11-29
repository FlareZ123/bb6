#!/usr/bin/env node
"use strict";

// Reproduce the second-hole quotient frontier manifest from the two committed
// first-level inputs. Candidate side cycles are subsequently checked in Lean by
// RootSiblingSecondHole.lean / residualWitnessOK; this script is not a proof.

const fs = require("node:fs");

const roster = JSON.parse(fs.readFileSync(
  "im-results/agent13-roster-convergence/canonical-124.json", "utf8"
));
const sweep = JSON.parse(fs.readFileSync(
  "im-results/agent47-rooted-tnf/root-sibling-first-hole-sweep.json", "utf8"
));

const slotNames = ["A0","A1","B0","B1","C0","C1","D0","D1","E0","E1","F0","F1"];
const byRaw = new Map(roster.entries.map(e => [e.raw_residual_index, e]));
const liveParents = new Set([0,2,4,6,8,9,10]);
const moves = [..."ABCDEF"].flatMap(q =>
  [..."01"].flatMap(b => [..."LR"].map(d => b + d + q))
);
const nextState = move => "ABCDEF".indexOf(move[2]);

function firstHole(table, cap = 10000) {
  let state = "A", head = 0;
  const ones = new Set();
  for (let step = 0; step <= cap; step++) {
    const slot = state + Number(ones.has(head));
    const move = table[slot];
    if (!move) return { step, slot };
    if (move[0] === "1") ones.add(head);
    else ones.delete(head);
    head += move[1] === "R" ? 1 : -1;
    state = move[2];
  }
  return null;
}

function sameSet(a, b) {
  return a.size === b.size && [...a].every(x => b.has(x));
}

// Finite translated half-line recurrence search, matching the data format
// consumed by the Lean finiteSideCycleCheck validator.
function findSideCycle(table, cap = 300) {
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

const specs = [], sideCycles = [], twoState = [], residuals = [];
let canonicalOrdinary = 0, noncanonicalOpen = 0;

for (const parent of sweep.parents.filter(p => liveParents.has(p.rawResidualIndex))) {
  const base = byRaw.get(parent.rawResidualIndex);
  if (!base) throw new Error(`Missing raw residual ${parent.rawResidualIndex}`);
  const cut1 = Math.max(2, nextState(parent.parentMove) + 1);

  for (const child of parent.openMoves) {
    if (nextState(child) > cut1) continue;

    const table = {};
    for (let i = 0; i < 12; i++)
      if (base.table[i] !== null) table[slotNames[i]] = base.table[i];
    table[parent.firstHoleSlot] = child;

    const hole = firstHole(table);
    if (!hole) throw new Error(`Missing second hole at ${parent.parentMove}/${child}`);

    const spec = {
      raw_residual_index: parent.rawResidualIndex,
      parent: parent.parentMove,
      child,
      step: hole.step,
      slot: hole.slot,
      cut2: Math.max(cut1, nextState(child) + 1)
    };
    specs.push(spec);

    for (const grandchild of moves) {
      const refined = { ...table, [hole.slot]: grandchild };
      const cycle = findSideCycle(refined, 300);
      if (cycle) {
        if (nextState(grandchild) > spec.cut2)
          throw new Error("Found a noncanonical side-cycle branch");
        sideCycles.push({ ...spec, grandchild, cycle });
        canonicalOrdinary++;
        continue;
      }

      const nextHole = firstHole(refined);
      if (!nextHole) {
        if (!hasClosedABSubsystem(refined) || nextState(grandchild) > spec.cut2)
          throw new Error("No-hole branch lacks the claimed A/B invariant");
        twoState.push({ ...spec, grandchild, table: refined });
        canonicalOrdinary++;
        continue;
      }

      if (nextState(grandchild) <= spec.cut2) {
        residuals.push({
          ...spec, grandchild,
          second_hole_step: nextHole.step,
          second_hole_slot: nextHole.slot,
          table: refined
        });
        canonicalOrdinary++;
      } else {
        noncanonicalOpen++;
      }
    }
  }
}

const expected = {
  specs: 61, sideCycles: 417, twoState: 4,
  residuals: 563, canonicalOrdinary: 984, noncanonicalOpen: 480
};
const observed = {
  specs: specs.length, sideCycles: sideCycles.length, twoState: twoState.length,
  residuals: residuals.length, canonicalOrdinary, noncanonicalOpen
};
for (const [key, value] of Object.entries(expected))
  if (observed[key] !== value)
    throw new Error(`Count mismatch for ${key}: ${observed[key]} != ${value}`);

const manifest = {
  status: "computational candidate; Lean source audit pending",
  sources: [
    "im-results/agent13-roster-convergence/canonical-124.json",
    "im-results/agent47-rooted-tnf/root-sibling-first-hole-sweep.json"
  ],
  method: "For each of the 61 canonical first-hole children, replay to the next undefined transition, split all 24 ordinary moves, search for one-sided translated cycles through 300 steps, prove the four no-hole cases have a closed A/B subsystem, and retain only canonical addresses at the updated TNF cut.",
  counts: {
    first_level_canonical_children: specs.length,
    second_hole_halt_branches: specs.length,
    ordinary_successors: specs.length * 24,
    canonical_ordinary_successors: canonicalOrdinary,
    side_cycle_candidates: sideCycles.length,
    two_state_invariant_branches: twoState.length,
    closed_canonical_ordinary_successors: sideCycles.length + twoState.length,
    canonical_open_eight_hole_residuals: residuals.length,
    noncanonical_open_successors_quotiented: noncanonicalOpen
  },
  nominal_canonical_cylinder_mass: {
    before: 61 * 25 ** 9,
    after: residuals.length * 25 ** 8,
    delta: 61 * 25 ** 9 - residuals.length * 25 ** 8,
    remaining_fraction: residuals.length / (61 * 25),
    reduction_percent: 100 * (1 - residuals.length / (61 * 25))
  },
  second_hole_specs: specs,
  side_cycle_witnesses: sideCycles.map(w => ({
    parent: w.parent, child: w.child, grandchild: w.grandchild,
    entry: w.cycle.entry, period: w.cycle.period,
    right: w.cycle.right, boundary: w.cycle.boundary,
    displacement: w.cycle.displacement
  })),
  two_state_closed_branches: twoState.map(w => ({
    parent: w.parent, child: w.child, grandchild: w.grandchild,
    step: w.step, slot: w.slot,
    table: slotNames.map(s => w.table[s] ?? null)
  })),
  canonical_open_residuals: residuals.map(w => ({
    parent: w.parent, child: w.child, grandchild: w.grandchild,
    first_hole_step: w.step, first_hole_slot: w.slot,
    second_hole_step: w.second_hole_step, second_hole_slot: w.second_hole_slot,
    cut: w.cut2, table: slotNames.map(s => w.table[s] ?? null)
  }))
};

const output = "im-results/agent47-rooted-tnf/root-sibling-second-hole-quotient.json";
fs.writeFileSync(output, JSON.stringify(manifest, null, 2) + "\n");
console.log(JSON.stringify({ output, counts: manifest.counts,
  mass: manifest.nominal_canonical_cylinder_mass }, null, 2));
