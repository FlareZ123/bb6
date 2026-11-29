#!/usr/bin/env node
"use strict";

// Recompute the source-defined incoming blank-delay sets and the weighted
// dominators for every component in merges.json / weighted.json.
// No dependencies beyond Node's standard library.

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");

const here = __dirname;
const mergesPath = path.join(here, "merges.json");
const weightedPath = path.join(here, "weighted.json");
const mergesText = fs.readFileSync(mergesPath, "utf8");
const weightedText = fs.readFileSync(weightedPath, "utf8");
const merges = JSON.parse(mergesText);
const weighted = JSON.parse(weightedText);

function parseLiteral(s) {
  const chunks = s.replace(/_/g, "").match(/.{3}/g) || [];
  if (chunks.length !== 12) throw new Error(`expected 12 transitions: ${s}`);
  return chunks.map(x => x === "---" ? -1 :
    Number(x[0]) * 12 + (x[1] === "R" ? 6 : 0) + x.charCodeAt(2) - 65);
}

// This is the finite definition of delays (zeroNext m) 0: for each d≤5,
// test every starting state and follow exactly d zero-writing transitions.
function sourceDelaySet(table) {
  const result = [];
  for (let d = 0; d < 6; d++) {
    let found = false;
    for (let start = 0; start < 6 && !found; start++) {
      let q = start;
      let live = true;
      for (let j = 0; j < d; j++) {
        const instruction = table[2 * q]; // blank-symbol transition
        if (instruction < 0 || instruction >= 12) {
          live = false; // halt or write one: no zeroNext edge
          break;
        }
        q = instruction % 6;
      }
      if (live && q === 0) found = true;
    }
    if (found) result.push(d);
  }
  return result;
}

function sameMembers(a, b) {
  return [...a].sort((x, y) => x - y).join(",") ===
    [...b].sort((x, y) => x - y).join(",");
}

function findComponentClass(component) {
  const cls = merges.classes.find(c =>
    c.group === component.group &&
    c.dominators.some(d =>
      sameMembers(d.members.map(local => c.members[local].index), component.indices)));
  if (!cls) throw new Error(`missing class for group ${component.group}`);
  const dominatorRecord = cls.dominators.find(d =>
    sameMembers(d.members.map(local => cls.members[local].index), component.indices));
  if (!dominatorRecord) throw new Error(`missing component for group ${component.group}`);
  return { cls, dominatorRecord };
}

function reconstructOffsets(cls, d) {
  const localMembers = new Set(d.members);
  const edges = cls.edges.filter(e => localMembers.has(e.from) && localMembers.has(e.to));
  const from = new Set(edges.map(e => e.from));
  const roots = d.members.filter(i => !from.has(i));
  if (roots.length !== 1) throw new Error(`component has ${roots.length} roots`);
  if (roots[0] !== d.primitiveDominator)
    throw new Error("edge root differs from primitive dominator");

  const offsets = new Map([[roots[0], 0]]);
  let changed = true;
  while (changed) {
    changed = false;
    for (const e of edges) {
      if (offsets.has(e.to) && !offsets.has(e.from)) {
        offsets.set(e.from, offsets.get(e.to) + e.fromSteps - e.toSteps);
        changed = true;
      }
      if (offsets.has(e.from) && !offsets.has(e.to)) {
        offsets.set(e.to, offsets.get(e.from) - e.fromSteps + e.toSteps);
        changed = true;
      }
    }
  }
  if (offsets.size !== d.members.length) throw new Error("merge edges do not span component");
  return { offsets, edges };
}

const errors = [];
const delayHistogram = {};
let componentMembers = 0;
let nonDominatorMembers = 0;
let rootEdges = 0;
let missingFiveStepMargin = 0;
let changedDominator = 0;
let maxDelay = 0;
let maxAbsOffset = 0;

for (const component of weighted.components) {
  const { cls, dominatorRecord: d } = findComponentClass(component);
  const { offsets, edges } = reconstructOffsets(cls, d);
  const byLiteralIndex = new Map(cls.members.map(m => [m.index, m]));

  const offsetByIndex = Object.fromEntries(
    d.members.map(local => [cls.members[local].index, offsets.get(local)]));
  const actualDelays = component.indices.map(i =>
    sourceDelaySet(parseLiteral(byLiteralIndex.get(i).literal)));
  const actualMax = actualDelays.map(ds => ds[ds.length - 1]);
  const primitiveMaximum = Math.max(...component.indices.map(i => offsetByIndex[i]));
  const primitiveDominator = component.indices.find(i => offsetByIndex[i] === primitiveMaximum);
  const primitiveOffsets = component.indices.map(i => offsetByIndex[i] - primitiveMaximum);
  const scoreByIndex = Object.fromEntries(component.indices.map((i, j) =>
    [i, offsetByIndex[i] + actualMax[j]]));
  const weightedMaximum = Math.max(...Object.values(scoreByIndex));
  const weightedOffsets = component.indices.map(i => scoreByIndex[i] - weightedMaximum);
  const storedDominatorScore = scoreByIndex[component.dominator];

  const checks = {
    delay: JSON.stringify(actualMax) === JSON.stringify(component.delays),
    primitiveOffsets: JSON.stringify(primitiveOffsets) === JSON.stringify(component.primitiveOffsets),
    primitiveDominator: offsetByIndex[component.primitiveDominator] === primitiveMaximum,
    weightedOffsets: JSON.stringify(weightedOffsets) === JSON.stringify(component.weightedOffsets),
    weightedDominator: storedDominatorScore === weightedMaximum,
    allWeightedOffsetsNonpositive: weightedOffsets.every(x => x <= 0),
    componentSpanned: offsets.size === d.members.length
  };
  if (Object.values(checks).some(ok => !ok)) {
    errors.push({ group: component.group, indices: component.indices, checks,
      actualMax, storedDelays: component.delays, primitiveOffsets,
      storedPrimitiveOffsets: component.primitiveOffsets, weightedOffsets,
      storedWeightedOffsets: component.weightedOffsets, storedDominator: component.dominator });
  }

  componentMembers += component.indices.length;
  nonDominatorMembers += component.indices.length - 1;
  rootEdges += edges.length;
  missingFiveStepMargin += component.primitiveOffsets.filter(x => x > -5).length - 1;
  if (component.dominator !== component.primitiveDominator) changedDominator++;
  for (const dly of actualMax) {
    delayHistogram[dly] = (delayHistogram[dly] || 0) + 1;
    maxDelay = Math.max(maxDelay, dly);
  }
  for (const offset of Object.values(offsetByIndex))
    maxAbsOffset = Math.max(maxAbsOffset, Math.abs(offset));
}

const pendingGroups = merges.pending || [];
const pending = new Set(pendingGroups);
const overlap = weighted.components.filter(x => pending.has(x.group)).map(x => x.group);
if (overlap.length) errors.push({ issue: "pending-overlay-overlap", groups: overlap });

const report = {
  schema: "agent20-rooted-merge-weighted-audit-v1",
  components: weighted.components.length,
  canonicalClasses: merges.classes.length,
  componentLiteralOccurrences: componentMembers,
  nonDominatorMembers,
  exactRootMergeEdges: rootEdges,
  primitiveComparisonsWithoutFiveStepMargin: missingFiveStepMargin,
  componentsWhoseWeightedDominatorDiffersFromPrimitiveDominator: changedDominator,
  maximumSourceDefinedBlankDelay: maxDelay,
  sourceDelayHistogram: delayHistogram,
  maximumAbsolutePrimitiveOffset: maxAbsOffset,
  excludedPendingGroups: pendingGroups,
  pendingOverlayOverlap: overlap.length,
  mismatches: errors.length,
  inputSha256: {
    merges: crypto.createHash("sha256").update(mergesText).digest("hex"),
    weighted: crypto.createHash("sha256").update(weightedText).digest("hex")
  }
};

console.log(JSON.stringify(report, null, 2));
if (errors.length) {
  console.error(JSON.stringify(errors.slice(0, 30), null, 2));
  process.exitCode = 1;
}
