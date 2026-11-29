#!/usr/bin/env node
"use strict";

// Reproduce the source-SCC census for the active within-group macro graph.
// Run from any directory: node im-results/agent20-roster-merge/macro-scc-analysis.cjs
// Add --json to emit the full source-SCC certificate (group + member indices).

const fs = require("node:fs");
const path = require("node:path");

const base = __dirname;
const forest = JSON.parse(fs.readFileSync(path.join(base, "macro-forest.json"), "utf8"));
const merges = JSON.parse(fs.readFileSync(path.join(base, "macro-merges.json"), "utf8"));
const potential = JSON.parse(fs.readFileSync(path.join(base, "macro-potential.json"), "utf8"));
const candidates = [...merges.dom, ...potential.novel];

function tarjan(nodes, adjacency) {
  let nextIndex = 0;
  const stack = [];
  const onStack = new Set();
  const index = new Map();
  const low = new Map();
  const components = [];

  function visit(v) {
    index.set(v, nextIndex);
    low.set(v, nextIndex);
    nextIndex += 1;
    stack.push(v);
    onStack.add(v);

    for (const w of adjacency.get(v)) {
      if (!index.has(w)) {
        visit(w);
        low.set(v, Math.min(low.get(v), low.get(w)));
      } else if (onStack.has(w)) {
        low.set(v, Math.min(low.get(v), index.get(w)));
      }
    }

    if (low.get(v) === index.get(v)) {
      const component = [];
      let w;
      do {
        w = stack.pop();
        onStack.delete(w);
        component.push(w);
      } while (w !== v);
      component.sort((a, b) => a - b);
      components.push(component);
    }
  }

  for (const v of nodes) if (!index.has(v)) visit(v);
  return components;
}

function increment(bucket, size) {
  const key = size === 1 ? "1" : size === 2 ? "2" : "3plus";
  bucket[key] += 1;
  bucket.vertices += size;
}

const summary = {
  groups: forest.length,
  vertices: 0,
  candidateArcDeclarations: 0,
  candidateArcs: 0,
  components: 0,
  sourceComponents: 0,
  nonSourceComponents: 0,
  source: { "1": 0, "2": 0, "3plus": 0, vertices: 0 },
  nonSource: { "1": 0, "2": 0, "3plus": 0, vertices: 0 },
  selectedRepresentatives: 0,
  forestEdges: 0,
  selectedMismatches: [],
  unreachableVertices: [],
};
const sourceSccs = [];
const nodeIndex = [];
let nextSourceSccId = 0;

for (const group of forest) {
  const nodes = group.members.map((member) => member.j);
  const active = new Set(nodes);
  const adjacency = new Map(nodes.map((node) => [node, []]));
  const uniqueArcs = new Set();

  for (const edge of candidates) {
    if (edge.group !== group.group || !active.has(edge.from) || !active.has(edge.to)) continue;
    // WeightedTransfer premise e.to proves conclusion e.from.
    const key = `${edge.to}->${edge.from}`;
    uniqueArcs.add(key);
    adjacency.get(edge.to).push(edge.from);
  }

  const components = tarjan(nodes, adjacency);
  const componentOf = new Map();
  components.forEach((component, i) => component.forEach((node) => componentOf.set(node, i)));
  const hasIncoming = new Set();
  for (const [source, targets] of adjacency) {
    for (const target of targets) {
      const fromComponent = componentOf.get(source);
      const toComponent = componentOf.get(target);
      if (fromComponent !== toComponent) hasIncoming.add(toComponent);
    }
  }

  const selected = new Set(group.selected);
  const sourceComponents = [];
  for (let i = 0; i < components.length; i += 1) {
    const component = components[i];
    const isSource = !hasIncoming.has(i);
    const representatives = component.filter((node) => selected.has(node));
    if (isSource) {
      increment(summary.source, component.length);
      summary.sourceComponents += 1;
      sourceComponents.push(component);
      if (representatives.length !== 1 || representatives[0] !== component[0]) {
        summary.selectedMismatches.push({ group: group.group, component, representatives });
      }
    } else {
      increment(summary.nonSource, component.length);
      summary.nonSourceComponents += 1;
      if (representatives.length !== 0) {
        summary.selectedMismatches.push({ group: group.group, component, representatives, unexpectedNonSourceSeed: true });
      }
    }
  }

  // Assign stable source-SCC IDs in group/minimum-member order.
  sourceComponents.sort((a, b) => a[0] - b[0]);
  const sourceIdByNode = new Map();
  for (const component of sourceComponents) {
    const id = nextSourceSccId++;
    sourceSccs.push({ id, group: group.group, representative: component[0], members: component });
    for (const node of component) sourceIdByNode.set(node, id);
  }

  // Independently check the emitted forest and record each vertex's selected root.
  const forestAdj = new Map(nodes.map((node) => [node, []]));
  for (const edge of group.edges) forestAdj.get(edge.to).push(edge.from);
  const rootOf = new Map();
  const queue = [];
  for (const root of selected) {
    rootOf.set(root, root);
    queue.push(root);
  }
  for (let i = 0; i < queue.length; i += 1) {
    for (const target of forestAdj.get(queue[i])) {
      if (!rootOf.has(target)) {
        rootOf.set(target, rootOf.get(queue[i]));
        queue.push(target);
      }
    }
  }
  for (const node of nodes) {
    if (!rootOf.has(node)) summary.unreachableVertices.push({ group: group.group, node });
  }

  for (const member of group.members) {
    nodeIndex.push({
      group: group.group,
      local_index: member.j,
      table: member.s,
      selected: selected.has(member.j),
      forest_root_index: rootOf.get(member.j),
      source_scc_id: sourceIdByNode.has(member.j) ? sourceIdByNode.get(member.j) : null,
    });
  }

  summary.vertices += nodes.length;
  summary.candidateArcDeclarations += uniqueArcs.size;
  summary.forestEdges += group.edges.length;
  summary.selectedRepresentatives += group.selected.length;
}

summary.candidateArcs = summary.candidateArcDeclarations;
summary.components = summary.sourceComponents + summary.nonSourceComponents;
summary.unusedCandidateArcs = summary.candidateArcs - summary.forestEdges;
summary.seedLowerBound = summary.sourceComponents;
summary.seedUpperBound = summary.selectedRepresentatives;
summary.minimumSeedSetVerifiedByScript = summary.selectedMismatches.length === 0
  && summary.unreachableVertices.length === 0
  && summary.seedLowerBound === summary.seedUpperBound;

const indexPayload = {
  schema: "bb6-within-group-source-scc-index-v1",
  graph: {
    vertices: nodeIndex.length,
    groups: forest.length,
    unique_directed_arcs: summary.candidateArcs,
    arc_orientation: "source=e.to (known bound) -> target=e.from (transferred bound)",
  },
  source_scc_count: sourceSccs.length,
  source_scc_size_distribution: sourceSccs.reduce((counts, component) => {
    const key = String(component.members.length);
    counts[key] = (counts[key] || 0) + 1;
    return counts;
  }, {}),
  source_sccs: sourceSccs,
  nodes: nodeIndex,
};

console.log(JSON.stringify(summary, null, 2));
if (process.argv.includes("--json")) console.log(JSON.stringify(indexPayload, null, 2));
if (process.argv.includes("--write-index")) {
  fs.writeFileSync(
    path.join(base, "macro-source-scc-index.json"),
    JSON.stringify(indexPayload, null, 2) + "\n",
  );
}
if (!summary.minimumSeedSetVerifiedByScript || nodeIndex.length !== 865 || sourceSccs.length !== 684) process.exitCode = 1;
