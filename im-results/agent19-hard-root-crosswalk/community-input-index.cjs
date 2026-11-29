#!/usr/bin/env node
"use strict";

// Reproduce the community 515-group / 1,094-literal input index for the
// Agent19 historical hard-root crosswalk. This is input normalization only;
// Canonical37 matching and exact path witnesses are added by the join step.

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");

const ROOT = process.cwd();
const SOURCES = {
  reps: "resources/11-29-2026-BB6_holdouts_515.txt",
  literals: "resources/11-29-2026-BB6_holdouts_1094_eqv_515.txt",
  overlay: "resources/11-29-26-new-holdout-reductions.txt"
};
const PINNED_BLOBS = {
  [SOURCES.reps]: "bbfe3da3399afdba0256513554fa5734d6e99b24",
  [SOURCES.literals]: "d795200a073b49e3c649f0fc005f323d1a6f9bf7",
  [SOURCES.overlay]: "aa99eaf6894cbf7bdcca181ccb6324c9e2865084"
};

function readPinned(rel) {
  const content = fs.readFileSync(path.join(ROOT, rel), "utf8");
  const bytes = Buffer.from(content, "utf8");
  const header = Buffer.from(`blob ${bytes.length}\0`, "utf8");
  const blob = crypto.createHash("sha1").update(Buffer.concat([header, bytes])).digest("hex");
  if (blob !== PINNED_BLOBS[rel]) throw new Error(`Pinned Git blob mismatch for ${rel}: ${blob}`);
  return { content, blob, bytes: bytes.length };
}

const repsFile = readPinned(SOURCES.reps);
const literalsFile = readPinned(SOURCES.literals);
const overlayFile = readPinned(SOURCES.overlay);
const reps = repsFile.content.trim().split(/\r?\n/).map(x => x.trim()).filter(Boolean);
const groups = literalsFile.content.trim().split(/\r?\n[ \t]*\r?\n/)
  .map(g => g.split(/\r?\n/).map(x => x.trim()).filter(Boolean));
const literals = groups.flat();
if (reps.length !== 515 || groups.length !== 515 || literals.length !== 1094)
  throw new Error(`Unexpected counts: reps=${reps.length}, groups=${groups.length}, literals=${literals.length}`);
if (groups.some((g, i) => g[0] !== reps[i]))
  throw new Error("1094 group order does not match the 515 representative order");
if (new Set(literals).size !== 1094) throw new Error("Duplicate literal view");

const overlay = overlayFile.content.split(/\r?\n/).map(line => {
  const m = line.match(/^\s*(\S+)\s+#(\d+)(?:\s+\(([^)]+)\))?\s+(halt|nonhalt)\s*$/);
  return m ? { table: m[1], community_id: Number(m[2]), note: m[3] || null, verdict: m[4] } : null;
}).filter(Boolean);
const groupOf = new Map();
groups.forEach((g, i) => g.forEach((table, j) => groupOf.set(table, { i, j })));
const pending = overlay.map(o => {
  const loc = groupOf.get(o.table);
  if (!loc) throw new Error(`Pending overlay table missing from 1094 view: ${o.table}`);
  return { ...o, group_index: loc.i + 1, group_id: `H${String(loc.i + 1).padStart(3, "0")}`,
    literal_index: loc.j + 1, group_size: groups[loc.i].length };
});
if (pending.length !== 9 || new Set(pending.map(x => x.group_index)).size !== 9)
  throw new Error("Expected nine pending entries in nine distinct equivalence groups");
const pendingLiteralViews = pending.reduce((n, x) => n + x.group_size, 0);
if (pendingLiteralViews !== 21) throw new Error(`Expected 21 pending literal views, got ${pendingLiteralViews}`);

const groupSizeDistribution = {};
groups.forEach(g => groupSizeDistribution[g.length] = (groupSizeDistribution[g.length] || 0) + 1);
const output = {
  schema: "bb6-community-holdout-canonical37-input-index/v1",
  group_id_scheme: "H001-H515 assigned by ordered 515-representative file; the 1094 blank-line groups are positionally aligned and their first literals were checked against the representatives.",
  summary: {
    representative_groups: 515, literal_views: 1094, unique_literal_views: 1094,
    group_size_distribution: Object.fromEntries(Object.entries(groupSizeDistribution).sort((a,b) => Number(a[0])-Number(b[0]))),
    pending_overlay_groups: 9, pending_overlay_literal_views: 21,
    projected_groups_if_all_pending_proofs_accepted: 506,
    projected_literal_views_if_all_pending_proofs_accepted: 1073
  },
  sources: [
    { path: SOURCES.reps, role: "one representative per equivalence group, in stable group order", git_blob_sha: repsFile.blob, lines: reps.length },
    { path: SOURCES.literals, role: "all literal views grouped by blank lines; first literal equals corresponding representative", git_blob_sha: literalsFile.blob, groups: groups.length, literal_views: literals.length },
    { path: SOURCES.overlay, role: "pending community proof overlay; routing only, not locally verified certificates", git_blob_sha: overlayFile.blob, entries: pending.length }
  ],
  pending_overlay: pending,
  groups: groups.map((g, i) => ({
    group_id: `H${String(i + 1).padStart(3, "0")}`,
    representative_index: i + 1,
    representative: g[0],
    literal_count: g.length,
    literals: g.map((table, j) => ({ literal_index: j + 1, table })),
    pending_overlay: pending.find(p => p.group_index === i + 1) || null
  }))
};
const out = path.join(ROOT, "im-results/agent19-hard-root-crosswalk/community-input-index.json");
fs.writeFileSync(out, JSON.stringify(output, null, 2) + "\n");
console.log(JSON.stringify({ output: path.relative(ROOT, out), summary: output.summary, source_blobs: output.sources.map(x => x.git_blob_sha) }, null, 2));
