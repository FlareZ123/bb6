// Verify finite parameters of the pinned Group247 source certificate.
// Usage: node group247-check.cjs /path/to/M_1RB0RB_..._HHH0LA.lean
const fs = require("node:fs");
const crypto = require("node:crypto");
const assert = require("node:assert/strict");
const data = fs.readFileSync(process.argv[2]);
const blob = crypto.createHash("sha1").update("blob " + data.length + "\0").update(data).digest("hex");
assert.equal(blob, "dceccfcc00bf039d5c4f21750b71a0748e8de721");
const s = data.toString("utf8");
const expected = [4582,4990,5950,1722,6854,7486,2136,22,1150,9966,10166,2656,11574,22,410,14,13214,3514,13822,14302,3746,3888,16150,16262];
const weights = [];
for (const m of s.matchAll(/private def lev(\d+)J\s*:\s*List \(Nat × VarExpr\)\s*:=\s*\[([\s\S]*?)\]/g)) {
  const pattern = /\((\d+),\s*VarExpr\.(const|varPlus)\s+(\d+)(?:\s+(\d+))?\)/g;
  const terms = [...m[2].matchAll(pattern)];
  assert.equal(m[2].replace(pattern, "").replace(/[\s,]/g, ""), "");
  assert.equal(Number(m[1]), weights.length + 2);
  const weight = terms.reduce((n, t) => n + Number(t[1]) * (1 + Number(t[2] === "const" ? t[3] : t[4])), 0);
  weights.push(weight);
}
assert.deepEqual(weights, expected);
const shifts = [];
for (const m of s.matchAll(/private def shifts(\d+)\s*:\s*List \(Nat × Nat\)\s*:=\s*\[([\s\S]*?)\]/g)) {
  const pattern = /\((\d+),\s*(\d+)\)/g;
  const pairs = [...m[2].matchAll(pattern)];
  assert.equal(m[2].replace(pattern, "").replace(/[\s,]/g, ""), "");
  assert.equal(Number(m[1]), shifts.length + 2);
  shifts.push(Math.max(0, ...pairs.map(p => Number(p[1]))));
}
assert.equal(shifts.length, 23);
assert.equal(Math.max(...shifts), 3);
const K = (14n * 4n ** 43n - 2n) / 3n;
assert.equal(3n * K + 2n, 14n * 4n ** 43n);
assert(K + 556n < 2n ** 128n);
console.log({ blob, weights, maxWeight: Math.max(...weights), shifts, maxShift: Math.max(...shifts), firstK: K.toString(), firstQ: (K / 12n - 1n).toString(), firstSweeps: (K + 556n).toString() });
