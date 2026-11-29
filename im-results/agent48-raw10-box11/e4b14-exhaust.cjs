'use strict';
const fs = require('fs');
const path = require('path');
const { trace } = require('./e4-replay.cjs');

const dir = __dirname;
const raw = fs.readFileSync(path.join(dir, 'e4b14-unresolved.json'), 'utf8')
  .replace(/\\n$/, '').replace(/\n$/, '');
const unresolved = JSON.parse(raw);
const results = [];
const counts = {};
let maxHalt = 0, openAt10k = 0, openAt100k = 0;

for (let i = 0; i < unresolved.length; i++) {
  const p = unresolved[i];
  const holes = p.map((v, j) => v === 25 ? j : -1).filter(j => j >= 0);
  if (holes.length !== 1) throw new Error(`expected one hole in residual ${i}, got ${holes.length}`);
  const slot = holes[0];
  for (let code = 0; code < 25; code++) {
    const q = p.slice();
    q[slot] = code;
    let r = trace(q, 10000);
    if (r[0] === 'open') {
      openAt10k++;
      r = trace(q, 100000);
      if (r[0] === 'open') openAt100k++;
    }
    counts[r[0]] = (counts[r[0]] || 0) + 1;
    if (r[0] === 'halt') maxHalt = Math.max(maxHalt, r[1]);
    results.push({ residual: i, slot, code, result: r });
  }
}
const stats = {
  residualCylinders: unresolved.length,
  completions: results.length,
  counts,
  maxHalt,
  weightedBoundIfAllHalting: maxHalt + 6,
  openAt10k,
  openAt100k
};
fs.writeFileSync(path.join(dir, 'e4b14-exhaust-stats.json'), JSON.stringify(stats, null, 2) + "\n");
fs.writeFileSync(path.join(dir, 'e4b14-exhaust-results.json'), JSON.stringify(results) + "\n");
console.log(JSON.stringify(stats, null, 2));
