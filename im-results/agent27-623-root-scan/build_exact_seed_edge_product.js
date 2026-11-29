#!/usr/bin/env node
'use strict';

// Rebuild the correction-only exact-seed product for #623 S-windows.
// Run from the repository root:
//   node im-results/agent27-623-root-scan/build_exact_seed_edge_product.js

const fs = require('node:fs');
const path = require('node:path');
const root = process.cwd();
const read = p => JSON.parse(fs.readFileSync(path.join(root, p), 'utf8'));
const sourceFiles = [
  'im-results/agent48-623-tight-window/SWindowEdgeRecords.json',
  'im-results/agent48-623-tight-window/PostResetCarryPairTransducer.json',
  'im-results/agent49-parity623/ResetPostStateDFA.json',
  'im-results/agent49-parity623/PostResetCarryPairClosure.json'
];
const E = read(sourceFiles[0]);
const T = read(sourceFiles[1]);
const D = read(sourceFiles[2]).post_reset_pair_and_length;
const C = read(sourceFiles[3]);

const floorDiv = (a, b) => {
  let q = a / b;
  const r = a % b;
  if (r !== 0n && a < 0n) q -= 1n;
  return q;
};
const mod = (a, b) => {
  const r = a % b;
  return r < 0n ? r + b : r;
};
const pow3 = k => 3n ** BigInt(k);

function evalA(a, k, m) {
  for (;;) {
    const q = k / 3n;
    const r = k % 3n;
    if (r === 2n) return [a + 1n, q, m];
    if (a === 0n) return r === 0n ? null : [0n, q, m];
    if (r === 0n) return [a - 1n, q, m + 2n];
    a -= 1n;
    m += 2n * q + 3n;
    k = q;
  }
}
function drainB(a, b, d) {
  while (b !== 0n) {
    const next = evalA(a, b - 1n, d + 2n * b + 3n);
    if (next === null || next[1] >= b) return null;
    [a, b, d] = next;
  }
  return [a, d];
}
function highLevelNext(a, d) {
  if (a === 0n) return d % 2n === 1n ? drainB(d + 1n, 2n, 2n) : [d, 7n];
  if (d % 2n === 1n && a >= d + 5n) return drainB(a - d - 5n, d + 3n, 5n);
  if (d % 2n === 0n && a >= d + 3n) return drainB(a - d - 2n, d + 2n, 2n);
  if (a % 2n === 1n) return null;
  if (a === d + 2n) return drainB(0n, a, 2n);
  if (d % 2n === 1n) return drainB(d + 4n - a, a - 1n, 3n);
  const z = evalA(d + 1n - a, a, 2n * a + 5n);
  return z === null ? null : drainB(...z);
}
function sectorData(a, d) {
  let q, p, sector;
  if (a >= d) {
    q = d;
    p = a - d;
    sector = d % 2n === 1n ? 'LO' : 'LE';
  } else {
    q = a;
    p = d - a;
    sector = d % 2n === 1n ? 'RO' : 'RE';
  }
  const g = p - 3n * q;
  const S = a + d;
  const gamma = { LO: 18n, LE: 10n, RO: 2n, RE: 4n }[sector];
  return { q, g, S, x: 2n * g - gamma, y: 6n * q, sector };
}
function ellOf(v) {
  let ell = 0;
  let p = 1n;
  while ((p - 1n) / 2n < v + 3n) {
    ell += 1;
    p *= 3n;
  }
  return ell;
}
function windowIndices(B) {
  let k = 0;
  let p = 1;
  while (p <= B) {
    p *= 3;
    k += 1;
  }
  let j = 0;
  let p3 = 1n;
  const target = BigInt(B) ** 3n;
  while (p3 <= target) {
    p3 *= 3n;
    j += 1;
  }
  return { k, j };
}
function digitAt(x, i) {
  return Number(mod(floorDiv(x, pow3(i)), 3n));
}
function drainStats(b) {
  const value = 2n * b - 1n;
  let L = b % 2n === 1n ? 1 : 2;
  let p = pow3(L + 1);
  while (p <= value) {
    L += 2;
    p *= 9n;
  }
  let z = (value + pow3(L)) / 4n;
  let n1 = 0;
  let n2 = 0;
  while (z > 0n) {
    const digit = z % 3n;
    if (digit === 1n) n1 += 1;
    if (digit === 2n) n2 += 1;
    z /= 3n;
  }
  return { L, n1, n2, D: L - 2 * n2, R: n1 + n2 };
}
const correctionConstants = {
  'LO/L': [-122n, 84n], 'LE/L': [-68n, 48n],
  'RO/L': [0n, 0n], 'RE/L': [-36n, 18n],
  'LO/R': [-6n, 24n], 'LE/R': [-12n, 18n],
  'RO/R': [-44n, 30n], 'RE/R': [-20n, 18n]
};
function corrections(sector, branch, stats) {
  const [cC, cF] = correctionConstants[sector + '/' + branch];
  if (branch === 'L') {
    return {
      C: -18n * BigInt(stats.L) - 16n * BigInt(stats.n1) + 20n * BigInt(stats.n2) + cC,
      F: 12n * BigInt(stats.L) + 12n * BigInt(stats.n1) - 12n * BigInt(stats.n2) + cF
    };
  }
  return {
    C: 12n * BigInt(stats.L) + 4n * BigInt(stats.n1) - 20n * BigInt(stats.n2) + cC,
    F: -6n * BigInt(stats.L) + 12n * BigInt(stats.n2) + cF
  };
}
function sourceCarry(source, branch, C, F, k) {
  const K = pow3(k);
  const K1 = pow3(k + 1);
  const xK1 = mod(source.x, K1);
  const xK = mod(source.x, K);
  const yK = mod(source.y, K);
  if (branch === 'L') {
    return [floorDiv(xK1 - 3n * yK + C, K1), floorDiv(3n * yK + F, K1)];
  }
  return [floorDiv(-xK1 - 3n * xK - 3n * yK + C, K1), floorDiv(3n * xK + 3n * yK + F, K1)];
}
function emit(source, branch, carry, previous, i) {
  const xi = BigInt(digitAt(source.x, i));
  const yi = BigInt(digitAt(source.y, i));
  let tx, ty;
  if (branch === 'L') {
    tx = xi - BigInt(previous[1]) + carry[0];
    ty = BigInt(previous[1]) + carry[1];
  } else {
    tx = -xi - BigInt(previous[0]) - BigInt(previous[1]) + carry[0];
    ty = BigInt(previous[0]) + BigInt(previous[1]) + carry[1];
  }
  return {
    input: [Number(xi), Number(yi)],
    output: [Number(mod(tx, 3n)), Number(mod(ty, 3n))],
    carryIn: carry.map(Number),
    carryOut: [Number(floorDiv(tx, 3n)), Number(floorDiv(ty, 3n))],
    carryBig: [floorDiv(tx, 3n), floorDiv(ty, 3n)],
    previousIn: previous.slice(),
    previousOut: [Number(xi), Number(yi)]
  };
}

const roots = [[0n, 7n]];
for (let i = 0; i < 10001; i += 1) {
  const next = highLevelNext(...roots[i]);
  if (next === null) throw new Error('blank-root orbit halted at index ' + i);
  roots.push(next);
}
const phaseMap = new Map(E.phaseRecords.map(p => [p[0], p[2]]));
const seedMap = new Map(C.states.map(s => [
  [s.L_state, s.R_state, ...s.previous_pair, ...s.L_carry, ...s.R_carry].join(','),
  s.id
]));
const pairTransitions = new Map(T.transitions.map(t => [
  t.state_id * 9 + t.input_symbol,
  t.next_state_id
]));
function nextPairState(state, symbol) {
  const next = pairTransitions.get(state * 9 + symbol);
  if (next === undefined) throw new Error('missing paired-carry transition');
  return next;
}

const rows = [];
const exceptions = [];
const rankHistogram = {};
const activeProjectionHistogram = {};
const targetBranchHistogram = {};
let noReset = 0;
let missingSeed = 0;
let exactOutside = 0;
let edgeMismatch = 0;
let wordLengthMin = Infinity;
let wordLengthMax = 0;
let resetLengthMin = Infinity;
let resetLengthMax = 0;

for (const edge of E.edges) {
  const targetIndex = edge[0];
  const phaseId = edge[1];
  const phase = phaseMap.get(phaseId);
  const source = sectorData(...roots[targetIndex - 1]);
  const target = sectorData(...roots[targetIndex]);
  const sourceWindow = windowIndices(34 * ellOf(source.S) + 122);
  const targetWindow = windowIndices(34 * ellOf(target.S) + 122);
  const branch = source.g > 0n ? 'L' : 'R';
  const stats = drainStats(source.q + ({ LO: 3n, LE: 2n, RO: -1n, RE: 1n }[source.sector]));
  const { C, F } = corrections(source.sector, branch, stats);
  let carry = sourceCarry(source, branch, C, F, sourceWindow.k);
  let previous = [digitAt(source.x, sourceWindow.k), digitAt(source.y, sourceWindow.k)];
  const lowBoundary = [];
  for (let i = sourceWindow.k + 1; i <= targetWindow.k + 1; i += 1) {
    const step = emit(source, branch, carry, previous, i);
    lowBoundary.push(3 * step.output[0] + step.output[1]);
    carry = step.carryBig;
    previous = step.previousOut;
  }
  const word = [];
  let lowExtension = null;
  let highExtension = null;
  for (let i = targetWindow.k + 2; i < targetWindow.j - 2; i += 1) {
    const step = emit(source, branch, carry, previous, i);
    const code = 3 * step.output[0] + step.output[1];
    word.push(code);
    if (targetWindow.k === sourceWindow.k && i === targetWindow.k + 2) {
      lowExtension = [
        3 * step.input[0] + step.input[1], code,
        ...step.carryIn, ...step.carryOut, ...step.previousIn
      ];
    }
    if (targetWindow.j === sourceWindow.j + 1 && i === sourceWindow.j - 2) {
      highExtension = [
        3 * step.input[0] + step.input[1], code,
        ...step.carryIn, ...step.carryOut, ...step.previousIn
      ];
    }
    if (step.output[0] !== digitAt(target.x, i) || step.output[1] !== digitAt(target.y, i)) {
      edgeMismatch += 1;
    }
    carry = step.carryBig;
    previous = step.previousOut;
  }
  if (JSON.stringify(lowBoundary) !== JSON.stringify(edge[11]) ||
      JSON.stringify(lowExtension) !== JSON.stringify(edge[12]) ||
      JSON.stringify(highExtension) !== JSON.stringify(edge[13])) {
    edgeMismatch += 1;
  }

  wordLengthMin = Math.min(wordLengthMin, word.length);
  wordLengthMax = Math.max(wordLengthMax, word.length);
  let dfaState = D.initial_state;
  let labelId = null;
  let resetEnd = -1;
  for (let i = 0; i < word.length; i += 1) {
    dfaState = D.transitions[dfaState][word[i]];
    if (D.outputs[dfaState] !== null) {
      labelId = D.outputs[dfaState];
      resetEnd = i;
      break;
    }
  }
  if (labelId === null) {
    noReset += 1;
    continue;
  }
  resetLengthMin = Math.min(resetLengthMin, resetEnd + 1);
  resetLengthMax = Math.max(resetLengthMax, resetEnd + 1);
  const label = D.output_labels[labelId];
  const seedKey = [
    label.L_final_state, label.R_final_state,
    ...label.L_final.previous_pair, ...label.L_final.carry,
    ...label.R_final.carry
  ].join(',');
  const seedStateId = seedMap.get(seedKey);
  if (seedStateId === undefined) {
    missingSeed += 1;
    continue;
  }

  let exactFinalStateId = seedStateId;
  for (let i = resetEnd + 1; i < word.length; i += 1) {
    exactFinalStateId = nextPairState(exactFinalStateId, word[i]);
  }
  const universalFinalStates = new Set();
  for (let seed = 0; seed < T.states.length; seed += 1) {
    let state = seed;
    for (let i = resetEnd + 1; i < word.length; i += 1) {
      state = nextPairState(state, word[i]);
    }
    universalFinalStates.add(state);
  }
  if (!universalFinalStates.has(exactFinalStateId)) exactOutside += 1;
  const rank = universalFinalStates.size;
  const targetBranch = phase[3];
  const targetSector = phase[2];
  const activeProjection = new Set([...universalFinalStates].map(id =>
    targetBranch === 'L' ? T.states[id].L_state : T.states[id].R_state
  ));
  rankHistogram[rank] = (rankHistogram[rank] || 0) + 1;
  activeProjectionHistogram[activeProjection.size] = (activeProjectionHistogram[activeProjection.size] || 0) + 1;
  targetBranchHistogram[targetBranch] = (targetBranchHistogram[targetBranch] || 0) + 1;

  const row = {
    sourceIndex: targetIndex - 1,
    targetIndex,
    phaseId,
    labelId,
    seedStateId,
    exactFinalStateId,
    universalRank: rank,
    targetSector,
    targetBranch,
    activeProjectionSize: activeProjection.size,
    witnessLength: label.witness_length,
    wordLength: word.length,
    suffixLength: word.length - resetEnd - 1,
    lowBoundaryCodes: lowBoundary,
    lowExtension,
    highExtension,
    drain: [edge[6], edge[7], edge[8], edge[9], edge[10]]
  };
  rows.push(row);
  if (rank > 1) {
    exceptions.push({
      ...row,
      universalFinalStateIds: [...universalFinalStates].sort((a, b) => a - b),
      activeProjectionStateIds: [...activeProjection].sort((a, b) => a - b),
      exactActiveState: targetBranch === 'L'
        ? T.states[exactFinalStateId].L_state
        : T.states[exactFinalStateId].R_state
    });
  }
}

const expected84 = [
  33,34,35,36,37,38,40,41,42,43,44,45,48,50,51,55,57,62,64,66,69,72,76,77,
  79,80,82,83,84,88,90,92,93,94,95,96,109,110,113,117,119,120,124,133,144,
  149,151,161,163,177,181,191,208,228,233,235,236,241,282,297,310,324,335,
  344,352,367,368,385,425,442,444,456,563,570,652,705,761,763,1095,1347,
  2248,3873,5579,8539
];
const exceptionSetMatches = JSON.stringify(exceptions.map(x => x.sourceIndex)) === JSON.stringify(expected84);

function graphStats(keyFn) {
  const keys = rows.map(keyFn);
  const successors = new Map();
  for (let i = 0; i < keys.length - 1; i += 1) {
    if (!successors.has(keys[i])) successors.set(keys[i], new Set());
    successors.get(keys[i]).add(keys[i + 1]);
  }
  const degrees = [...successors.values()].map(s => s.size);
  return {
    uniqueNodes: new Set(keys).size,
    branchingNodes: degrees.filter(d => d > 1).length,
    maxOutdegree: Math.max(0, ...degrees),
    outdegreeHistogram: degrees.reduce((out, d) => {
      out[d] = (out[d] || 0) + 1;
      return out;
    }, {})
  };
}
const baseKey = r => r.phaseId + '|' + r.labelId + '|' + r.exactFinalStateId;
const productGraph = {
  phaseLabel: graphStats(r => r.phaseId + '|' + r.labelId),
  phaseLabelExactCarry: graphStats(baseKey),
  phaseLabelCarryPlusBoundaryAndExtensions: graphStats(r =>
    baseKey(r) + '|' + JSON.stringify([r.lowBoundaryCodes, r.lowExtension, r.highExtension])
  ),
  phaseLabelCarryPlusDrainMod9: graphStats(r =>
    baseKey(r) + '|' + r.drain.map(x => x % 9).join(',')
  )
};
const output = {
  title: 'Exact reset seed and paired-carry product on correction-only #623 S-window edges',
  evidenceType: 'finite exact BigInt recurrence diagnostic; not an all-time root-language invariant',
  sourceFiles,
  conventions: {
    buffer: 'B=34*ellS+122',
    sourceTransitions: 'D33->D34 through D10000->D10001',
    targetWindows: 'D34 through D10001',
    resetAutomaton: 'post_reset_pair_and_length (736 states, 186 output labels)',
    pairedCarry: '66-state post-reset L/R closure'
  },
  validation: {
    windows: rows.length,
    edgeRecordMismatches: edgeMismatch,
    noResetWindows: noReset,
    missingSeedMappings: missingSeed,
    exactCarryOutsideUniversalImage: exactOutside,
    firstResetLengthMin: resetLengthMin,
    firstResetLengthMax: resetLengthMax,
    windowLengthMin,
    windowLengthMax,
    universalRankHistogram: rankHistogram,
    activeProjectionSizeHistogram,
    targetBranchHistogram,
    rankGreaterThanOne: exceptions.length,
    rankGreaterThanOneSetMatchesKnown84: exceptionSetMatches,
    rankGreaterThanOneWithSingletonActiveProjection: exceptions.filter(x => x.activeProjectionSize === 1).length,
    rankGreaterThanOneWithAmbiguousActiveProjection: exceptions.filter(x => x.activeProjectionSize > 1).length
  },
  productGraph,
  rowEncoding: [
    'sourceIndex','targetIndex','phaseId','resetOutputLabelId','exactSeedStateId',
    'exactFinalPairedCarryStateId','universalImageRank','targetSector','targetBranch',
    'activeBranchProjectionSize','witnessLength','windowWordLength','suffixLength',
    'lowBoundaryOutputPairCodes','lowExtensionRecord','highExtensionRecord',
    '[drainLength,n1,n2,D,R]'
  ],
  rows: rows.map(r => [
    r.sourceIndex,r.targetIndex,r.phaseId,r.labelId,r.seedStateId,r.exactFinalStateId,
    r.universalRank,r.targetSector,r.targetBranch,r.activeProjectionSize,
    r.witnessLength,r.wordLength,r.suffixLength,r.lowBoundaryCodes,
    r.lowExtension,r.highExtension,r.drain
  ]),
  rankGreaterThanOneExceptions: exceptions
};

if (rows.length !== 9968 || noReset || missingSeed || exactOutside ||
    edgeMismatch || !exceptionSetMatches) {
  throw new Error('exact-seed edge-product validation failed');
}
const outputPath = path.join(root, 'im-results/agent27-623-root-scan/ExactSeedEdgeProduct.json');
fs.writeFileSync(outputPath, JSON.stringify(output, null, 2) + '\n');
console.log(JSON.stringify({
  outputPath,
  windows: rows.length,
  validation: output.validation,
  productGraph
}, null, 2));
