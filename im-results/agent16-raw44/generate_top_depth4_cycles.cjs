#!/usr/bin/env node
'use strict';
// Reproduce depth-four Raw44 translated-cycle leaves.
// Search is untrusted; every emitted witness is checked by zipCycle_sound in Lean.
const fs = require('fs');
const path = require('path');
const out = path.resolve(process.argv[2] || '/tmp/raw44-top-depth4');
fs.mkdirSync(out, {recursive:true});

const root = [7,-1,11,-1,14,-1,13,5,-1,-1,-1,-1];
const TOP_CYCLE_B1 = new Set([7,8,12,13,15]);
const ALREADY_COVERED_B1 = 10; // B1=0RC is handled by the separate six-hole programme.
const ALPHABET = 'ABCDEF';

function run(p, T=100, W=80) {
  let q=0, l=0n, r=0n, h=0, history=[];
  for (let t=0; t<=T; t++) {
    let lo=h, hi=h;
    for (let i=history.length-1; i>=Math.max(0,history.length-W); i--) {
      const s=history[i];
      lo=Math.min(lo,s.h); hi=Math.max(hi,s.h);
      if (s.q!==q) continue;
      const d=h-s.h;
      if (d>=0 && r===s.r &&
          ((l^s.l)&((1n<<BigInt(s.h-lo))-1n))===0n)
        return {kind:'cycle',entry:i,period:t-i,right:true,boundary:lo,time:t};
      if (d<=0 && l===s.l &&
          ((r^s.r)&((1n<<BigInt(hi-s.h+1))-1n))===0n)
        return {kind:'cycle',entry:i,period:t-i,right:false,boundary:hi,time:t};
    }
    const slot=q*2+Number(r&1n), m=p[slot];
    if (m<0) return {kind:'hole',n:t,j:slot};
    if (t===T) return {kind:'open',time:t};
    history.push({q,l,r,h});
    const w=BigInt(m&1);
    if (m&2) { l=(l<<1n)|w; r>>=1n; h++; }
    else { r=((r>>1n)<<2n)|(w<<1n)|(l&1n); l>>=1n; h--; }
    q=m>>2;
  }
  return {kind:'open',time:T};
}
function transition(m) {
  return '⟨'+Boolean(m&1)+', '+Boolean(m&2)+', '+(m>>2)+'⟩';
}
function label(m) {
  return String(m&1)+(m&2?'R':'L')+ALPHABET[m>>2];
}
function slotExpr(j) {
  return '('+(j>>1)+', '+Boolean(j&1)+')';
}
function pad(n) { return String(n).padStart(2,'0'); }

const byB1 = {};
const manifest = [];
let total=0;
for (let b1=0; b1<24; b1++) {
  if (TOP_CYCLE_B1.has(b1) || b1===ALREADY_COVERED_B1) continue;
  const p=root.slice();
  p[3]=b1;
  const first=run(p);
  if (first.kind!=='hole') continue;
  const shardName='Raw44TopDepth4B1'+pad(b1);
  const ns='BB6.Agent16Raw44Depth4.B1_'+pad(b1);
  const lines=[
    'import Raw44Top',
    '',
    'set_option maxRecDepth 100000',
    'set_option maxHeartbeats 0',
    '',
    'namespace '+ns,
    'open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6Coverage.Agent10ZipAudit',
    '',
    'def branch4 (first : Transition) (secondSlot : Slot) (second : Transition)',
    '    (thirdSlot : Slot) (third : Transition) (fourthSlot : Slot) (fourth : Transition) : PartialMachine :=',
    '  refine (refine (refine (BB6.Agent16Raw44Top.child first) secondSlot second) thirdSlot third) fourthSlot fourth',
    ''
  ];
  let branchCount=0, firstName=null, lastName=null;
  for (let m2=0; m2<24; m2++) {
    p[first.j]=m2;
    const second=run(p);
    if (second.kind!=='hole') continue;
    for (let m3=0; m3<24; m3++) {
      p[second.j]=m3;
      const third=run(p);
      if (third.kind!=='hole') continue;
      for (let m4=0; m4<24; m4++) {
        p[third.j]=m4;
        const z=run(p);
        if (z.kind!=='cycle') continue;
        const name='cycle_b1_'+pad(b1)+'_s'+pad(first.j)+'_m2_'+pad(m2)+
          '_s'+pad(second.j)+'_m3_'+pad(m3)+'_s'+pad(third.j)+'_m4_'+pad(m4);
        const table=name+'_table';
        const tableExpr='branch4 (some '+transition(b1)+') '+slotExpr(first.j)+
          ' (some '+transition(m2)+') '+slotExpr(second.j)+
          ' (some '+transition(m3)+') '+slotExpr(third.j)+' (some '+transition(m4)+')';
        lines.push('-- B1='+label(b1)+', second '+first.j+'='+label(m2)+
          ', third '+second.j+'='+label(m3)+', fourth '+third.j+'='+label(m4)+'.');
        lines.push('def '+table+' : PartialMachine := '+tableExpr);
        lines.push('theorem '+name+' (m : Machine) (hm : compatible '+table+' m) : NeverHalts m :=');
        lines.push('  zipCycle_sound '+table+' '+z.entry+' '+z.period+' '+z.right+' ('+z.boundary+') (by decide) (by decide +kernel) m hm');
        lines.push('');
        if (!firstName) firstName=name;
        lastName=name;
        manifest.push({
          b1,b1_transition:label(b1),
          second_slot:first.j,second_transition:m2,second_label:label(m2),
          third_slot:second.j,third_transition:m3,third_label:label(m3),
          fourth_slot:third.j,fourth_transition:m4,fourth_label:label(m4),
          entry:z.entry,period:z.period,right:z.right,boundary:z.boundary,
          table_name:table,theorem:name
        });
        branchCount++; total++;
      }
      p[third.j]=-1;
    }
    p[second.j]=-1;
  }
  p[first.j]=-1;
  if (branchCount) {
    lines.push('-- '+branchCount+' source-checkable three-hole cylinders for B1='+label(b1)+'.');
    lines.push('#print axioms '+firstName);
    lines.push('#print axioms '+lastName);
    lines.push('end '+ns);
    fs.writeFileSync(path.join(out,shardName+'.lean'),lines.join('\n')+'\n');
    byB1[label(b1)]=branchCount;
  }
}
const imports=Object.keys(byB1).map(k=>{
  const b1=ALPHABET.indexOf(k[2])*4+(k[1]==='R'?2:0)+Number(k[0]);
  return 'import Raw44TopDepth4B1'+pad(b1);
});
fs.writeFileSync(path.join(out,'Raw44TopDepth4Cycles.lean'),
  imports.join('\n')+'\n\n-- Aggregate import root for all generated depth-four Raw44 cycle certificates.\n');
fs.writeFileSync(path.join(out,'Raw44TopDepth4Cycles.json'),
  JSON.stringify({method:'bounded exact two-stack translation-cycle search',step_limit:100,history_window:80,
    excluded_top_level_cycle_B1:[...TOP_CYCLE_B1],excluded_existing_B1_0RC:true,
    total,byB1,cycles:manifest},null,2)+'\n');
process.stdout.write(JSON.stringify({out,total,byB1,shards:imports.length})+'\n');
