'use strict';
const fs=require('node:fs');
const assert=require('node:assert/strict');
const pending=new Set([24,104,170,208,247,272,336,378,485]);
/** @param {string} s */
function parse(s) {
  assert.match(s,/^(?:[01][LR][A-F]|---){2}(?:_(?:[01][LR][A-F]|---){2}){5}$/);
  return s.replace(/_/g,'').match(/.{3}/g).map(x=>x==='---'?-1:(+x[0])*12+(x[1]==='R'?6:0)+x.charCodeAt(2)-65);
}
/** @param {number[]} t */
function canonical(t) {
  let best=null;
  for(let start=0;start<6;start++) for(let mirror=0;mirror<2;mirror++) {
    const map=Array(6).fill(-1),rev=[start]; map[start]=0;
    for(let i=0;i<rev.length;i++) for(let b=0;b<2;b++) {
      const e=t[2*rev[i]+b]; if(e<0) continue;
      const q=e%6; if(map[q]<0){map[q]=rev.length;rev.push(q);}
    }
    if(rev.length!==6) continue;
    const table=rev.flatMap(q=>[0,1].map(b=>{
      const e=t[2*q+b];
      return e<0?24:Math.floor(e/12)*12+((Number(e%12>=6)^mirror)*6)+map[e%6];
    }));
    const key=String.fromCharCode(...table);
    if(!best||key<best.key) best={key,table:table.map(e=>e===24?-1:e),map,mirror,start:map[0]};
  }
  return best;
}
/** @param {number[]} t @param {number} q @param {bigint} l @param {bigint} r */
function step(t,q,l,r) {
  const e=t[2*q+Number(r&1n)]; if(e<0)return null;
  const w=BigInt(Math.floor(e/12));
  return e%12>=6?[e%6,(l<<1n)|w,r>>1n]:[e%6,l>>1n,((r>>1n)<<2n)|(w<<1n)|(l&1n)];
}
/** Independent absolute-tape verification of a normalized configuration.
 * @param {string} literal @param {number[]} map @param {number} mirror @param {number} n */
function check(literal,map,mirror,n) {
  const t=parse(literal),ones=new Set(); let q=0,h=0;
  for(let i=0;i<n;i++){
    const e=t[2*q+Number(ones.has(h))];assert(e>=0);
    if(e>=12)ones.add(h);else ones.delete(h);
    h+=e%12>=6?1:-1;q=e%6;
  }
  let l=0n,r=0n;
  for(const x of ones) {
    const d=(x-h)*(mirror?-1:1);
    if(d<0)l|=1n<<BigInt(-1-d);else r|=1n<<BigInt(d);
  }
  return [map[q],l.toString(16),r.toString(16)];
}
/** @param {string} input @param {number} horizon */
function generate(input,horizon=10000) {
  const groups=input.trim().split(/\r?\n\s*\r?\n/).map(g=>g.trim().split(/\r?\n/).map(x=>x.trim()));
  assert.equal(groups.length,515);assert.equal(groups.flat().length,1094);
  const classes=[];let multipleClasses=0,multipleLiterals=0,live=0;
  for(let gi=0;gi<groups.length;gi++) {
    if(pending.has(gi+1))continue;
    const by=new Map();
    for(let j=0;j<groups[gi].length;j++){
      live++;const literal=groups[gi][j],c=canonical(parse(literal));assert(c);
      if(!by.has(c.key))by.set(c.key,[]);
      by.get(c.key).push({...c,j,literal});
    }
    for(const cls of by.values()){
      if(cls.length<2)continue;
      multipleClasses++;multipleLiterals+=cls.length;
      const seen=new Map(),edges=[],root=Array(cls.length),offset=Array(cls.length);
      const t=cls[0].table;
      for(let k=0;k<cls.length;k++){
        const c=cls[k];root[k]=k;offset[k]=0;
        // Check exact conjugacy on every instruction, independently of BFS.
        const orig=parse(c.literal);
        assert.equal(new Set(c.map).size,6);
        for(let q=0;q<6;q++)for(let b=0;b<2;b++){
          const e=orig[2*q+b];
          const v=e<0?-1:Math.floor(e/12)*12+(Number(e%12>=6)^c.mirror)*6+c.map[e%6];
          assert.equal(t[2*c.map[q]+b],v);
        }
        let q=c.start,l=0n,r=0n;
        for(let i=0;i<=horizon;i++){
          const config=[q,l.toString(16),r.toString(16)],key=config.join(',');
          const old=seen.get(key);
          if(old&&old.k!==k){
            const d=i-old.i;
            assert.deepEqual(check(c.literal,c.map,c.mirror,i),config);
            const p=cls[old.k];assert.deepEqual(check(p.literal,p.map,p.mirror,old.i),config);
            edges.push({from:k,to:old.k,fromSteps:i,toSteps:old.i,delta:d,config});
            root[k]=root[old.k];offset[k]=offset[old.k]+d;break;
          }
          if(!old)seen.set(key,{k,i});
          if(i===horizon)break;
          const nxt=step(t,q,l,r);if(!nxt)break;[q,l,r]=nxt;
        }
      }
      if(!edges.length)continue;
      const dominators=[];
      for(let k=0;k<cls.length;k++)if(root[k]===k){
        const members=cls.map((_,i)=>i).filter(i=>root[i]===k);
        const max=members.reduce((best,i)=>offset[i]>offset[best]?i:best,k);
        dominators.push({members,primitiveDominator:max,offsets:members.map(i=>offset[i]-offset[max])});
      }
      classes.push({group:gi+1,table:t,members:cls.map(({j,literal,map,mirror,start})=>({index:j,literal,map,mirror,start})),edges,dominators});
    }
  }
  const edges=classes.reduce((s,c)=>s+c.edges.length,0);
  return {horizon,pending:[...pending],live,multipleClasses,multipleLiterals,mergedClasses:classes.length,edges,remainingPrimitiveRepresentatives:live-edges,classes};
}
module.exports={parse,canonical,step,check,generate};
if(require.main===module){
  const data=generate(fs.readFileSync(process.argv[2]||'resources/11-29-2026-BB6_holdouts_1094_eqv_515.txt','utf8'));
  fs.writeFileSync(process.argv[3]||'merges.json',JSON.stringify(data,null,2)+'\n');
  const {classes,...summary}=data;console.log(summary);
}
