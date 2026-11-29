'use strict';
const fs=require('node:fs');
const f=require('./macro_merge.cjs');
function candidateSearch(roster,w,m,p,f,horizon=1500,minimum=8){
 const groups=roster.trim().split(/\r?\n\s*\r?\n/).map(x=>x.trim().split(/\r?\n/).map(y=>y.trim()));
 const pending=new Set([24,104,170,208,247,272,336,378,485]);const nodes=groups.flatMap((g,i)=>pending.has(i+1)?[]:g.map((s,j)=>({group:i+1,j,s,key:`${i+1}:${j}`})));
 const edges=[...w.components.flatMap(c=>c.indices.filter(i=>i!==c.dominator).map(i=>({group:c.group,from:i,to:c.dominator}))),...m.dom,...p.novel];const adj=new Map(nodes.map(n=>[n.key,[]]));for(const e of edges)adj.get(`${e.group}:${e.from}`).push(`${e.group}:${e.to}`);
 const reach=(s,t)=>{const q=[s],seen=new Set();while(q.length){const v=q.pop();if(v===t)return true;if(seen.has(v))continue;seen.add(v);q.push(...adj.get(v))}return false};
 const keep=nodes.filter(x=>!nodes.some(y=>x.group===y.group&&x.j!==y.j&&reach(x.key,y.key)&&(!reach(y.key,x.key)||y.j<x.j)));
 const index=new Map();
 for(let i=0;i<keep.length;i++)for(let flip=0;flip<2;flip++){let q=0,l=0n,r=0n;const t=f.parse(keep[i].s,flip);const seen=new Set();for(let z=0;z<horizon;z++){if((l|r)>=(1n<<15n)){const k=l.toString(16)+','+r.toString(16);if(!seen.has(k)){seen.add(k);let a=index.get(k);if(!a){a=[];index.set(k,a)}if(a.length<33)a.push(i*2+flip)}}const s=f.step(t,q,l,r);if(!s)break;[q,l,r]=s}}
 const pairs=new Map();
 for(const a of index.values())if(a.length>=2&&a.length<=32)for(let x=0;x<a.length;x++)for(let y=x+1;y<a.length;y++){const i=a[x]>>1,j=a[y]>>1;if(i===j||keep[i].group===keep[j].group)continue;const v=(a[x]^a[y])&1;const k=(Math.min(i,j)*keep.length+Math.max(i,j))*2+v;pairs.set(k,(pairs.get(k)??0)+1)}
 const candidates=[...pairs.entries()].filter(x=>x[1]>=minimum).sort((a,b)=>b[1]-a[1]||a[0]-b[0]).map(([k,n])=>{const i=Math.floor((k>>1)/keep.length),j=(k>>1)%keep.length;return {a:keep[i],b:keep[j],flip:k&1,matches:n}});
 return {horizon,minimum,keep:keep.length,candidates};
}
const b='im-results/agent20-roster-merge/';
const z=candidateSearch(fs.readFileSync('resources/11-29-2026-BB6_holdouts_1094_eqv_515.txt','utf8'),JSON.parse(fs.readFileSync(b+'weighted.json','utf8')),JSON.parse(fs.readFileSync(b+'macro-merges.json','utf8')),JSON.parse(fs.readFileSync(b+'macro-potential.json','utf8')),f);fs.writeFileSync(b+'cross-candidates.json',JSON.stringify({...z,candidates:z.candidates.map(x=>[x.a.group,x.a.j,x.b.group,x.b.j,x.flip,x.matches])})+'\n');
