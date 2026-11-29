/** Deterministic residual refinement: exact translation cycles, first holes, local-window certificates. */
function generateResidual(manifest,registry){
const known=new Map(registry.map(x=>[x.key,x]));const roots=manifest.flatMap(x=>x.open).filter(t=>!known.has(t));const moves=Array.from({length:24},(_,i)=>`${+(i>=12)}${i%12>=6?"R":"L"}${"ABCDEF"[i%6]}`);
const slot=s=>`(${s>>1},${!!(s&1)})`,lm=t=>`⟨${t[0]==="1"},${t[1]==="R"},${t.charCodeAt(2)-65}⟩`;
function pexpr(t){let s=`fChild (5 : Fin 9) ${lm(t[11])}`;for(const j of [1,3,9,10])if(t[j]!=="---")s=`refine (${s}) ${slot(j)} (some ${lm(t[j])})`;return s;}
function search(t,max=400){let h=0,q=0,o=new Set(),hist=[],byQ=Array.from({length:6},()=>[]);for(let n=0;n<=max;n++){let s=q*2+Number(o.has(h)),m=t[s];if(m==="---")return {kind:"hole",n,s};let old=byQ[q];for(let j=old.length-1;j>=Math.max(0,old.length-30);j--){const en=old[j],c=hist[en],delta=h-c.h;let lo=h,hi=h;for(let k=en;k<n;k++){lo=Math.min(lo,hist[k].h);hi=Math.max(hi,hist[k].h)}for(const right of (delta===0?[true,false]:[delta>0])){const boundary=right?lo:hi,side=x=>right?x>=boundary:x<=boundary;if([...c.o].every(x=>!side(x)||o.has(x+delta))&&[...o].every(x=>!side(x-delta)||c.o.has(x-delta)))return {kind:"cycle",entry:en,period:n-en,right,boundary};}}if(n===max)break;hist.push({h,o:new Set(o)});old.push(n);if(m[0]==="1")o.add(h);else o.delete(h);h+=m[1]==="R"?1:-1;q=m.charCodeAt(2)-65;}return null;}
function ngram(t,k,cap=12000){const M=1<<k,mask=M-1,MM=M*M,tr=t.map(m=>m==="---"?-1:12*Number(m[0])+6*(m[1]==="R")+m.charCodeAt(2)-65),edges=[new Uint8Array(M),new Uint8Array(M)],waits=[[],[]],seen=new Set(),todo=[];edges[0][0]=edges[1][0]=1;let fail=false;const add=(s,l,r)=>{let id=s*MM+l*M+r;if(seen.has(id))return;seen.add(id);todo.push(id);if(tr[s]<0||todo.length>cap)fail=true;};const pop=(id,e)=>{let r=id&mask,l=(id>>k)&mask,s=Math.floor(id/MM),m=tr[s],q=m%6,w=Math.floor(m/12),R=m%12>=6;if(R)add(2*q+(r&1),((l<<1)|w)&mask,(r>>1)|(e<<(k-1)));else add(2*q+(l&1),(l>>1)|(e<<(k-1)),((r<<1)|w)&mask);};function edge(d,x,e){if(edges[d][x]&(1<<e))return;edges[d][x]|=1<<e;for(const id of waits[d][x]||[]){pop(id,e);if(fail)return;}}add(0,0,0);for(let i=0;i<todo.length&&!fail;i++){let id=todo[i],r=id&mask,l=(id>>k)&mask,s=Math.floor(id/MM),m=tr[s],R=m%12>=6,w=Math.floor(m/12),d=R?0:1,push=R?l:r,popx=R?r:l;edge(d,((push<<1)|w)&mask,push>>(k-1));if(fail)break;d=1-d;(waits[d][popx]??=[]).push(id);let v=edges[d][popx];for(let e=0;e<2;e++)if(v&(1<<e)){pop(id,e);if(fail)break;}}if(fail)return null;const rows=Array.from({length:12},()=>[]);for(const id of todo)rows[Math.floor(id/MM)].push(id%MM);function trie(xs){if(xs.length===0)return ".empty";if(xs.length===1&&xs[0]===0)return ".leaf";const ev=[],od=[];for(const x of xs)(x&1?od:ev).push(x>>1);return `(.branch ${trie(ev)} ${trie(od)})`;}const bitset=es=>"0x"+es.reduce((v,x,j)=>v|(BigInt(x)<<BigInt(2*j)),0n).toString(16);return {data:`⟨${k-1},${bitset(edges[0])},${bitset(edges[1])},#[${rows.map(trie).join(",")}]⟩`,states:todo.length,k};}
const volume=t=>25**(t.match(/---/g)||[]).length;
const outputs=[];
for(const label of ["1RA","1RE"]){const rr=roots.filter(x=>x.endsWith(label)),stats={cycle:0,last:0,split:0,known:0,window:0,open:0,states:0},openKeys=[],knownKeys=[],allExt=[];let src=`import F412ResidualTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412Residual${label}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft
open BB6.Agent26F412ResidualTree

structure RootCert where
  parent : PartialMachine
  external : List PartialMachine
  tree : ResidualTree
  checked : verify external parent tree 5 = true

`;
for(let i=0;i<rr.length;i++){const root=rr[i],ext=[];function retain(t,isKnown){const key=t.join("");const j=ext.length;ext.push(key);allExt.push(key);if(isKnown){stats.known++;knownKeys.push(key);}else{stats.open++;openKeys.push(key);}return `.external ${j}`;}
function visit(t){const key=t.join("");if(known.has(key))return retain(t,true);const v=search(t);if(v?.kind==="cycle"){stats.cycle++;return `.cycle ${v.entry} ${v.period} ${v.right} (${v.boundary})`;}if(v?.kind==="hole"){if(t.filter(x=>x==="---").length===1){stats.last++;return `.last ${v.n} ${slot(v.s)}`;}stats.split++;return `.split ${v.n} ${slot(v.s)} [${moves.map(m=>{const u=t.slice();u[v.s]=m;return visit(u);}).join(",\n")}]`;}
for(let k=1;k<=8;k++){const c=ngram(t,k);if(c){stats.window++;stats.states+=c.states;return `.localWindow ${c.data}`;}}
return retain(t,false);}
const t=visit(root.match(/.{3}/g));src+=`-- ${root}\ndef p${i} : PartialMachine := ${pexpr(root.match(/.{3}/g))}\ndef ext${i} : List PartialMachine := [${ext.map(x=>pexpr(x.match(/.{3}/g))).join(",\n")}]\ndef t${i} : ResidualTree := ${t}\ndef c${i} : RootCert := ⟨p${i}, ext${i}, t${i}, by decide⟩\n\n`;}
src+=`def certs : List RootCert := [${rr.map((_,i)=>`c${i}`).join(",")}]
def rootTables : List PartialMachine := certs.map RootCert.parent
def openTables : List PartialMachine := certs.flatMap RootCert.external

theorem all_disposition (B : Nat) (hB : 10008 ≤ B)
    (p : PartialMachine) (hp : p ∈ rootTables)
    (m : Machine) (hm : compatible p m) :
    WeightedBound B m ∨ ∃ q ∈ openTables, compatible q m := by
  rcases List.mem_map.mp hp with ⟨c,hc,rfl⟩
  rcases disposition B hB c.external m c.parent c.tree 5 c.checked hm with hb | ⟨q,hq,hcompat⟩
  · exact Or.inl hb
  · exact Or.inr ⟨q,List.mem_flatMap.mpr ⟨c,hc,hq⟩,hcompat⟩

#print axioms all_disposition
end BB6.Agent26F412Residual${label}
`;
outputs.push({src,meta:{label,rootCount:rr.length,rootVolume:rr.reduce((n,x)=>n+volume(x),0),externalVolume:allExt.reduce((n,x)=>n+volume(x),0),openVolume:openKeys.reduce((n,x)=>n+volume(x),0),stats,openKeys,knownKeys,roots:rr,sourceBytes:src.length}});
}
return outputs;
}
module.exports = generateResidual;
if (require.main === module) {
  const fs=require('node:fs');
  const path=require('node:path');
  const base=__dirname;
  const registry=JSON.parse(fs.readFileSync(path.join(base,'generate-f412-tree-f1.cjs'),'utf8').match(/const known=(\\[.*?\\]);\\n/)[1]);
  const manifest=JSON.parse(fs.readFileSync(path.join(base,'F412F1OpenManifest.json'),'utf8'));
  for(const {src,meta} of generateResidual(manifest,registry)){
    fs.writeFileSync(path.join(base,'F412Residual'+meta.label+'.lean'),src);
    fs.writeFileSync(path.join(base,'F412Residual'+meta.label+'.json'),JSON.stringify(meta,null,2)+'\\n');
    console.log(meta.label,meta.stats,meta.openVolume);
  }
}
