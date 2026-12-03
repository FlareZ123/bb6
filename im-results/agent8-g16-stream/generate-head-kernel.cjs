"use strict";
// Untrusted generator; no native_decide, giant lists or expanded source times.
function generate(K,D,write,cap=300000){
 const CHUNK=64,fmt=xs=>"["+xs.join(",")+"]";let tid=0,eid=0,totalScalars=0,peakTails=0;
 const pre=`import G16HeadKernel
open G16MassWords G16MassRope G16RopeKernel G16HeadKernel G16MassRoot G16MassLengthCert G16MassPeriodicCert
namespace G16HeadGen
set_option maxHeartbeats 0
set_option maxRecDepth 100000
`;
 const wr=w=>w?`(some (${w.h}, ${w.t.name}))`:"none";
 const len=w=>w?w.t.n+1n:0n,sum=w=>w?w.h+w.t.sum:0n;
 function arena(){let cache=new Map(),defs=[];
  function intern(key,data,expr){let t=cache.get(key);if(!t){if(cache.size>=cap)throw Error("tail cap");t={...data,id:++tid,name:"t"+tid};cache.set(key,t);defs.push(`noncomputable def ${t.name} : Tail := ${expr}`)}return t}
  function leaf(us){return intern("l"+us.join(","),{us,n:BigInt(us.length),sum:us.reduce((a,b)=>a+b,0n)},`.lit ${fmt(us)}`)}
  function join(l,v,r){if(l.us&&r.us&&l.us.length+r.us.length+2<=CHUNK)return leaf([...l.us,v,...r.us]);return intern("j"+l.id+","+v+","+r.id,{l,v,r,n:l.n+1n+r.n,sum:l.sum+v+r.sum},`.join ${l.name} ${v} ${r.name}`)}
  function word(us){return us.length?{h:us[0],t:leaf(us.slice(1))}:null}
  function cat(a,b){return !a?b:!b?a:{h:a.h,t:join(a.t,b.h,b.t)}}
  function bump(w,d){return !w||!d?w:{h:w.h+d,t:w.t}}
  return {defs,word,cat,bump,size:()=>cache.size}
 }
 function emitShards(prefix,imports,decls,batch=1500){
  let last;
  for(let i=0;i<Math.max(1,Math.ceil(decls.length/batch));i++){
   const mod=prefix+"_"+i,dep=i?["import "+last]:imports.map(m=>"import "+m);
   write(mod+".lean",dep.join("\n")+"\n"+pre+decls.slice(i*batch,(i+1)*batch).join("\n")+"\nend G16HeadGen\n");last=mod;
  }return last
 }
 let a=arena(),seed=a.word([25n,18n,75n]),base=a.word([64n]),proofs=["theorem rep0 : RepeatCert none 0 := .zero",`theorem rep1 : RepeatCert ${wr(base)} 1 := .one`],rep=new Map([[0n,[null,"rep0"]],[1n,[base,"rep1"]]]);
 function addRep(i,j){let n=i+j;if(rep.has(n))return;let [u,pu]=rep.get(i),[v,pv]=rep.get(j),w=a.cat(u,v),p="rep"+n;proofs.push(`theorem ${p} : RepeatCert ${wr(w)} ${n} := RepeatCert.join ${pu} ${pv} rfl (by decide)`);rep.set(n,[w,p])}
 let k=K,bit=1n,acc=0n;while(k){if(k&1n){addRep(acc,bit);acc+=bit}k>>=1n;if(k)addRep(bit,bit);bit*=2n}
 let [re,rp]=rep.get(K),root=a.cat(seed,re);
 proofs.push(`theorem rootA : RootCert ${wr(root)} ${K} := RootCert.intro ${rp} rfl`);
 let words=emitShards("G16HeadWord0",[],a.defs.concat(proofs)),rootMod=words;
 let A=root,extra=64n,rows=[],evmods=[];
 for(let d=0;d<D;d++){
  let out=arena(),ev=[],count=0,scalars=0;
  function get(t,s){
   let memo=t.memo||(t.memo=new Map()),r=memo.get(s);if(r)return r;
   let y=0n,b=0n,o,proof;
   if(t.us){let us=[];for(let u of [s,...t.us]){let z=y+u,e=z&1n;y=(z-2n+5n*e)/2n;b+=z-y;scalars++;if(!e){us.push(b);b=0n}}o=out.word(us);proof="HeadChecked.intro rfl"}
   else {let l=get(t.l,s),r=get(t.r,l.y+t.v);y=r.y;b=r.o?r.b:l.b+r.b;o=out.cat(l.o,out.bump(r.o,l.b));proof=`head_checked_join (v := ${t.v}) ${l.p} ${r.p} rfl rfl rfl rfl`}
   if(s+t.sum!==y+b+sum(o))throw Error("flux");
   let p="ev"+(++eid);ev.push(`theorem ${p} : HeadChecked ${t.name} ${s} ${y} ${b} ${wr(o)} := ${proof}`);r={y,b,o,p};memo.set(s,r);count++;return r
  }
  let aa=A?get(A.t,A.h):{y:0n,b:0n,o:null,p:null},z=aa.y+extra;
  if((z&1n)||z<2n||(A?.h??extra)===6n)throw Error("adjacent gate at depth "+d);
  let x=(z-2n)/2n,m=z-x,next=aa.b+m;
  let newWords=emitShards("G16HeadWord"+(d+1),[],out.defs);
  let transfer=A?`(head_checked_root ${aa.p})`:"(checked_nil 0)";
  ev.push(`theorem layer${d} {n : Nat} {z : Word} {t : Nat} (h : BirthCert n ${wr(aa.o)} ${next} z t) : BirthCert (n+1) ${wr(A)} ${extra} z t := BirthCert.cons (x := ${x}) (m := ${m}) (by decide) ${transfer} rfl (by decide) h`);
  let em=emitShards("G16HeadEval"+(d+1),[words,newWords],ev);evmods.push(em);
  rows.push({depth:d+1,a:String(len(aa.o)),b:String(len(aa.o)+1n),extra:String(next),headA:aa.o?.h.toString(),tails:out.size(),transfers:count,scalars});
  totalScalars+=scalars;peakTails=Math.max(peakTails,out.size());A=aa.o;extra=next;a=out;words=newWords;
 }
 if(A)throw Error("not adjacent at target depth");
 const chain=`theorem chain : BirthCert ${D} ${wr(root)} 64 none ${extra} := `+Array.from({length:D},(_,d)=>`layer${d} (`).join("")+`BirthCert.nil none ${extra}`+")".repeat(D);
 let last=[chain,`theorem source_safe : prefixSafe ${15n+8n*K} := source_safe_of_birth rootA chain`,`theorem root_safe_depth : ∀ j,sixAvoid ${D} (rootPrefix j) := universal_depth_of_birth rootA chain`,`theorem first_live : G16MassRankCert.FirstLive ${D} ${K+1n} := first_live_of_birth rootA chain`,"#print axioms source_safe","#print axioms root_safe_depth","#print axioms first_live"];
 write("G16HeadHorizon.lean",[rootMod,...evmods].map(m=>"import "+m).join("\n")+"\n"+pre+last.join("\n")+"\nend G16HeadGen\n");
 return {k:String(K),sourceRows:String(15n+8n*K),depth:D,finalHead:String(extra),transfers:eid,tails:tid,peakTails,totalScalars,rows};
}
if(require.main===module){const fs=require("fs"),path=require("path");let [dir,d,k,cap]=process.argv.slice(2);if(!dir||!d||!k)throw Error("usage: node generate-head-kernel.cjs OUT DEPTH K [CAP]");fs.mkdirSync(dir,{recursive:true});let r=generate(BigInt(k),Number(d),(n,s)=>fs.writeFileSync(path.join(dir,n),s),Number(cap||300000));fs.writeFileSync(path.join(dir,"head-receipt.json"),JSON.stringify(r,null,2));console.log(JSON.stringify(r));}
module.exports={generate};
