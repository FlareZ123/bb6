"use strict";
// Untrusted adjacent charge-gap certificate generator, adapted from Agent8's generate-birth-rope.cjs.
function buildGap(K,exponents,write,cap=300000){
 const CHUNK=64, fmt=xs=>"["+xs.join(",")+"]"; let wid=0,tid=0,eid=0;
 const empty={id:0,name:"w0",n:0n,sum:0n,head:null};
 const head=`import ChargeRope\nopen Agent27.G16.ChargeRope Agent27.G16.ChargeGrowth G16MassWords G16MassRope G16RopeKernel G16MassRoot G16MassLengthCert G16MassPeriodicCert\nnamespace G16ChargeGapGen\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n`;
 function arena(){
  let nodes=[],defs=[],tc=new Map(),wc=new Map();
  function tail(key,expr){let t=tc.get(key);if(!t){t={name:"t"+(++tid),id:tid};tc.set(key,t);defs.push(`def ${t.name} : Tail := ${expr}`)}return t}
  function word(h,t,n,sum,us,a,b){let key=h+"|"+t.id,w=wc.get(key);if(!w){if(wc.size>=cap)throw Error("rope node cap");w={head:h,t,n,sum,us,a,b,name:"w"+(++wid),id:wid};wc.set(key,w);nodes.push(w);defs.push(`def ${w.name} : Word := some (${h}, ${t.name})`)}return w}
  function leaf(us){if(!us.length)return empty;let rs=us.slice(1);return word(us[0],tail("l"+rs.join(","),`.lit ${fmt(rs)}`),BigInt(us.length),us.reduce((a,b)=>a+b,0n),us)}
  function cat(a,b){if(!a.n)return b;if(!b.n)return a;if(a.us&&b.us&&a.us.length+b.us.length<=CHUNK)return leaf(a.us.concat(b.us));return word(a.head,tail("j"+a.t.id+","+b.head+","+b.t.id,`.join ${a.t.name} ${b.head} ${b.t.name}`),a.n+b.n,a.sum+b.sum,null,a,b)}
  function bump(w,d){if(!w.n||!d)return w;if(w.us)return leaf([w.head+d,...w.us.slice(1)]);return word(w.head+d,w.t,w.n,w.sum+d,null,bump(w.a,d),w.b)}
  return {nodes,defs,leaf,cat,bump}
 }
 let a=arena(), seed=a.leaf([25n,18n,75n]),base=a.leaf([64n]), proofs=["def w0 : Word := none","theorem rep0 : RepeatCert w0 0 := .zero",`theorem rep1 : RepeatCert ${base.name} 1 := .one`],repMemo=new Map([[0n,[empty,"rep0"]],[1n,[base,"rep1"]]]);
 function addRep(i,j){let n=i+j;if(repMemo.has(n))return repMemo.get(n);let [u,pu]=repMemo.get(i),[v,pv]=repMemo.get(j),w=a.cat(u,v),p="rep"+n;proofs.push(`theorem ${p} : RepeatCert ${w.name} ${n} := RepeatCert.join ${pu} ${pv} rfl (by decide)`);repMemo.set(n,[w,p]);return [w,p]}
 let k=K, bit=1n, accum=0n;while(k){if(k&1n){addRep(accum,bit);accum+=bit}k>>=1n;if(k){addRep(bit,bit);bit*=2n}}
 let [rep,pr]=repMemo.get(K),rootA=a.cat(seed,rep);
 proofs.push(`theorem rootA : RootCert ${rootA.name} ${K} := RootCert.intro ${pr} rfl`);
 write("G16ChargeGapWord0.lean",head+proofs[0]+"\n"+a.defs.join("\n")+"\n"+proofs.slice(1).join("\n")+"\nend G16ChargeGapGen\n");
 let A=rootA,extra=62n,rows=[],evmods=[];
 for(let d=0;A.n||extra!==null;d++){
  if(d>100000)throw Error("depth cap");
  let out=arena(),memo=new Map(),ev=[],scalar=0;
  function get(w,x){
   if(!w.n)return {y:x,b:0n,o:empty,p:`(checked_nil ${x})`};
   let key=w.id+","+x,r=memo.get(key);if(r)return r;
   let y=x,b=0n,o,proof;
   if(w.us){let us=[];for(let u of w.us){let z=y+u,e=z%2n;y=(z-2n+5n*e)/2n;b+=z-y;scalar++;if(!e){us.push(b);b=0n}}o=out.leaf(us);proof="Checked.intro rfl"}
   else {let l=get(w.a,x),r=get(w.b,l.y);y=r.y;b=r.o.n?r.b:l.b+r.b;o=out.cat(l.o,out.bump(r.o,l.b));proof=`checked_cat ${l.p} ${r.p} rfl rfl rfl`}
   if(x+w.sum!==y+b+o.sum)throw Error("flux");
   let p="ev"+(++eid);ev.push(`theorem ${p} : Checked ${w.name} ${x} ${y} ${b} ${o.name} := ${proof}`);r={y,b,o,p};memo.set(key,r);return r
  }

  let aa=get(A,0n),a0=extra,par=a0===null?null:(aa.y+a0+2n*aa.b)%2n;
  if(par===0n)extra=(aa.y+a0+2n*aa.b)/2n;else extra=null;
  let name=`G16ChargeGapWord${d+1}`,en=`G16ChargeGapEval${d+1}`;
  write(name+".lean",`import G16ChargeGapWord0\n`+head+out.defs.join("\n")+"\nend G16ChargeGapGen\n");
  write(en+".lean",`import G16ChargeGapWord${d}\nimport ${name}\n`+head+ev.join("\n")+"\nend G16ChargeGapGen\n");
  evmods.push(en);
  rows.push({depth:d+1,w:A.name,v:aa.o.name,x:aa.y,b:aa.b,p:aa.p,a:a0,par,next:extra,n:A.n,out:aa.o.n,nodes:out.nodes.length,transfers:memo.size,scalar});
  A=aa.o;
 }
 let short=0n,long=0n,last=["theorem tailDone : SingleCharge 0 w0 0 := .done"],p="tailDone",D=rows.length;
 for(let i=D-1;i>=0;i--){
  let r=rows[i],old=short,dep=D-i;
  short=r.x+2n*r.b+2n*short;
  if(r.par===null)long=short;
  else if(r.par===0n)long=(r.x+r.a)/2n+2n*long;
  else {let v=2n*(r.x+2n*r.b)+r.x+3n*r.a+3n+4n*old;if(v%2n)throw Error("odd charge parity");long=v/2n}
  r.short=short;r.long=long;
  let name="tail"+i;
  if(r.par===null)last.push(`theorem ${name} : SingleCharge ${dep} ${r.w} ${short} := SingleCharge.step ${r.p} ${p} rfl`);
  else if(r.par===0n)last.push(`theorem ${name} : PairCharge ${dep} ${r.w} ${r.a} ${short} ${long} := PairCharge.even ${r.p} (by decide) (by decide) ${p} rfl rfl`);
  else last.push(`theorem ${name} : PairCharge ${dep} ${r.w} ${r.a} ${short} ${long} := PairCharge.odd ${r.p} (by decide) (by decide) ${p} rfl rfl`);
  p=name;
 }
 let lo=short+62n,hi=long+62n;
 for(let m of exponents){let t=2n**BigInt(m);if(!(lo<t&&t<hi))throw Error("not a strict power bracket "+m);
 last.push(`theorem exclude${m} : ∀ j,62+rootCharge j≠2^${m} := all_k_power_gap_of_pair (m := ${m}) rootA ${p} (by decide) (by decide)`,`#print axioms exclude${m}`)}
 write("G16ChargeGap.lean",evmods.map(m=>`import ${m}`).join("\n")+"\n"+head+last.join("\n")+"\nend G16ChargeGapGen\n");
 return {k:String(K),exponents,depth:D,lo:String(lo),hi:String(hi),transfers:eid,words:wid,tails:tid,rows:rows.map(r=>Object.fromEntries(Object.entries(r).map(([k,v])=>[k,typeof v==="bigint"?String(v):v])))};
}
if(require.main===module){let [dir,k,...ms]=process.argv.slice(2);if(!dir||!k||!ms.length)throw Error("usage: node generate-charge-gap.cjs OUT K M [M...]");const fs=require("fs"),path=require("path");fs.mkdirSync(dir,{recursive:true});let receipt=buildGap(BigInt(k),ms.map(Number),(n,s)=>fs.writeFileSync(path.join(dir,n),s));fs.writeFileSync(path.join(dir,"gap-receipt.json"),JSON.stringify(receipt,null,2));console.log(JSON.stringify({...receipt,rows:undefined}))}
module.exports={buildGap};
