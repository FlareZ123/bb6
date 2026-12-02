"use strict";
// Untrusted rank-one adjacent certificate generator; only the shorter rope is materialized.
function buildFinite(K,D,write,cap=300000){
 const CHUNK=64, fmt=xs=>"["+xs.join(",")+"]"; let wid=0,tid=0,eid=0;
 const empty={id:0,name:"w0",n:0n,sum:0n,head:null};
 const head=`import G16MassAdjacentSingle\nopen G16MassRope G16MassAdjacentSingle G16MassRoot G16MassLengthCert G16MassPeriodicCert\nnamespace G16RopeGen\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n`;
 function arena(){
  let nodes=[],defs=[],tc=new Map(),wc=new Map();
  function tail(key,expr){let t=tc.get(key);if(!t){t={name:"t"+(++tid),id:tid};tc.set(key,t);defs.push(`def ${t.name} : Tail := ${expr}`)}return t}
  function word(h,t,n,sum,us,a,b){let key=h+"|"+t.id,w=wc.get(key);if(!w){if(wc.size>=cap)throw Error("rope node cap");w={head:h,t,n,sum,us,a,b,name:"w"+(++wid),id:wid};wc.set(key,w);nodes.push(w);defs.push(`def ${w.name} : Word := some (${h}, ${t.name})`)}return w}
  function leaf(us){if(!us.length)return empty;let rs=us.slice(1);return word(us[0],tail("l"+rs.join(","),`.lit ${fmt(rs)}`),BigInt(us.length),us.reduce((a,b)=>a+b,0n),us)}
  function cat(a,b){if(!a.n)return b;if(!b.n)return a;if(a.us&&b.us&&a.us.length+b.us.length<=CHUNK)return leaf(a.us.concat(b.us));return word(a.head,tail("j"+a.t.id+","+b.head+","+b.t.id,`.join ${a.t.name} ${b.head} ${b.t.name}`),a.n+b.n,a.sum+b.sum,null,a,b)}
  function bump(w,d){if(!w.n||!d)return w;if(w.us)return leaf([w.head+d,...w.us.slice(1)]);return word(w.head+d,w.t,w.n,w.sum+d,null,bump(w.a,d),w.b)}
  return {nodes,defs,leaf,cat,bump}
 }
 let a=arena(), seed=a.leaf([25n,18n,75n]),base=a.leaf([64n]), proofs=["def w0 : Word := none","theorem rep0 : list w0 = repeatWord [64] 0 := rfl",`theorem rep1 : list ${base.name} = repeatWord [64] 1 := rfl`,`theorem seed_ok : list ${seed.name} = [25,18,75] := rfl`],repMemo=new Map([[0n,[empty,"rep0"]],[1n,[base,"rep1"]]]);
 function addRep(i,j){let n=i+j;if(repMemo.has(n))return repMemo.get(n);let [u,pu]=repMemo.get(i),[v,pv]=repMemo.get(j),w=a.cat(u,v),p="rep"+n;proofs.push(`theorem ${p} : list ${w.name} = repeatWord [64] ${n} := repeat_cat ${pu} ${pv} (by decide)`);repMemo.set(n,[w,p]);return [w,p]}
 let k=K, bit=1n, accum=0n;while(k){if(k&1n){addRep(accum,bit);accum+=bit}k>>=1n;if(k){addRep(bit,bit);bit*=2n}}
 let [rep,pr]=repMemo.get(K),rootA=a.cat(seed,rep);
 proofs.push(`theorem rootA : list ${rootA.name} = rootPrefix ${K} := root_cat seed_ok ${pr}`);
 write("G16RopeWord0.lean",head+proofs[0]+"\n"+a.defs.join("\n")+"\n"+proofs.slice(1).join("\n")+"\nend G16RopeGen\n");
 let A=rootA,extra=64n, rows=[], evmods=[];
 for(let d=0;d<D;d++){
  let out=arena(),memo=new Map(),ev=[],scalar=0;
  function get(w,x){
   if(!w.n)return {y:x,b:0n,o:empty,p:`(eval_nil ${x})`};
   let key=w.id+","+x,r=memo.get(key);if(r)return r;
   let y=x,b=0n,o,proof;
   if(w.us){let us=[];for(let u of w.us){let z=y+u,e=z%2n;y=(z-2n+5n*e)/2n;b+=z-y;scalar++;if(!e){us.push(b);b=0n}}o=out.leaf(us);proof="rfl"}
   else {let l=get(w.a,x),r=get(w.b,l.y);y=r.y;b=r.o.n?r.b:l.b+r.b;o=out.cat(l.o,out.bump(r.o,l.b));proof=`eval_cat ${l.p} ${r.p}`}
   if(x+w.sum!==y+b+o.sum)throw Error("flux");
   let p="ev"+(++eid);ev.push(`theorem ${p} : Eval ${w.name} ${x} ${y} ${b} ${o.name} := ${proof}`);r={y,b,o,p};memo.set(key,r);return r
  }
  if((A.head??extra)===6n)throw Error("gate at depth "+d);
  let aa=get(A,0n),z=aa.y+extra;
  if(z%2n)throw Error("adjacent pair coalesced at depth "+d);
  let y=(z-2n)/2n,m=z-y,next=aa.b+m;
  let name=`G16RopeWord${d+1}`,en=`G16RopeEval${d+1}`;
  write(name+".lean",`import G16RopeWord0\n`+head+out.defs.join("\n")+"\nend G16RopeGen\n");
  let hb=A.n?"(by intro h; cases h)":"(by intro _; decide)";
  ev.push(`theorem layer${d} {n : Nat} {w : Word} {v : Nat} (h : AdjacentChain n ${aa.o.name} ${next} w v) : AdjacentChain (n+1) ${A.name} ${extra} w v := AdjacentChain.cons (z := ${y}) (m := ${m}) (by decide) ${hb} ${aa.p} (by decide) h`);
  write(en+".lean",`import G16RopeWord${d}\nimport ${name}\n`+head+ev.join("\n")+"\nend G16RopeGen\n");evmods.push(en);
  rows.push({depth:d+1,a:aa.o.n.toString(),b:(aa.o.n+1n).toString(),headA:aa.o.head?.toString(),headB:(aa.o.head??next).toString(),extra:next.toString(),nodes:out.nodes.length,transfers:memo.size,scalar});
  A=aa.o;extra=next;a=out;
 }
 if(A.n)throw Error("shorter prefix not empty at selected depth");
 let chain=`theorem chain : AdjacentChain ${D} ${rootA.name} 64 w0 ${extra} := `+Array.from({length:D},(_,d)=>`layer${d} (`).join("")+`AdjacentChain.nil w0 ${extra}`+")".repeat(D);
 let last=[chain,`theorem source_safe : prefixSafe ${15n+8n*K} := source_safe_of_adjacent rootA chain`,`theorem root_safe_depth : ∀ j,sixAvoid ${D} (rootPrefix j) := universal_depth_of_adjacent rootA chain`,`theorem first_live : G16MassRankCert.FirstLive ${D} ${K+1n} := first_live_of_adjacent rootA chain`,"#print axioms source_safe","#print axioms root_safe_depth","#print axioms first_live"];
 write("G16RopeHorizon.lean",evmods.map(m=>`import ${m}`).join("\n")+"\n"+head+last.join("\n")+"\nend G16RopeGen\n");
 return {k:String(K),sourceRows:String(15n+8n*K),depth:D,rows,empty:!A.n,live:true,finalExtra:String(extra),transfers:eid,words:wid,tails:tid};
}
if(require.main===module){const fs=require("fs"),path=require("path");let [dir,d,k,cap]=process.argv.slice(2);if(!dir||!d||!k)throw Error("usage: node generate-finite-rope.cjs OUT DEPTH K [CAP]");fs.mkdirSync(dir,{recursive:true});let receipt=buildFinite(BigInt(k),Number(d),(n,s)=>fs.writeFileSync(path.join(dir,n),s),Number(cap||300000));fs.writeFileSync(path.join(dir,"rope-receipt.json"),JSON.stringify(receipt,null,2));console.log(JSON.stringify(receipt));}
module.exports={buildFinite};
