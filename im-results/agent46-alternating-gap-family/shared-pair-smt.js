"use strict";
// Exact inductive-language synthesis instance for 0RE / 1LB.
// Output is SMT-LIB2, runnable with z3. No solver model is a proof until
// the independent reachable-product verifier below accepts its DFA.
const S=require("./odd-rank.js");
const K=5,gs=[0,1,2,3,4],F="0RE";
function badTable(mode){
 return [[4,3,1,0,4],[2,1,0,4,4],[0,4,4,4,4],
  [mode==="equiv"?4:5,5,4,4,4],[4,4,4,4,4],[5,5,5,5,5]];
}
function verify(D,A,mode="safe"){
 const B=badTable(mode),N=D.length;
 if(!N||A.length!==N||D.some(row=>row.length!==K||row.some(q=>!Number.isInteger(q)||q<0||q>=N)))throw Error("bad DFA");
 function feed(q,w){for(let g of w)q=D[q][g];return q}
 if(!A[feed(0,[2,0,2])])return {ok:false,kind:"root"};
 let Q=[[0,0,[]]],seen=new Set(["0,0"]);
 for(let [t,q,w] of Q){
  if(t===5&&A[q])return {ok:false,kind:"gate",w};
  for(let g of gs){
   let a=B[t][g],b=D[q][g],k=[a,b].join();
   if(!seen.has(k)){seen.add(k);Q.push([a,b,w.concat(g)])}
  }
 }
 const gateStates=Q.length;
 Q=[[0,0,feed(0,[2,0]),[],[2,0]],[1,0,0,[],[]]];
 seen=new Set(Q.map(x=>x.slice(0,3).join()));
 for(let [t,a,b,w,v] of Q){
  let e=S.end(F,t);
  if(e!==null&&A[a]&&!A[feed(b,e)])return {ok:false,kind:"closure",w,v:v.concat(e)};
  for(let g of gs){
   let z=S.action(F,t,g);if(z===null)continue;
   let [u,o]=z,x=D[a][g],y=feed(b,o),k=[u,x,y].join();
   if(!seen.has(k)){seen.add(k);Q.push([u,x,y,w.concat(g),v.concat(o)])}
  }
 }
 return {ok:true,gateStates,closureStates:Q.length,mode};
}
function smt(n,mode="safe",timeout=60000){
 if(!Number.isInteger(n)||n<2)throw Error("DFA size >=2");
 const bits=Math.ceil(Math.log2(n)),q=i=>`(_ bv${i} ${bits})`,ty=`(_ BitVec ${bits})`,B=badTable(mode);
 let lines=[`(set-option :timeout ${timeout})`,"(set-option :produce-models true)","(set-logic QF_UFBV)"],add=s=>lines.push(s),ass=s=>add(`(assert ${s})`);
 const d=(i,g)=>`(d${g} ${i})`,feed=(i,w)=>w.reduce((a,g)=>d(a,g),i),a=i=>`(a ${i})`;
 for(let g of gs)add(`(declare-fun d${g} (${ty}) ${ty})`);add(`(declare-fun a (${ty}) Bool)`);
 for(let i=0;i<n;i++)for(let g of gs)ass(`(bvule ${d(q(i),g)} ${q(n-1)})`);
 // Deliberately do not force rejecting empty word or a numbered sink.
 ass(a(feed(q(0),[2,0,2])));
 for(let t=0;t<6;t++)add(`(declare-fun b${t} (${ty}) Bool)`);
 ass(`(b0 ${q(0)})`);
 for(let t=0;t<6;t++)for(let i=0;i<n;i++){
  const x=q(i),b=`(b${t} ${x})`;
  if(t===5)ass(`(=> ${b} (not ${a(x)}))`);
  for(let g of gs)ass(`(=> ${b} (b${B[t][g]} ${d(x,g)}))`);
 }
 for(let t=0;t<13;t++)add(`(declare-fun r${t} (${ty} ${ty}) Bool)`);
 ass(`(r0 ${q(0)} ${feed(q(0),[2,0])})`);ass(`(r1 ${q(0)} ${q(0)})`);
 for(let t=0;t<13;t++)for(let i=0;i<n;i++)for(let j=0;j<n;j++){
  const x=q(i),y=q(j),r=`(r${t} ${x} ${y})`,e=S.end(F,t);
  if(e!==null)ass(`(=> (and ${r} ${a(x)}) ${a(feed(y,e))})`);
  for(let g of gs){let z=S.action(F,t,g);if(z===null)continue;let [u,o]=z;ass(`(=> ${r} (r${u} ${d(x,g)} ${feed(y,o)}))`)}
 }
 add("(check-sat)");
 add("(get-value ("+Array.from({length:n},(_,i)=>gs.map(g=>d(q(i),g))).flat().concat(Array.from({length:n},(_,i)=>a(q(i)))).join(" ")+"))");
 return lines.join("\n")+"\n";
}
if(require.main===module){
 if(process.argv[2]==="check"){
  const {D,A}=JSON.parse(require("fs").readFileSync(process.argv[3],"utf8"));
  const z=verify(D,A,process.argv[4]||"safe");console.log(JSON.stringify(z,null,2));if(!z.ok)process.exitCode=1;
 }else process.stdout.write(smt(Number(process.argv[2]||8),process.argv[3]||"safe",Number(process.argv[4]||60000)));
}
module.exports={smt,verify};
