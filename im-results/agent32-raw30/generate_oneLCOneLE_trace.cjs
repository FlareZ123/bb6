// Generate a small-checkpoint kernel trace for the compressed interpreter.
// The generated equality proofs are checked by Lean; this emitter is not trusted.
"use strict";
const PAD=1000000,CHUNK=128;
function push(b,n,s){
  if(n===0)return s;
  if(s.length&&s[0][0]===b)return [[b,n+s[0][1]],...s.slice(1)];
  return [[b,n],...s];
}
function pop(b,n,s){
  if(!n)return s;
  if(!s.length||s[0][0]!==b||s[0][1]<n)throw Error("prefix mismatch "+JSON.stringify([b,n,s]));
  if(s[0][1]===n)return s.slice(1);
  return [[b,s[0][1]-n],...s.slice(1)];
}
function consume(p,s){for(const [b,n] of p)s=pop(b,n,s);return s}
function prepend(p,s){for(let i=p.length-1;i>=0;i--)s=push(...p[i],s);return s}
function step(z){
  const [q,l,r]=z,[b,n]=l[0];
  let rule;
  if(q===0&&b===1)rule=[2,[[1,1]],[],[],[[0,1]],1n];
  else if(q===0&&b===0){
    const [br,nr]=r[0];
    if(br!==1)throw Error("A0 right must be ones");
    if(nr===1)rule=[5,[[0,1]],[[1,1],[0,1]],[[0,2],[1,1]],[],2n];
    else if(nr===2)rule=[0,[[0,1]],[[1,2],[0,1]],[[0,2],[1,1]],[[1,1]],4n];
    else if(nr===3)rule=[2,[[0,1]],[[1,3],[0,1]],[],[[0,1],[1,4]],15n];
    else {
      const t=Math.floor((nr-2)/2),k=(nr-2)%2;
      rule=[0,[[0,1]],[[1,2*t+k+2],[0,1]],[[0,1],[1,t]],
        [[1,k+2],[0,1],[1,t]],BigInt(t)*BigInt(2*k+2*t+9)];
    }
  }else if(q===2&&b===1){
    rule=[0,[[1,n],[0,1]],[],[],[[1,n+1]],BigInt(n+3)];
  }else if(q===2&&b===0){
    const m=n>=2?0:l[1][1];
    rule=[0,[[0,1],[1,m],[0,1]],[[0,1]],[],[[1,m+3]],BigInt(m+8)];
  }else throw Error("unexpected state "+JSON.stringify(z));
  const [q2,li,ri,lo,ro,cost]=rule;
  return [cost,[q2,prepend(lo,consume(li,l)),prepend(ro,consume(ri,r))]];
}
function trace(){
  let z=[0,[[0,PAD-2]],[[1,5],[0,PAD-3]]],count=12n,steps=0,chunkCost=0n,k=0;
  let records=[{z}];
  while(z[0]!==5){
    const [d,u]=step(z);
    count+=d;chunkCost+=d;steps++;k++;z=u;
    if(k===CHUNK||z[0]===5){records.push({z,k,cost:chunkCost});chunkCost=0n;k=0;}
    if(steps>1000000)throw Error("macro fuel exhausted");
  }
  if(count!==148060109899n||z[1][0][0]!==0)throw Error("unexpected final result");
  return {count,steps,records};
}
function word(xs){return "["+xs.map(([b,n])=>"("+(b?"true":"false")+","+n+")").join(",")+"]"}
function state(z){return "⟨"+z[0]+","+word(z[1])+","+word(z[2])+"⟩"}
function join(names){
  if(names.length===1)return names[0];
  const k=Math.floor(names.length/2);
  return "(join0 "+join(names.slice(0,k))+" "+join(names.slice(k))+")";
}
function generate(){
  const {count,steps,records}=trace(),N=records.length-1;
  let lines=["import OneLCOneLEHalterChecker","set_option maxRecDepth 100000",
    "set_option maxHeartbeats 0","namespace BB6.Agent50Raw30Halter",
    "open BB6Coverage BB6Coverage.Agent31Pump",
    "def initial : RZ := "+state([0,[[0,PAD]],[[0,PAD]]])];
  for(let i=0;i<records.length;i++)lines.push("def c"+i+" : RZ := "+state(records[i].z));
  lines.push("theorem entry_checked : run0 table 12 (expand initial) = some (expand c0) := by",
    "  simpa only [expand,initial,c0,decode,List.append_nil] using entry "+(PAD-2)+" "+(PAD-3));
  let names=["entry_checked"];
  for(let i=1;i<records.length;i++){
    const {k,cost}=records[i];
    lines.push("theorem h"+i+" : run0 table "+cost+" (expand c"+(i-1)+") = some (expand c"+i+") :=",
      "  runR_sound "+k+" c"+(i-1)+" c"+i+" "+cost+" (by decide +kernel)");
    names.push("h"+i);
  }
  lines.push("def final : RZ := c"+N,
    "theorem compressed : run0 table "+count+" (expand initial) = some (expand final) := ",
    "  "+join(names),
    "theorem final_slot : ((expand final).q,(expand final).l.headD false) = ((5 : Fin 6),false) := by rfl",
    "#print axioms compressed",
    "#print axioms final_slot",
    "end BB6.Agent50Raw30Halter","");
  return {text:lines.join("\n"),count:String(count),steps,chunks:N,final:records[N].z};
}
if(typeof require!=="undefined"&&require.main===module){
  const fs=require("fs"),r=generate();
  fs.writeFileSync(process.argv[2]||"OneLCOneLEHalterTrace.lean",r.text);
  console.log(JSON.stringify({count:r.count,steps:r.steps,chunks:r.chunks,final:r.final}));
}
