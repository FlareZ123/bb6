"use strict";
// This generator is untrusted: the emitted Lean verifies every checkpoint.
function push(ns,a,k=1){
  if(!k)return;
  let p=ns[0];if(p?.[0]===a)p[1]+=k;else ns.unshift([a,k]);
}
function inc(ns){
  let [a,k]=ns[0];if(k===1)ns.shift();else ns[0][1]--;push(ns,a+1);
}
function pop(s){
  let p=s[0];if(!p)return 0;
  let [w,n]=p,b=+w[0];if(n===1)s.shift();else p[1]--;
  if(w.length>1)s.unshift([w.slice(1),1]);return b;
}
function reset(s){
  s=s.map(p=>[...p]);
  let q=0,ns=[],t=0,l=0;
  for(let f=0;f<500;f++){
    let p=s[0];
    if(p&&((q===0&&p[0]==="010")||(q===1&&p[0]==="100")||(q===2&&p[0]==="001"))){
      push(ns,1,p[1]);t+=3*p[1];l+=3*p[1];s.shift();continue;
    }
    let b=pop(s);
    if(q===0){
      if(!b){q=1;t++;}else if(ns.length){inc(ns);t+=3;l++}else return {bad:"empty",t};
    }else if(q===1){
      if(!b)return {s:[["0",1],...ns.reverse().map(([a,k])=>["1"+"0".repeat(a+1),k]),["101",1],...s],t:t+l+5};
      push(ns,1);q=2;t++;l+=3;
    }else if(q===2){q=b?3:0;t++}
    else{if(b)return {bad:"F1",t};push(ns,0);q=2;t++;l+=2}
  }
  return {bad:"fuel",t};
}
const bool=b=>b==="1"?"true":"false";
const word=s=>"["+s.map(([w,n])=>"⟨"+bool(w[0])+",["+[...w.slice(1)].map(bool).join(",")+"],"+(n-1)+"⟩").join(",")+"]";
function lean(){
 let s=[["0101",1]],t=6,index=0,out=[
 "import E2B20LateF1Jumps",
 "",
 "namespace BB6.Agent48LateF1",
 "open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper",
 "set_option maxHeartbeats 0",
 "set_option maxRecDepth 100000",
 "",
 "def w0 : Word := initial",
 "theorem chk0 : run0 table 6 ⟨0,[],[]⟩ = some (frame .a [] (decode w0)) := seed",
 ];
 let total=0;
 for(let j=1;j<=100;j++){
   let prev=t, n=0, z;
   while(n<500){
     z=reset(s);n++;total++;
     t+=z.t;
     if(z.bad)break;
     s=z.s;
   }
   if(z.bad){
     if(z.bad!=="F1"||t!==580812719||total!==19049)throw Error(JSON.stringify({z,t,total}));
     out.push("theorem exact_first_hole : ∃ z : Z0, run0 table "+t+" ⟨0,[],[]⟩ = some z ∧ z.q=5 ∧ z.l.headD false=true := by",
       "  have h : jumps "+n+" w"+(j-1)+" "+prev+" = .hole "+t+" := by decide +kernel",
       "  have hs := jumps_sound "+n+" w"+(j-1)+" "+prev+" chk"+(j-1),
       "  rw [h] at hs","  exact hs","",
       "#print axioms exact_first_hole","end BB6.Agent48LateF1");
     return out.join("\n")+"\n";
   }
   out.push("def w"+j+" : Word := "+word(s),
    "theorem chk"+j+" : run0 table "+t+" ⟨0,[],[]⟩ = some (frame .a [] (decode w"+j+")) := by",
    "  have h : jumps "+n+" w"+(j-1)+" "+prev+" = .reset "+t+" w"+j+" := by decide +kernel",
    "  have hs := jumps_sound "+n+" w"+(j-1)+" "+prev+" chk"+(j-1),
    "  rw [h] at hs","  exact hs","");
 }
 throw Error("not found");
}
if(require.main===module)process.stdout.write(lean());
module.exports={reset,lean};
