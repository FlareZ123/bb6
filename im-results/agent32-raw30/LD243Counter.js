const t="1RB0LD1RC0LE0RD0RE1LB0LC1LD1RF1RA---".match(/.../g);
const step=([q,l,r],opaque=false)=>{if(!l&&opaque)return null;let a=t[q*2+(l[0]==="1"?1:0)];if(a==="---")return null;const [b,d,s]=a,q2=s.charCodeAt(0)-65;if(d==="R"&&!r&&opaque)return null;return d==="R"?[q2,(r[0]||"0")+b+l.slice(1),r.slice(1)]:[q2,l.slice(1),b+r]};
// Word = [literalPrefix, periodicBlock, literalPrefix, ..., literalTail]
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const evalw=(w,n)=>w.map((p,i)=>i%2?p[0].repeat(n[p[1]]):p).join("");
const ev=(z,n)=>[z[0],evalw(z[1],n),evalw(z[2],n)];
function normw(w){let a=w.slice();for(let i=0;i+1<a.length;i+=2){while(a[i]&&a[i+1][0]&&a[i].at(-1)===a[i+1][0].at(-1)){let x=a[i].at(-1),[p,j]=a[i+1];a[i]=a[i].slice(0,-1);a[i+1]=[x+p.slice(0,-1),j];a[i+2]=x+a[i+2]}}return a}
const norm=z=>[z[0],normw(z[1]),normw(z[2])];
function frames(w){let a=normw(w),out=[a];if(a.length===1)return out;while(a[2]&&a[1][0]&&a[2][0]===a[1][0][0]){let x=a[2][0],[p,j]=a[1];a=a.slice();a[0]+=x;a[1]=[p.slice(1)+x,j];a[2]=a[2].slice(1);out.push(a)}return out}
function pop(w){if(!w[0]&&w.length>1)return null;return [w[0][0]||"0",[w[0].slice(1),...w.slice(1)]]}
function push(w,s){return [s+w[0],...w.slice(1)]}
function ps([q,l,r]){let x=pop(l);if(!x)return null;let a=t[q*2+(x[0]==="1"?1:0)];if(a==="---")return null;let [b,d,s]=a,q2=s.charCodeAt(0)-65;if(d==="L")return [q2,x[1],push(r,b)];let y=pop(r);if(!y)return null;return [q2,push(x[1],y[0]+b),y[1]]}
function tr(z,k){let a=[z];for(let i=0;i<k;i++){z=step(z);if(!z)throw Error("query "+i);a.push(z)}return a}

const ones=n=>"1".repeat(n),p="0"+ones(7),end="0"+ones(5);
const C=(a,b,ap,bp)=>[0,["0"+ones(a),...(ap?[ap,""]:[]),"0"+ones(b),...(bp?[bp,""]:[]),"0"+ones(11),[p,2],end].reduce((w,x)=>{if(typeof x==="string"&&typeof w.at(-1)==="string")w[w.length-1]+=x;else w.push(x);return w},[]),[""]];
const specs=[
 {name:"dec",start:C(4,7,["11",0],["11",1]),goal:C(6,5,["11",0],["11",1]),A:[12,24,66],B:303},
 {name:"even",start:C(4,5,["1111",0],null),goal:C(6,17,null,["1111",0]),A:[128,0,66],B:647},
 {name:"odd",start:C(6,5,["1111",0],null),goal:C(4,19,null,["1111",0]),A:[128,0,66],B:693}
];
specs[0].goal[1][4]+=p;
function solve(spec){
 const {start,goal,A,B}=spec, N=A.length, zero=A.map(()=>0),unit=A.map((_,j)=>A.map((_,i)=>+(i===j))),T=tr(ev(start,zero),B),U=unit.map((n,j)=>tr(ev(start,n),B+A[j]));
 if(!eq(T.at(-1),ev(goal,zero))||!U.every((u,j)=>eq(u.at(-1),ev(goal,unit[j]))))throw Error("bad endpoints "+spec.name);
 function aligned(z,b,a){return b<=B&&a.every((x,j)=>x<=A[j])&&eq(ev(z,zero),T[b])&&U.every((u,j)=>eq(ev(z,unit[j]),u[b+a[j]]))}
 function* moves(b,a,z){
  const lf=frames(z[1]),rf=frames(z[2]);
  if(b<B){const f=[z[0],lf.at(-1),rf.at(-1)],g=ps(f);if(g&&aligned(g,b+1,a))yield {b:b+1,a,z:g,edge:{kind:"step",f,g}}}
  for(let side=1;side<=2;side++)for(let s of (side===1?lf:rf)){
    if(s.length<3||s[0].length>40)continue;
    let [pr,[I,i],...tail]=s;
    if(a[i]>=A[i])continue;
    for(let o of (side===1?rf:lf)){
      const x=evalw(o,unit[i]),target=evalw(push(tail,pr),unit[i]);
      for(let k=1;k<=A[i]-a[i];k++){
        let v=U[i][b+a[i]+k];if(v[0]!==z[0]||v[side]!==target)continue;
        let y=v[3-side];if(y.length!==x.length+I.length)continue;
        let lo=0;while(lo<x.length&&x[lo]===y[lo])lo++;
        for(let j=Math.min(lo,40,o[0].length);j>=0;j--){
          if(x.slice(j)!==y.slice(j+I.length))continue;
          let op=o[0].slice(0,j),ot=[o[0].slice(j),...o.slice(1)],O=y.slice(j,j+I.length);
          let c=side===1?[z[0],pr+I,op]:[z[0],op,pr+I];
          for(let h=0;h<k&&c;h++)c=step(c,true);
          if(!c||c[0]!==z[0]||c[side]!==pr||c[3-side]!==op+O)continue;
          let f=side===1?[z[0],s,o]:[z[0],o,s],g=side===1?[z[0],push(tail,pr),[op,[O,i],...ot]]:[z[0],[op,[O,i],...ot],push(tail,pr)],aa=a.slice();aa[i]+=k;
          if(aligned(g,b,aa))yield {b,a:aa,z:g,edge:{kind:"sweep",f,g,k,side,p:pr,I,O,i,tail,op,ot}};
        }
      }
    }
  }
 }
 let z=start,b=0,a=zero,path=[];
 while(b<B||!eq(a,A)){let next=moves(b,a,z).next();if(next.done)break;let v=next.value;path.push(v.edge);b=v.b;a=v.a;z=v.z}
 return {path:b===B&&eq(a,A)&&eq(norm(z),norm(goal))?path:null,b,a,z};
}
const SUPPORT="import Agent46AutoPumpN\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace BB6.Agent32Raw30ZeroRELD243\nopen BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.AutoN BB6Coverage.Agent50Zipper\nopen BB6Coverage.Agent31Pump.Auto (rep_add)\n\ndef ns (a b c : Nat) (i : Nat) : Nat := if i=0 then a else if i=1 then b else c\n\ntheorem stepBlock (p : PartialMachine) (k : Nat) (z z' : PZ)\n    (h : traceRun p (List.replicate k Action.step) z = some ⟨z',[],k⟩) (v : Nat → Nat) :\n    run0 p k (z.eval v) = some (z'.eval v) := by\n  simpa [evalCosts] using traceRun_sound p (List.replicate k Action.step) h v\n\ntheorem sweepBlock (p : PartialMachine) (op : Action) (i k : Nat) (z z' : PZ)\n    (h : action p op z = some ⟨z',[(i,k)],0⟩) (v : Nat → Nat) :\n    run0 p (k*v i) (z.eval v) = some (z'.eval v) := by\n  simpa [evalCosts] using action_sound p op h v\n\ntheorem reframe (p : PartialMachine) (z z' : PZ) (h : z.norm = z'.norm) (v : Nat → Nat) :\n    run0 p 0 (z.eval v) = some (z'.eval v) := by\n  have H := congrArg (fun x : PZ => x.eval v) h\n  rw [PZ.norm_sound,PZ.norm_sound] at H\n  exact congrArg some H\n\n";
function render(){
 const w=s=>'['+Array.from(s,c=>c==='1'?'true':'false').join(',')+']';
 const word=a=>a.length===1?'(.lit '+w(a[0])+')':'(.periodic '+w(a[0])+' '+w(a[1][0])+' '+a[1][1]+' '+word(a.slice(2))+')';
 const pz=z=>' (⟨'+z[0]+','+word(z[1])+','+word(z[2])+'⟩ : PZ)';
 const z=c=>'(⟨'+c[0]+','+w(c[1])+','+w(c[2])+'⟩ : Z0)';
 const join=a=>a.reduce((x,y)=>"(join0 "+x+" "+y+")");
 let lines=["def table : PartialMachine := fun s => match s.1.val,s.2 with"];
 for(let i=0;i<12;i++){let a=t[i];if(a==="---")continue;lines.push("  | "+(i>>1)+","+(i%2===1?"true":"false")+" => some (some ⟨"+(a[0]==="1"?"true":"false")+","+(a[1]==="R"?"true":"false")+","+(a.charCodeAt(2)-65)+"⟩)")}
 lines.push("  | _,_ => none");
 for(const spec of specs){
  const result=solve(spec);if(!result.path)throw Error("no symbolic trace "+spec.name);
  let chunks=[],prev=spec.start;
  for(const x of result.path){
    if(!eq(prev,x.f)){if(!eq(norm(prev),norm(x.f)))throw Error("bad frame");chunks.push({kind:"frame",f:prev,g:x.f})}
    if(x.kind==="step"&&chunks.at(-1)?.kind==="steps"&&chunks.at(-1).k<80&&eq(chunks.at(-1).g,x.f)){chunks.at(-1).k++;chunks.at(-1).g=x.g}
    else if(x.kind==="step")chunks.push({kind:"steps",f:x.f,g:x.g,k:1});
    else chunks.push(x);prev=x.g;
  }
  if(!eq(prev,spec.goal)){if(!eq(norm(prev),norm(spec.goal)))throw Error("bad endpoint");chunks.push({kind:"frame",f:prev,g:spec.goal})}
  let costs=[],hs=[];
  for(let i=0;i<chunks.length;i++){let x=chunks[i],f=pz(x.f),g=pz(x.g),h=spec.name+"_"+i;hs.push("("+h+" v)");
    if(x.kind==="steps"){costs.push(""+x.k);lines.push("theorem "+h+" (v : Nat → Nat) : run0 table "+x.k+" ("+f+".eval v) = some ("+g+".eval v) :=","  stepBlock table "+x.k+f+g+" (by decide) v")}
    else if(x.kind==="frame"){costs.push("0");lines.push("theorem "+h+" (v : Nat → Nat) : run0 table 0 ("+f+".eval v) = some ("+g+".eval v) :=","  reframe table"+f+g+" (by decide) v")}
    else{let op=x.side===1?'(.left '+w(x.p)+' '+w(x.op)+' '+w(x.I)+' '+w(x.O)+' '+word(x.tail)+' '+word(x.ot)+' '+x.i+' '+x.k+')':'(.right '+w(x.op)+' '+w(x.p)+' '+w(x.I)+' '+w(x.O)+' '+word(x.ot)+' '+word(x.tail)+' '+x.i+' '+x.k+')';costs.push(x.k+"*v "+x.i);lines.push("theorem "+h+" (v : Nat → Nat) : run0 table ("+x.k+"*v "+x.i+") ("+f+".eval v) = some ("+g+".eval v) :=","  sweepBlock table "+op+" "+x.i+" "+x.k+f+g+" (by decide) v")}
  }
  const clock=spec.A.map((a,i)=>a+"*v "+i).concat(spec.B).join("+");
  lines.push("theorem "+spec.name+"Raw (v : Nat → Nat) : run0 table ("+clock+") ("+pz(spec.start)+".eval v) = some ("+pz(spec.goal)+".eval v) := by","  rw [show "+clock+"="+costs.join("+")+" by omega]","  exact "+join(hs));
 }
 const family=[0,["0"+ones(4),["11",0],"0"+ones(5),["11",1],"0"+ones(11),[p,2],end],[""]];
 lines.push("def C (a b c : Nat) : Z0 := "+pz(family)+".eval (ns a b c)");
 lines.push("theorem rep_two (k : Nat) : rep [true,true] (2*k) = rep [true,true,true,true] k := by",
 "  induction k with",
 "  | zero => rfl",
 "  | succ k ih =>",
 "    rw [show 2*(k+1)=2*k+1+1 by omega]",
 "    simp only [rep,ih,List.append_assoc]",
 "    rfl",
 "theorem dec (a b c : Nat) : run0 table (12*a+24*b+66*c+303) (C a (b+1) c) = some (C (a+1) b (c+1)) := by",
 "  have h := decRaw (ns a b c)",
 "  simpa [C,PZ.eval,Word.eval,ns,rep,List.append_assoc] using h",
 "theorem even (a c : Nat) : run0 table (128*a+66*c+647) (C (2*a) 0 c) = some (C 1 (2*a+6) c) := by",
 "  have h := evenRaw (ns a 0 c)",
 "  simpa [C,PZ.eval,Word.eval,ns,rep,List.append_assoc,rep_two,show 2*a+6=2*a+1+1+1+1+1+1 by omega] using h",
 "theorem odd (a c : Nat) : run0 table (128*a+66*c+693) (C (2*a+1) 0 c) = some (C 0 (2*a+7) c) := by",
 "  have h := oddRaw (ns a 0 c)",
 "  simpa [C,PZ.eval,Word.eval,ns,rep,List.append_assoc,rep_two,show 2*a+7=2*a+1+1+1+1+1+1+1 by omega] using h",
 "theorem next (a b c : Nat) : ∃ t a' b' c', 0<t ∧ run0 table t (C a b c) = some (C a' b' c') := by",
 "  cases b with",
 "  | succ b => exact ⟨12*a+24*b+66*c+303,a+1,b,c+1,by omega,dec a b c⟩",
 "  | zero =>",
 "    let n := a/2",
 "    have h : a=2*n ∨ a=2*n+1 := by omega",
 "    rcases h with h|h",
 "    · rw [h]; exact ⟨128*n+66*c+647,1,2*n+6,c,by omega,even n c⟩",
 "    · rw [h]; exact ⟨128*n+66*c+693,0,2*n+7,c,by omega,odd n c⟩");
 let c=[0,"",""],seeds=[];
 for(let i=0;i<8473;){let begin=c,k=Math.min(80,8473-i),name="seed"+seeds.length;for(let j=0;j<k;j++){c=step(c);if(!c)throw Error("seed hole")};lines.push("theorem "+name+" : run0 table "+k+" "+z(begin)+" = some "+z(c)+" := by decide");seeds.push(name);i+=k}
 const seed=[1,14,8];if(!eq(c,ev(family,seed)))throw Error("bad seed "+JSON.stringify(c));
 lines.push("theorem first : run0 table 8473 ⟨0,[],[]⟩ = some (C 1 14 8) := by","  exact "+join(seeds),
 "theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by",
 "  have arbitrary : ∀ k, ∃ t a b c, k ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (C a b c) := by",
 "    intro k",
 "    induction k with",
 "    | zero => exact ⟨8473,1,14,8,by omega,first⟩",
 "    | succ k ih =>",
 "      obtain ⟨t,a,b,c,ht,hr⟩ := ih",
 "      obtain ⟨s,a',b',c',hs,hr'⟩ := next a b c",
 "      exact ⟨t+s,a',b',c',by omega,join0 hr hr'⟩",
 "  intro n",
 "  obtain ⟨t,a,b,c,ha,hr⟩ := arbitrary n",
 "  have hz : (zrun table t BB6Coverage.Agent31Pump.start).map project = some (C a b c) :=",
 "    (run_project table t BB6Coverage.Agent31Pump.start).trans hr",
 "  cases h : zrun table t BB6Coverage.Agent31Pump.start with",
 "  | none => simp [h] at hz",
 "  | some z =>",
 "    have H := zrun_sound table m hm t BB6Coverage.Agent31Pump.start z h",
 "    rw [start_embed] at H",
 "    rw [show t=n+(t-n) by omega,run_append] at H",
 "    cases he : run m n blank with",
 "    | none => simp [he] at H",
 "    | some c => rfl",
 "#print axioms never","end BB6.Agent32Raw30ZeroRELD243","");
 return SUPPORT+lines.join("\n");
}
if(typeof require!=="undefined"&&require.main===module)require("fs").writeFileSync(process.argv[2]||"Raw30ZeroRELD243.lean",render());
