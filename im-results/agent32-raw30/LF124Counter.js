
const t="1RB0LF1RC1RA0RD0RE1LB---1LF0RB0LC1LA".match(/.../g);
const step=([q,l,r],opaque=false)=>{if(l[0]==="X"||(!l&&opaque))return null;let a=t[q*2+(l[0]==="1"?1:0)];if(a==="---")return null;const [b,d,s]=a,q2=s.charCodeAt(0)-65;if(d==="R"&&(r[0]==="X"||(!r&&opaque)))return null;return d==="R"?[q2,(r[0]||"0")+b+l.slice(1),r.slice(1)]:[q2,l.slice(1),b+r]};
const specs=[
  ["high",4,8,9,0,16,192,true],
  ["low0",6,0,4,9,8,109,false],
  ["low1",6,1,4,11,8,117,false],
  ["low2",6,2,10,0,12,364,false],
  ["low3",6,3,10,2,12,372,false],
  ["low4",6,4,5,13,16,315,false],
  ["low5",6,5,5,15,16,323,false],
  ["low6",6,6,11,4,20,556,false],
  ["low7",6,7,11,6,20,564,false],
];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const evalw=(w,n)=>w.map((p,i)=>i%2?p.repeat(n):p).join("");
const ev=(z,n)=>[z[0],evalw(z[1],n),evalw(z[2],n)];
function normw(w){let a=w.slice();for(let i=0;i+1<a.length;i+=2){while(a[i]&&a[i+1]&&a[i].at(-1)===a[i+1].at(-1)){let x=a[i].at(-1);a[i]=a[i].slice(0,-1);a[i+1]=x+a[i+1].slice(0,-1);a[i+2]=x+a[i+2]}}return a}
const norm=z=>[z[0],normw(z[1]),normw(z[2])];
function frames(w){let a=normw(w),out=[a];if(a.length===1)return out;while(a[2]&&a[1]&&a[2][0]===a[1][0]){let x=a[2][0];a=a.slice();a[0]+=x;a[1]=a[1].slice(1)+x;a[2]=a[2].slice(1);out.push(a)}return out}
function pop(w){if(w[0][0]==="X"||(!w[0]&&w.length>1))return null;return [w[0][0]||"0",[w[0].slice(1),...w.slice(1)]]}
function push(w,s){return [s+w[0],...w.slice(1)]}
function ps([q,l,r]){let x=pop(l);if(!x)return null;let a=t[q*2+(x[0]==="1"?1:0)];if(a==="---")return null;let [b,d,s]=a,q2=s.charCodeAt(0)-65;if(d==="L")return [q2,x[1],push(r,b)];let y=pop(r);if(!y)return null;return [q2,push(x[1],y[0]+b),y[1]]}
function tr(z,k){let a=[z];for(let i=0;i<k;i++){z=step(z);if(!z)throw Error("query "+i);a.push(z)}return a}

function solveSpec(spec){
  const [name,n,m,n2,m2,A,B,high]=spec;
  const start=[0,["001"],["10".repeat(n),"10","1".repeat(m)+(high?"X":"")]];
  const goal=[0,["001"],high?["10".repeat(n2),"10","X"]:["10".repeat(n2)+"1".repeat(m2),"11",""]];
  const T=tr(ev(start,0),B),U=tr(ev(start,1),B+A);
  if(!eq(T.at(-1),ev(goal,0))||!eq(U.at(-1),ev(goal,1)))throw Error("bad endpoints "+name);
  const memo=new Set();let visits=0,maxb=0,maxa=0;
function aligned(z,b,a){return b<=B&&a<=A&&eq(ev(z,0),T[b])&&eq(ev(z,1),U[b+a])}

function* moves(b,a,z){
  const lf=frames(z[1]),rf=frames(z[2]);
  if(b<B){const f=[z[0],lf.at(-1),rf.at(-1)],g=ps(f);if(g&&aligned(g,b+1,a))yield {b:b+1,a,z:g,edge:{kind:"step",f,g}}}
  if(a<A)for(let side=1;side<=2;side++){
    for(let s of (side===1?lf:rf)){
      if(s.length===1||s[0].length>16)continue;
      let [p,I,...tail]=s;
      for(let o of (side===1?rf:lf)){
        for(let j=0;j<=Math.min(16,o[0].length);j++){
          let op=o[0].slice(0,j),ot=[o[0].slice(j),...o.slice(1)];
          let c=side===1?[z[0],p+I,op]:[z[0],op,p+I];
          for(let k=1;k<=Math.min(150,A-a);k++){
            c=step(c,true);if(!c)break;
            if(c[0]!==z[0]||c[side]!==p||!c[3-side].startsWith(op))continue;
            let O=c[3-side].slice(j);
            if(!O||O.length!==I.length)continue;
            let f=side===1?[z[0],s,o]:[z[0],o,s],g=side===1?[z[0],push(tail,p),[op,O,...ot]]:[z[0],[op,O,...ot],push(tail,p)];
            if(aligned(g,b,a+k))yield {b,a:a+k,z:g,edge:{kind:"sweep",f,g,k,side,p,I,tail,op,O,ot}};
          }
        }
      }
    }
  }
}
function solve(){
let st=[{b:0,a:0,z:start,it:null}],path=null;
while(st.length){
  let u=st.at(-1);
  if(u.b===B&&u.a===A&&eq(norm(u.z),norm(goal))){path=st.slice(1).map(x=>x.edge);break}
  if(!u.it){
    let key=u.b+"|"+u.a+"|"+JSON.stringify(norm(u.z));if(memo.has(key)){st.pop();continue}
    memo.add(key);visits++;maxb=Math.max(maxb,u.b);maxa=Math.max(maxa,u.a);if(visits>150000)break;
    u.it=moves(u.b,u.a,u.z);
  }
  let nx=u.it.next();if(nx.done)st.pop();else st.push({...nx.value,it:null});
}
return {path,visits,maxb,maxa,last:st.at(-1)?.z};
}



  return {spec,start,goal,...solve()};
}

const SUPPORT="import Agent46AutoPump\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace BB6.Agent32Raw30ZeroRELF124\nopen BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto BB6Coverage.Agent50Zipper\n\ndef w (s : String) : List Bool := s.toList.map (· == '1')\n\ntheorem stepBlock (p : PartialMachine) (k : Nat) (z z' : PZ)\n    (h : traceRun p (List.replicate k Action.step) z = some ⟨z',0,k⟩) (n : Nat) :\n    run0 p k (z.eval n) = some (z'.eval n) := by\n  simpa only [Nat.zero_mul,Nat.zero_add] using traceRun_sound p (List.replicate k Action.step) h n\n\ntheorem sweepBlock (p : PartialMachine) (op : Action) (k : Nat) (z z' : PZ)\n    (h : action p op z = some ⟨z',k,0⟩) (n : Nat) :\n    run0 p (k*n) (z.eval n) = some (z'.eval n) := by\n  simpa only [Nat.add_zero] using action_sound p op h n\n\ntheorem reframe (p : PartialMachine) (z z' : PZ) (h : z.norm = z'.norm) (n : Nat) :\n    run0 p 0 (z.eval n) = some (z'.eval n) := by\n  have H := congrArg (fun x : PZ => x.eval n) h\n  rw [PZ.norm_sound,PZ.norm_sound] at H\n  exact congrArg some H\n\n";

function render(shortOpen=false){
  let lines=["def table : PartialMachine := fun s => match s.1.val,s.2 with"];
  for(let i=0;i<12;i++){let a=t[i];if(a==="---")continue;lines.push("  | "+(i>>1)+","+(i%2===1?"true":"false")+" => some (some ⟨"+(a[0]==="1"?"true":"false")+","+(a[1]==="R"?"true":"false")+","+(a.charCodeAt(2)-65)+"⟩)")}
  lines.push("  | _,_ => none");
  const bits=s=>'['+Array.from(s,c=>c==='1'?'true':'false').join(',')+']';
  const w=s=>s.endsWith("X")?'('+bits(s.slice(0,-1))+' ++ U)':bits(s);
  const word=a=>a.length===1?'(.lit '+w(a[0])+')':'(.periodic '+w(a[0])+' '+w(a[1])+' '+word(a.slice(2))+')';
  const pz=z=>' (⟨'+z[0]+','+word(z[1])+','+word(z[2])+'⟩ : PZ)';
  const z=c=>'(⟨'+c[0]+','+w(c[1])+','+w(c[2])+'⟩ : Z0)';
  const join=a=>a.reduce((x,y)=>"(join0 "+x+" "+y+")");
  for(const spec of specs){
    const [name,n,m,n2,m2,A,B,high]=spec,result=solveSpec(spec);
    if(!result.path)throw Error("no symbolic trace "+name);
    let chunks=[],prev=result.start;
    for(const x of result.path){
      if(!eq(prev,x.f)){if(!eq(norm(prev),norm(x.f)))throw Error("bad frame");chunks.push({kind:"frame",f:prev,g:x.f})}
      if(x.kind==="step"&&chunks.at(-1)?.kind==="steps"&&chunks.at(-1).k<80&&eq(chunks.at(-1).g,x.f)){chunks.at(-1).k++;chunks.at(-1).g=x.g}
      else if(x.kind==="step")chunks.push({kind:"steps",f:x.f,g:x.g,k:1});
      else chunks.push(x);prev=x.g;
    }
    if(!eq(prev,result.goal)){if(!eq(norm(prev),norm(result.goal)))throw Error("bad endpoint");chunks.push({kind:"frame",f:prev,g:result.goal})}
    let costs=[],hs=[],param=high?" (U : List Bool)":"";
    for(let i=0;i<chunks.length;i++){let x=chunks[i],f=pz(x.f),g=pz(x.g),h=name+"_"+i;hs.push("("+h+(high?" U":"")+" k)");
      if(x.kind==="steps"){
        costs.push(""+x.k);
        const statement="theorem "+h+param+" (k : Nat) : run0 table "+x.k+" ("+f+".eval k) = some ("+g+".eval k) :=";
        if(shortOpen&&high&&x.k>8){
          // Keep the original theorem signature; factor only the open-term
          // conversion into bounded reductions, without using native_decide.
          let c=x.f,parts=[];
          for(let j=0;j<x.k;){let begin=c,n=Math.min(8,x.k-j);
            for(let u=0;u<n;u++){c=ps(c);if(!c)throw Error("open chunk touches opaque suffix")}
            parts.push("(stepBlock table "+n+pz(begin)+pz(c)+" rfl k)");j+=n;
          }
          if(!eq(c,x.g))throw Error("open chunk endpoint changed "+h);
          lines.push(statement+" by","  exact "+join(parts));
        }else lines.push(statement,"  stepBlock table "+x.k+f+g+(high?" rfl k":" (by decide) k"));
      }
      else if(x.kind==="frame"){costs.push("0");lines.push("theorem "+h+param+" (k : Nat) : run0 table 0 ("+f+".eval k) = some ("+g+".eval k) :=","  reframe table"+f+g+(high?" rfl k":" (by decide) k"))}
      else{let op=x.side===1?'(.left '+w(x.p)+' '+w(x.op)+' '+w(x.I)+' '+w(x.O)+' '+word(x.tail)+' '+word(x.ot)+' '+x.k+')':'(.right '+w(x.op)+' '+w(x.p)+' '+w(x.I)+' '+w(x.O)+' '+word(x.ot)+' '+word(x.tail)+' '+x.k+')';costs.push(x.k+"*k");
        let proof=high?"(by\n    simp only [action]\n    split\n    · rfl\n    · rename_i h\n      exact False.elim (h (by repeat' first | rfl | exact True.intro | constructor)))":"(by decide)";
        lines.push("theorem "+h+param+" (k : Nat) : run0 table ("+x.k+"*k) ("+f+".eval k) = some ("+g+".eval k) :=","  sweepBlock table "+op+" "+x.k+f+g+" "+proof+" k")}
    }
    lines.push("theorem "+name+"Raw"+param+" (k : Nat) : run0 table ("+A+"*k+"+B+") ("+pz(result.start)+".eval k) = some ("+pz(result.goal)+".eval k) := by","  rw [show "+A+"*k+"+B+"="+costs.join("+")+" by omega]","  exact "+join(hs));
  }
  lines.push("def C (n m : Nat) : Z0 := ⟨0,w \"001\",rep (w \"10\") n ++ rep (w \"1\") m⟩",
  "theorem rep_two (k : Nat) : rep (w \"11\") k = rep (w \"1\") (2*k) := by",
  "  induction k with","  | zero => rfl","  | succ k ih =>","    rw [show 2*(k+1)=2+2*k by omega, ← rep_add (w \"1\") 2 (2*k)]","    change w \"11\" ++ rep (w \"11\") k = rep (w \"1\") 2 ++ rep (w \"1\") (2*k)","    rw [ih]","    rfl",
  "theorem high (k m : Nat) : run0 table (16*k+192) (C (4+k) (8+m)) = some (C (9+k) m) := by",
  "  unfold C","  rw [← rep_add (w \"10\") 4 k, ← rep_add (w \"1\") 8 m, ← rep_add (w \"10\") 9 k]",
  "  have h := highRaw (rep (w \"1\") m) k",
  "  simp only [PZ.eval,Word.eval,List.append_assoc,List.append_nil,List.nil_append] at h",
  "  change run0 table (16*k+192) ⟨0,"+bits("001")+","+bits("10".repeat(4))+" ++ (rep "+bits("10")+" k ++ ("+bits("1".repeat(8))+" ++ rep (w \"1\") m))⟩ = some ⟨0,"+bits("001")+","+bits("10".repeat(9))+" ++ (rep "+bits("10")+" k ++ rep (w \"1\") m)⟩",
  "  exact h");
  for(const spec of specs.slice(1)){
    const [name,n,m,n2,m2,A,B]=spec;
    lines.push("theorem "+name+" (k : Nat) : run0 table ("+A+"*k+"+B+") (C (6+k) "+m+") = some (C "+n2+" ("+m2+"+2*k)) := by",
    "  unfold C","  rw [← rep_add (w \"10\") 6 k, ← rep_add (w \"1\") "+m2+" (2*k), ← rep_two k]",
      "  have h := "+name+"Raw k",
    "  simp only [PZ.eval,Word.eval,List.append_assoc,List.append_nil,List.nil_append] at h",
    "  change run0 table ("+A+"*k+"+B+") ⟨0,"+bits("001")+","+bits("10".repeat(6))+" ++ (rep "+bits("10")+" k ++ "+bits("1".repeat(m))+")⟩ = some ⟨0,"+bits("001")+","+bits("10".repeat(n2)+"1".repeat(m2))+" ++ rep "+bits("11")+" k⟩",
    "  simpa only [List.append_nil] using h");
  }
  lines.push("def Good (n m : Nat) : Prop := 6 ≤ n ∨ (4 ≤ n ∧ 8 ≤ m)",
  "theorem nextGood (n m : Nat) (hg : Good n m) : ∃ t n' m', 0<t ∧ Good n' m' ∧ run0 table t (C n m) = some (C n' m') := by",
  "  unfold Good at hg","  by_cases hm : 8 ≤ m","  · let k := n-4","    let j := m-8","    have en : n=4+k := by omega","    have em : m=8+j := by omega",
  "    refine ⟨16*k+192,9+k,j,by omega,by unfold Good; omega,?_⟩","    rw [en,em]","    exact high k j",
  "  · let k := n-6","    have en : n=6+k := by omega","    have hc : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 := by omega",
  "    rcases hc with h0|h1|h2|h3|h4|h5|h6|h7");
  for(const spec of specs.slice(1)){
    const [name,n,m,n2,m2,A,B]=spec;lines.push("    · refine ⟨"+A+"*k+"+B+","+n2+","+m2+"+2*k,by omega,by unfold Good; omega,?_⟩","      rw [en,h"+m+"]","      exact "+name+" k")
  }
  let c=[0,"",""],seeds=[];
  for(let i=0;i<1151;){let begin=c,k=Math.min(80,1151-i),name="seed"+seeds.length;for(let j=0;j<k;j++){c=step(c);if(!c)throw Error("seed hole")};lines.push("theorem "+name+" : run0 table "+k+" "+z(begin)+" = some "+z(c)+" := by decide");seeds.push(name);i+=k}
  if(!eq(c,[0,"001","10".repeat(10)+"1".repeat(10)]))throw Error("bad seed");
  lines.push("theorem first : run0 table 1151 ⟨0,[],[]⟩ = some (C 10 10) := by","  exact "+join(seeds),
  "theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by",
  "  have arbitrary : ∀ k, ∃ t n j, k ≤ t ∧ Good n j ∧ run0 table t ⟨0,[],[]⟩ = some (C n j) := by",
  "    intro k","    induction k with","    | zero => exact ⟨1151,10,10,by omega,Or.inl (by omega),first⟩",
  "    | succ k ih =>","      obtain ⟨t,n,j,ht,hg,hr⟩ := ih","      obtain ⟨s,n',j',hs,hg',hr'⟩ := nextGood n j hg",
  "      exact ⟨t+s,n',j',by omega,hg',join0 hr hr'⟩",
  "  intro a","  obtain ⟨t,n,j,ha,_,hr⟩ := arbitrary a",
  "  have hz : (zrun table t BB6Coverage.Agent31Pump.start).map project = some (C n j) :=",
  "    (run_project table t BB6Coverage.Agent31Pump.start).trans hr",
  "  cases h : zrun table t BB6Coverage.Agent31Pump.start with",
  "  | none => simp [h] at hz",
  "  | some z =>",
  "    have H := zrun_sound table m hm t BB6Coverage.Agent31Pump.start z h",
  "    rw [start_embed] at H",
  "    rw [show t=a+(t-a) by omega,run_append] at H",
  "    cases he : run m a blank with",
  "    | none => simp [he] at H",
  "    | some c => rfl",
  "#print axioms never","end BB6.Agent32Raw30ZeroRELF124","");
  return SUPPORT+lines.join("\n");
}
if(typeof require!=="undefined"&&require.main===module)require("fs").writeFileSync(process.argv[2]||"Raw30ZeroRELF124.lean",render(process.argv.includes("--short-open")));
