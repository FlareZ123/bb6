/* Exact affine sweep certificates for Raw30/ZeroRE/1LD rows 17,135,217,222,238,290,313.
 * Derived from LF34MultiSweep.js, with fixed literal specs and no untrusted certificate premises.
 * node LDPeriodicSweep.js OUTPUT.lean ROW
 */
const specs={
  "17": {
    "table": "1RB1LB1RC0LA0RD0RE1LB0RF1LD0RB---0RC",
    "j": 20,
    "d": 24,
    "A": 344,
    "B": 1402,
    "seed": 2614,
    "start": [
      0,
      [
        ""
      ],
      [
        "01110111110111111111111111110111110111111111111111110111110111111111",
        "111111110111110111111111",
        "0111011101111"
      ]
    ]
  },
  "135": {
    "table": "1RB---1RC0LB0RD0RE1LB0LF1LD0RC0LF1LA",
    "start": [
      1,
      [
        "01"
      ],
      [
        "100110011001100110011001100110011001100110011001",
        "100110011001100110011001",
        "0110010"
      ]
    ],
    "A": 5616,
    "B": 13450,
    "seed": 9718
  },
  "217": {
    "table": "1RB0RA1RC1LD0RD0RE1LB0LE1LD0LF0LA---",
    "start": [
      0,
      [
        ""
      ],
      [
        "000100001101111",
        "0011000110",
        "",
        "11",
        ""
      ]
    ],
    "A": 620,
    "B": 1136,
    "seed": 435
  },
  "222": {
    "table": "1RB0LC1RC0LE0RD0RE1LB1RF1LD0LA---1RB",
    "start": [
      2,
      [
        "01110111",
        "11011101110111110111",
        "0111110111011111011111011101110111110111011111011101111101110111110111011"
      ],
      [
        "11011"
      ]
    ],
    "A": 328,
    "B": 1620,
    "seed": 86686,
    "packed": true,
    "entryExponent": 19
  },
  "238": {
    "table": "1RB---1RC0LE0RD0RE1LB0RF1LD0LE1RD0RA",
    "start": [
      0,
      [
        "000011001001100110010010010",
        "00110010010010001100100100110011001001001100110011001001001100110010010011001001001",
        "00110010010010001100"
      ],
      [
        ""
      ]
    ],
    "A": 11808,
    "B": 13285,
    "seed": 2029
  },
  "290": {
    "table": "1RB0LC1RC0RF0RD0RE1LB0RA1LD0LB---0LE",
    "start": [
      0,
      [
        "10011011011",
        "11111111011011011",
        "11011110111101111",
        "0111101111011110111101111",
        ""
      ],
      [
        ""
      ]
    ],
    "A": 4600,
    "B": 5330,
    "seed": 991
  },
  "313": {
    "table": "1RB1LE1RC1RF0RD0RE1LB0LA1LD1RD---0RA",
    "j": 1,
    "d": 20,
    "A": 624,
    "B": 4574,
    "seed": 14442,
    "start": [
      0,
      [
        ""
      ],
      [
        "0110000000011000000001100000000110000000011000000001100000000110000000011000000001100000000110000000011000000001100000000",
        "11000000001100000000",
        "00110000110001100110"
      ]
    ]
  }
};
function generate(id){
const spec=specs[id];if(!spec)throw Error('unknown row '+id);

const t=spec.table.match(/.../g);
const step=([q,l,r],opaque=false)=>{if(!l&&opaque)return null;let a=t[q*2+(l[0]==="1"?1:0)];if(a==="---")return null;const [b,d,s]=a,q2=s.charCodeAt(0)-65;if(d==="R"&&!r&&opaque)return null;return d==="R"?[q2,(r[0]||"0")+b+l.slice(1),r.slice(1)]:[q2,l.slice(1),b+r]};
// Word = [literalPrefix, periodicBlock, literalPrefix, ..., literalTail]
const start=spec.start;
const grow=w=>w.map((p,i)=>i%2?p:p+(w[i+1]||""));
const goal=[start[0],grow(start[1]),grow(start[2])];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const evalw=(w,n)=>w.map((p,i)=>i%2?p.repeat(n):p).join("");
const ev=(z,n)=>[z[0],evalw(z[1],n),evalw(z[2],n)];
function normw(w){let a=w.slice();for(let i=0;i+1<a.length;i+=2){while(a[i]&&a[i+1]&&a[i].at(-1)===a[i+1].at(-1)){let x=a[i].at(-1);a[i]=a[i].slice(0,-1);a[i+1]=x+a[i+1].slice(0,-1);a[i+2]=x+a[i+2]}}return a}
const norm=z=>[z[0],normw(z[1]),normw(z[2])];
function frames(w){let a=normw(w),out=[a];if(a.length===1)return out;while(a[2]&&a[1]&&a[2][0]===a[1][0]){let x=a[2][0];a=a.slice();a[0]+=x;a[1]=a[1].slice(1)+x;a[2]=a[2].slice(1);out.push(a)}return out}
function pop(w){if(!w[0]&&w.length>1)return null;return [w[0][0]||"0",[w[0].slice(1),...w.slice(1)]]}
function push(w,s){return [s+w[0],...w.slice(1)]}
function ps([q,l,r]){let x=pop(l);if(!x)return null;let a=t[q*2+(x[0]==="1"?1:0)];if(a==="---")return null;let [b,d,s]=a,q2=s.charCodeAt(0)-65;if(d==="L")return [q2,x[1],push(r,b)];let y=pop(r);if(!y)return null;return [q2,push(x[1],y[0]+b),y[1]]}
function tr(z,k){let a=[z];for(let i=0;i<k;i++){z=step(z);if(!z)throw Error("query "+i);a.push(z)}return a}
const A=spec.A,B=spec.B,T=tr(ev(start,0),B),U=tr(ev(start,1),B+A);
function aligned(z,b,a){return b<=B&&a<=A&&eq(ev(z,0),T[b])&&eq(ev(z,1),U[b+a])}
const memo=new Set();let visits=0,maxb=0,maxa=0;
function* moves(b,a,z){
  const lf=frames(z[1]),rf=frames(z[2]);
  if(b<B){const f=[z[0],lf.at(-1),rf.at(-1)],g=ps(f);if(g&&aligned(g,b+1,a))yield {b:b+1,a,z:g,edge:{kind:"step",f,g}}}
  if(a<A)for(let side=1;side<=2;side++){
    for(let s of (side===1?lf:rf)){
      if(s.length===1||s[0].length>32)continue;
      let [p,I,...tail]=s;
      for(let o of (side===1?rf:lf)){
        for(let j=0;j<=Math.min(24,o[0].length);j++){
          let op=o[0].slice(0,j),ot=[o[0].slice(j),...o.slice(1)];
          let c=side===1?[z[0],p+I,op]:[z[0],op,p+I];
          for(let k=1;k<=Math.min(180,A-a);k++){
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
function solveDFS(){
let st=[{b:0,a:0,z:start,it:null}],path=null;
while(st.length){
  let u=st.at(-1);
  if(u.b===B&&u.a===A&&eq(norm(u.z),norm(goal))){path=st.slice(1).map(x=>x.edge);break}
  if(!u.it){
    let key=u.b+"|"+u.a+"|"+JSON.stringify(norm(u.z));if(memo.has(key)){st.pop();continue}
    memo.add(key);visits++;maxb=Math.max(maxb,u.b);maxa=Math.max(maxa,u.a);if(visits>50000)break;
    u.it=moves(u.b,u.a,u.z);
  }
  let nx=u.it.next();if(nx.done)st.pop();else st.push({...nx.value,it:null});
}
return {path,visits,maxb,maxa,last:st.at(-1)?.z};
}


// For long one-period sweeps, index the aligned concrete trajectories by
// unchanged source side. This avoids scanning every intermediate clock for
// every possible guard. The proposed kernel is still replayed with opaque tails.
function solveGreedy(){
const idx=new Map();for(let i=0;i<U.length;i++){let c=U[i];for(let side=1;side<=2;side++){let key=c[0]+"|"+side+"|"+c[side];if(!idx.has(key))idx.set(key,[]);idx.get(key).push(i)}}
function* nextMoves(b,a,z){
  const lf=frames(z[1]),rf=frames(z[2]);
  if(b<B){const f=[z[0],lf.at(-1),rf.at(-1)],g=ps(f);if(g&&aligned(g,b+1,a))yield {b:b+1,a,z:g,edge:{kind:"step",f,g}}}
  if(a<A)for(let side=1;side<=2;side++){
    for(let s of (side===1?lf:rf)){
      if(s.length<3||s[0].length>40)continue;
      let [p,I,...tail]=s;
      for(let o of (side===1?rf:lf)){
      const x=evalw(o,1),key=z[0]+"|"+side+"|"+evalw(push(tail,p),1),times=idx.get(key)||[];
      for(let jTime of times){let k=jTime-b-a;if(k<1||k>A-a)continue;let y=U[jTime][3-side];if(y.length!==x.length+I.length)continue;
        let lo=0;while(lo<x.length&&x[lo]===y[lo])lo++;
        for(let j=Math.min(lo,40,o[0].length);j>=0;j--){if(x.slice(j)!==y.slice(j+I.length))continue;
          let op=o[0].slice(0,j),ot=[o[0].slice(j),...o.slice(1)],O=y.slice(j,j+I.length);
          let c=side===1?[z[0],p+I,op]:[z[0],op,p+I];
          for(let h=0;h<k&&c;h++)c=step(c,true);
          if(!c||c[0]!==z[0]||c[side]!==p||c[3-side]!==op+O)continue;
          let f=side===1?[z[0],s,o]:[z[0],o,s],g=side===1?[z[0],push(tail,p),[op,O,...ot]]:[z[0],[op,O,...ot],push(tail,p)];
          if(aligned(g,b,a+k))yield {b,a:a+k,z:g,edge:{kind:"sweep",f,g,k,side,p,I,tail,op,O,ot}};
        }
      }
      }
    }
  }
}
let z=start,b=0,a=0,path=[];while(b<B||a<A){let next=nextMoves(b,a,z).next();if(next.done)break;let v=next.value;path.push(v.edge);b=v.b;a=v.a;z=v.z;}
return {path:b===B&&a===A&&eq(norm(z),norm(goal))?path:null,maxb:b,maxa:a,visits:path.length,last:z};
}
function solve(){return [135,222,238,290].includes(Number(id))?solveGreedy():solveDFS();}
const SUPPORT="import Agent46AutoPump\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace BB6.Agent32Raw30ZeroRELF34\nopen BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto\n\ndef w (s : String) : List Bool := s.toList.map (· == '1')\n\ntheorem stepBlock (p : PartialMachine) (k : Nat) (z z' : PZ)\n    (h : traceRun p (List.replicate k Action.step) z = some ⟨z',0,k⟩) (n : Nat) :\n    run0 p k (z.eval n) = some (z'.eval n) := by\n  simpa only [Nat.zero_mul,Nat.zero_add] using traceRun_sound p (List.replicate k Action.step) h n\n\ntheorem sweepBlock (p : PartialMachine) (op : Action) (k : Nat) (z z' : PZ)\n    (h : action p op z = some ⟨z',k,0⟩) (n : Nat) :\n    run0 p (k*n) (z.eval n) = some (z'.eval n) := by\n  simpa only [Nat.add_zero] using action_sound p op h n\n\ntheorem reframe (p : PartialMachine) (z z' : PZ) (h : z.norm = z'.norm) (n : Nat) :\n    run0 p 0 (z.eval n) = some (z'.eval n) := by\n  have H := congrArg (fun x : PZ => x.eval n) h\n  rw [PZ.norm_sound,PZ.norm_sound] at H\n  exact congrArg some H\n\n";

function render(){
  const result=solve();if(!result.path)throw Error("no symbolic trace");
  let chunks=[],prev=start;
  for(const x of result.path){
    if(!eq(prev,x.f)){if(!eq(norm(prev),norm(x.f)))throw Error("bad frame");chunks.push({kind:"frame",f:prev,g:x.f})}
    if(x.kind==="step"&&chunks.at(-1)?.kind==="steps"&&chunks.at(-1).k<80&&eq(chunks.at(-1).g,x.f)){chunks.at(-1).k++;chunks.at(-1).g=x.g}
    else if(x.kind==="step")chunks.push({kind:"steps",f:x.f,g:x.g,k:1});
    else chunks.push(x);prev=x.g;
  }
  if(!eq(prev,goal)){if(!eq(norm(prev),norm(goal)))throw Error("bad endpoint");chunks.push({kind:"frame",f:prev,g:goal})}
  const w=s=>'['+Array.from(s,c=>c==='1'?'true':'false').join(',')+']';
  const word=a=>a.length===1?'(.lit '+w(a[0])+')':'(.periodic '+w(a[0])+' '+w(a[1])+' '+word(a.slice(2))+')';
  const pz=z=>' (⟨'+z[0]+','+word(z[1])+','+word(z[2])+'⟩ : PZ)';
  const z=c=>'(⟨'+c[0]+','+w(c[1])+','+w(c[2])+'⟩ : Z0)';
  let lines=["def table : PartialMachine := fun s => match s.1.val,s.2 with"];
  for(let i=0;i<12;i++){let a=t[i];if(a==="---")continue;lines.push("  | "+(i>>1)+","+(i%2===1?"true":"false")+" => some (some ⟨"+(a[0]==="1"?"true":"false")+","+(a[1]==="R"?"true":"false")+","+(a.charCodeAt(2)-65)+"⟩)")}
  lines.push("  | _,_ => none","def start : PZ :="+pz(start));
  let costs=[],hs=[];
  for(let i=0;i<chunks.length;i++){let x=chunks[i],f=pz(x.f),g=pz(x.g),h="h"+i;hs.push("("+h+" n)");
    if(x.kind==="steps"){costs.push(""+x.k);lines.push("theorem "+h+" (n : Nat) : run0 table "+x.k+" ("+f+".eval n) = some ("+g+".eval n) :=","  stepBlock table "+x.k+f+g+" (by decide) n")}
    else if(x.kind==="frame"){costs.push("0");lines.push("theorem "+h+" (n : Nat) : run0 table 0 ("+f+".eval n) = some ("+g+".eval n) :=","  reframe table"+f+g+" (by decide) n")}
    else{let op=x.side===1?'(.left '+w(x.p)+' '+w(x.op)+' '+w(x.I)+' '+w(x.O)+' '+word(x.tail)+' '+word(x.ot)+' '+x.k+')':'(.right '+w(x.op)+' '+w(x.p)+' '+w(x.I)+' '+w(x.O)+' '+word(x.ot)+' '+word(x.tail)+' '+x.k+')';costs.push(x.k+"*n");lines.push("theorem "+h+" (n : Nat) : run0 table ("+x.k+"*n) ("+f+".eval n) = some ("+g+".eval n) :=","  sweepBlock table "+op+" "+x.k+f+g+" (by decide) n")}
  }
  const join=a=>a.reduce((x,y)=>"(join0 "+x+" "+y+")");
  lines.push("theorem advance (n : Nat) : run0 table (@A@*n+@B@) (start.eval n) = some (start.eval (1+n)) := by","  rw [← PZ.grow_sound start 1 n]","  rw [show @A@*n+@B@="+costs.join("+")+" by omega]","  exact "+join(hs));
  if(spec.packed){
  const pack=s=>{let n=0n;for(let i=s.length-1;i>=0;i--)n=2n*n+BigInt(s[i]);return n.toString()};
  const pp=c=>' (⟨'+c[0]+','+pack(c[1])+','+pack(c[2])+'⟩ : P)';
  let c=[0,"",""],seeds=[];
  for(let i=0;i<spec.seed;){let begin=c,k=Math.min(250,spec.seed-i),name="seed"+seeds.length;for(let j=0;j<k;j++){c=step(c);if(!c)throw Error("seed hole")};lines.push("theorem "+name+" : runP table "+k+pp(begin)+" = some"+pp(c)+" := by decide");seeds.push(name);i+=k}
  if(!eq(c,ev(start,spec.entryExponent)))throw Error("bad packed seed");
  const joinP=a=>{if(a.length===1)return {e:a[0],n:a[0]===seeds.at(-1)?spec.seed-250*(seeds.length-1):250};let j=Math.floor(a.length/2),x=joinP(a.slice(0,j)),y=joinP(a.slice(j));return {n:x.n+y.n,e:"(@joinPAt table "+(x.n+y.n)+" "+x.n+" "+y.n+" _ _ _ (by decide) "+x.e+" "+y.e+")"}};
  lines.push("theorem first : runP table @SEED@ startP = some (encode0 (start.eval 19)) := by","  change runP table @SEED@ "+pp([0,"",""])+" = some"+pp(c),"  exact "+joinP(seeds).e,
    "theorem growth (k : Nat) : run0 table (@A@*k+@B@) (start.eval k) = some (start.eval (k+1)) := by",
    "  simpa only [Nat.add_comm 1 k] using advance k",
    "theorem growthP (k : Nat) : runP table (@A@*k+@B@) (encode0 (start.eval k)) = some (encode0 (start.eval (k+1))) := by",
    "  have h := encode0_run table (@A@*k+@B@) (start.eval k)",
    "  rw [growth k] at h",
    "  exact h.symm",
    "theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by",
    "  have arbitrary : ∀ k, ∃ t, k ≤ t ∧ runP table t startP = some (encode0 (start.eval (19+k))) := by",
    "    intro k",
    "    induction k with",
    "    | zero => exact ⟨@SEED@,by omega,first⟩",
    "    | succ k ih =>",
    "      obtain ⟨t,ht,hr⟩ := ih",
    "      exact ⟨t+(@A@*(19+k)+@B@),by omega,joinP hr (growthP (19+k))⟩",
    "  intro n",
    "  obtain ⟨t,ht,hr⟩ := arbitrary n",
    "  have hz : (zrun table t BB6Coverage.Agent31Pump.start).map encode = some (encode0 (start.eval (19+n))) :=",
    "    (encode_run table t BB6Coverage.Agent31Pump.start).trans hr",
    "  cases h : zrun table t BB6Coverage.Agent31Pump.start with",
    "  | none => simp [h] at hz",
    "  | some z =>",
    "    have H := zrun_sound table m hm t BB6Coverage.Agent31Pump.start z h",
    "    rw [start_embed] at H",
    "    rw [show t=n+(t-n) by omega,run_append] at H",
    "    cases he : run m n blank with",
    "    | none => change run m n (emptyAt 0) = none at he; simp [he] at H",
    "    | some c => rfl",
    "#print axioms never","end BB6.Agent32Raw30ZeroRELF34","");
  return "import PackedZipper\n"+SUPPORT+"\nopen BB6Coverage.Agent13PackedZipper BB6Coverage.Agent50Zipper\n\ntheorem joinPAt (p : PartialMachine) (N n k : Nat) (a b c : P) (h : N = n+k) (f : runP p n a = some b) (g : runP p k b = some c) : runP p N a = some c := by\n  rw [h]\n  exact @joinP p n k a b c f g\n\ndef encode0 (z : Z0) : P := ⟨z.q,pack z.l,pack z.r⟩\n\ntheorem encode0_run (p : PartialMachine) (n : Nat) (z : Z0) :\n    (run0 p n z).map encode0 = runP p n (encode0 z) := by\n  let x : Z := ⟨z.q,0,z.l,z.r⟩\n  have hp := run_project p n x\n  have h := encode_run p n x\n  change (run0 p n (project x)).map encode0 = runP p n (encode x)\n  rw [← hp]\n  cases hx : zrun p n x with\n  | none => simpa [hx,encode0,project,encode] using h\n  | some a => simpa [hx,encode0,project,encode] using h\n\n"+lines.join("\n");
  }
  let c=[0,"",""],seeds=[];
  for(let i=0;i<spec.seed;){let begin=c,k=Math.min(80,spec.seed-i),name="seed"+seeds.length;for(let j=0;j<k;j++){c=step(c);if(!c)throw Error("seed hole")};lines.push("theorem "+name+" : run0 table "+k+" "+z(begin)+" = some "+z(c)+" := by decide");seeds.push(name);i+=k}
  if(!eq(c,ev(start,0)))throw Error("bad seed");
  lines.push("theorem first : run0 table @SEED@ ⟨0,[],[]⟩ = some (start.eval 0) := by","  exact "+join(seeds),"theorem growth (k : Nat) : run0 table (@A@*k+@B@) (start.eval k) = some (start.eval (k+1)) := by","  simpa only [Nat.add_comm 1 k] using advance k","theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=","  never_of_growth table start.eval @SEED@ (fun k => @A@*k+@B@) first (by intro; omega) growth m hm","#print axioms never","end BB6.Agent32Raw30ZeroRELF34","");
  return SUPPORT+lines.join("\n");
}

return render().replaceAll('@A@',String(A)).replaceAll('@B@',String(B)).replaceAll('@SEED@',String(spec.seed)).replaceAll('Agent32Raw30ZeroRELF34','Agent32Raw30ZeroRELD'+id);
}
if(typeof require!=="undefined"&&require.main===module)require("fs").writeFileSync(process.argv[2],generate(process.argv[3]));
