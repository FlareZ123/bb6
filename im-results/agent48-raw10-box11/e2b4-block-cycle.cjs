"use strict";
// Exact symbolic proof generator; no finite parameter sampling.
function derive(){
 const tabs={true:[8,16,11,4,17,13,11,18,2,22,13,25],false:[8,16,11,4,17,13,11,18,2,22,5,25]};
 const X="01111111", W=n=>"0"+"1".repeat(n), D=n=>"00"+"1".repeat(n), B=W(3)+X, C=W(11)+X, M=W(1)+D(5)+W(5)+X, P="0111111";
 const lit=s=>({s}), rep=(s,n)=>({s,n}), assert=(b,m)=>{if(!b)throw Error(m)};
 function norm(a){let b=[];for(let x of a){if(!x.s)continue;if(!x.n&&b.length&&!b.at(-1).n)b[b.length-1]={s:b.at(-1).s+x.s};else b.push(x)}return b}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function moveBefore(a,j){const {s:I,n}=a[j],w=a[j-1].s,b=w.at(-1),Q=I.slice(0,-1),pre=norm([...a.slice(0,j-1),lit(w.slice(0,-1))]),suf=a.slice(j+1);
 return {to:norm([...pre,rep(b+Q,n),lit(b),...suf]),pre,suf,Q,b,n,reverse:false}}
 function expose(a){assert(a[0]?.n&&a[1]&&!a[1].n&&a[0].s[0]===a[1].s[0],"cannot expose symbolic head");let {s:I,n}=a[0],b=I[0],Q=I.slice(1),suf=norm([lit(a[1].s.slice(1)),...a.slice(2)]);
 return {to:norm([lit(b),rep(Q+b,n),...suf]),pre:[],suf,Q,b,n,reverse:true}}
 function canon(a){let steps=[];a=norm(a);while(true){let j=a.findIndex((x,i)=>x.n&&i>0&&!a[i-1].n&&a[i-1].s.at(-1)===x.s.at(-1));if(j<0)break;let t=moveBefore(a,j);steps.push({...t,from:a});a=t.to}return {a,steps}}
 function head(a){if(!a.length)return "0";assert(!a[0].n,"symbolic head");return a[0].s[0]}
 function tail(a){if(!a.length)return [];assert(!a[0].n,"symbolic tail");return norm([{s:a[0].s.slice(1)},...a.slice(1)])}
 function prepend(s,a){return norm([{s},...a])}
 function prim(st,tab){let [q,l,r]=st,v=tab[2*q+Number(head(l))]-1;assert(v>=0&&v<24,"hole");let w=""+(v>>1&1);q=v>>2;return v&1?[q,prepend(head(r)+w,tail(l)),tail(r)]:[q,tail(l),prepend(w,r)]}
 function local(st,tab){let [q,l,r]=st;assert(/^[01]$/.test(l[0]||"0"),"opaque left");let v=tab[2*q+Number(l[0]||0)]-1;assert(v>=0&&v<24,"hole");let w=""+(v>>1&1);q=v>>2;if(v&1){assert(/^[01]$/.test(r[0]||"0"),"opaque right");return [q,(r[0]||"0")+w+l.slice(1),r.slice(1)]}return [q,l.slice(1),w+r]}
 const cache=new Map();
 function one(q,lp,rp,I,dir,alt){let key=JSON.stringify([q,lp,rp,I,dir,alt]);if(cache.has(key))return cache.get(key);let st=[q,lp+(dir==="L"?I:"")+"x",rp+(dir==="R"?I:"")+"y"];for(let t=1;t<=300;t++){try{st=local(st,tabs[alt])}catch{break}let [s,l,r]=st;if(s!==q)continue;let O=null;if(dir==="L"&&l===lp+"x"&&r.startsWith(rp)&&r.endsWith("y")&&!r.slice(0,-1).includes("y"))O=r.slice(rp.length,-1);if(dir==="R"&&r===rp+"y"&&l.startsWith(lp)&&l.endsWith("x")&&!l.slice(0,-1).includes("x"))O=l.slice(lp.length,-1);if(O===null)continue;let ans={q,lp,rp,I,O,t,dir};cache.set(key,ans);return ans}cache.set(key,null);return null}
 function front(a){return a[0]&&!a[0].n?a[0].s:""}
 function find(st,alt){let [q,l,r]=st;for(let dir of ["L","R"]){let a=dir==="L"?l:r,b=dir==="L"?r:l,ap=front(a),bp=front(b),i=ap?1:0;if(a[i]?.n===undefined||ap.length>32)continue;for(let j=0;j<=Math.min(32,bp.length);j++){let z=one(q,dir==="L"?ap:bp.slice(0,j),dir==="L"?bp.slice(0,j):ap,a[i].s,dir,alt);if(z){let n=a[i].n, L=dir==="L"?a.slice(i+1):norm([lit(bp.slice(j)),...b.slice(bp?1:0)]),R=dir==="L"?norm([lit(bp.slice(j)),...b.slice(bp?1:0)]):a.slice(i+1);let aa=norm([lit(ap),...a.slice(i+1)]),bb=norm([lit(bp.slice(0,j)),rep(z.O,n),lit(bp.slice(j)),...b.slice(bp?1:0)]);return {z:{...z,n,L,R},st:dir==="L"?[q,aa,bb]:[q,bb,aa]}}}}}
 function cfg(a){return [0,norm([lit(P),...a,lit("0")]),[]]}
 function same(a,b){return a[0]===b[0]&&[1,2].every(i=>eq(canon(a[i]).a,canon(b[i]).a))}
 const specs=[
 ["r1",[rep(X,"p"),lit(W(5)+X+X)],[rep(X,"p"),lit(X+W(3)+X+X)],"S p","T1 (p+1)",[rep(X,"p"),lit(W(5)+X+X)],[lit(X),rep(X,"p"),lit(W(3)+X+X)],"48*p+98",[98,48]],
 ["r2",[rep(X,"p"),lit(W(3)+X+X)],[rep(X,"p"),lit(W(1)+D(7)+X+W(5))],"T1 p","T2 p",null,null,"96*p+172",[172,96]],
 ["r3",[rep(X,"p"),lit(W(1)+D(7)+X+W(5))],[rep(X,"p"),lit(W(1)+D(5)+X+W(1)+D(1)+D(7))],"T2 p","T3 p",null,null,"96*p+186",[186,96]],
 ["r4",[rep(X,"p"),lit(X+W(1)+D(5)+X+W(1)+D(1)+D(7))],[rep(X,"p"),lit(M+C)],"T3 (p+1)","G p 0",[lit(X),rep(X,"p"),lit(W(1)+D(5)+X+W(1)+D(1)+D(7))],null,"96*p+210",[210,96]],
 ["r5",[rep(X,"p"),lit(X+M),rep(B,"k"),lit(C)],[rep(X,"p"),lit(M+B),rep(B,"k"),lit(C)],"G (p+1) k","G p (k+1)",[lit(X),rep(X,"p"),lit(M),rep(B,"k"),lit(C)],null,"96*p+190",[190,96]],
 ["r6",[lit(M),rep(B,"k"),lit(C)],[lit(W(5)+X+B),rep(B,"k"),lit(C)],"G 0 k","H (k+1)",null,null,"139",[139,0]],
 ["r7",[lit(W(5)+X),rep(B,"k"),lit(C)],[lit(X+B),rep(B,"k"),lit(C)],"H k","Q 1 (k+1)",null,null,"98",[98,0]],
 ["r8",[rep(X,"p"),lit(X+B),rep(B,"k"),lit(B+C)],[rep(X,"p"),lit(X+X+X),rep(B,"k"),lit(B+C)],"Q (p+1) (k+2)","Q (p+3) (k+1)",[lit(X),rep(X,"p"),lit(B+B),rep(B,"k"),lit(C)],[lit(X+X+X),rep(X,"p"),lit(B),rep(B,"k"),lit(C)],"96*p+394",[394,96]],
 ["r9",[rep(X,"p"),lit(X+B+C)],[rep(X,"p"),lit(X+X+X+W(5)+X+X)],"Q (p+1) 1","S (p+3)",[lit(X),rep(X,"p"),lit(B+C)],[lit(X+X+X),rep(X,"p"),lit(W(5)+X+X)],"96*p+496",[496,96]]
 ];
 const bool=b=>b==="1"?"true":"false", ls=s=>"["+Array.from(s,bool).join(",")+"]";
 const word=a=>a.length?a.map(x=>x.n?"rep "+ls(x.s)+" "+x.n:ls(x.s)).join(" ++ "):"[]";
 const par=a=>"("+word(a)+")", z=st=>"⟨"+st[0]+", "+word(st[1])+", "+word(st[2])+"⟩";
 let out=`import SweepPumping
import Box11BranchCore

namespace BB6.Agent48E2B4BlockCycle
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent49Box6 BB6.Agent48Box11Branch
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

def table (alt : Bool) : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,3⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨false,false,if alt then 3 else 1⟩)
  | _,_ => none

abbrev X : List Bool := ${ls(X)}
abbrev Bword : List Bool := ${ls(B)}
abbrev Cword : List Bool := ${ls(C+"0")}
abbrev Mword : List Bool := ${ls(M)}
def base (w : List Bool) : Z0 := ⟨0,${ls(P)} ++ w,[]⟩
def S (p : Nat) : Z0 := base (rep X p ++ ${ls(W(5)+X+X+"0")})
def T1 (p : Nat) : Z0 := base (rep X p ++ ${ls(W(3)+X+X+"0")})
def T2 (p : Nat) : Z0 := base (rep X p ++ ${ls(W(1)+D(7)+X+W(5)+"0")})
def T3 (p : Nat) : Z0 := base (rep X p ++ ${ls(W(1)+D(5)+X+W(1)+D(1)+D(7)+"0")})
def G (p k : Nat) : Z0 := base (rep X p ++ Mword ++ rep Bword k ++ Cword)
def H (k : Nat) : Z0 := base (${ls(W(5)+X)} ++ rep Bword k ++ Cword)
def Q (p k : Nat) : Z0 := base (rep X p ++ rep Bword k ++ Cword)
`;
 let report=[];
 for(let [name,a,b,fromName,toName,desiredA,desiredB,cost,expected] of specs){
   out+=`\n/-- Exact arbitrary-length block rewrite. -/\ntheorem ${name} (alt : Bool) (p k : Nat) :\n    run0 (table alt) (${cost}) (${fromName}) = some (${toName}) := by\n  cases alt with\n`;
   for(let alt of ["false","true"]){
   let st=cfg(desiredA??a),target=cfg(desiredB??b),working=cfg(a),events=[],t=0,blockStart=st;
   function flush(){if(t){events.push({type:"local",t,from:blockStart,to:st});t=0}blockStart=st}
   function rotateEvent(side,info){flush();let before=st;st=st.slice();st[side]=info.to;events.push({...info,type:"rotate",t:0,from:before,to:st,side});blockStart=st}
   function equivalentTo(goal){assert(same(st,goal),"not algebraically equal");for(let side of [1,2]){if(eq(st[side],goal[side]))continue;let c=canon(st[side]),d=canon(goal[side]);let cw=[st[side],...c.steps.map(x=>x.to)],dw=[goal[side],...d.steps.map(x=>x.to)],best=[c.steps.length,d.steps.length];for(let i=0;i<cw.length;i++)for(let j=0;j<dw.length;j++)if(i+j<best[0]+best[1]&&eq(cw[i],dw[j]))best=[i,j];for(let info of c.steps.slice(0,best[0]))rotateEvent(side,info);for(let info of d.steps.slice(0,best[1]).reverse())rotateEvent(side,{...info,to:info.from,reverse:!info.reverse});assert(eq(st[side],goal[side]),"rotation reconstruction")}}
   equivalentTo(working);
   for(let i=0;i<2000;i++){
      if(i&&same(st,target)){flush();equivalentTo(target);break}
      let x=find(st,alt);if(x){flush();events.push({type:"sweep",from:st,to:x.st,...x.z});st=x.st;blockStart=st;continue}
      if(st[1][0]?.n)rotateEvent(1,expose(st[1]));
      let v=tabs[alt][2*st[0]+Number(head(st[1]))]-1;
      if(v&1&&st[2][0]?.n)rotateEvent(2,expose(st[2]));
      st=prim(st,tabs[alt]);t++;
      if(i===1999)throw Error(name+" limit")
   }
   assert(eq(st,target),name+" wrong output");
   let fixed=0,mult={p:0,k:0};
   for(let e of events){if(e.type==="sweep")mult[e.n]+=e.t;else fixed+=e.t}
   assert(fixed===expected[0]&&mult.p===expected[1]&&mult.k===0,name+" "+alt+" cost mismatch "+JSON.stringify({fixed,mult}));
   report.push({name,alt,fromName,toName,fixed,mult,events:events.length,sweeps:events.filter(e=>e.type==="sweep").map(({q,lp,rp,I,O,t,dir,n})=>({q,lp,rp,I,O,t,dir,n}))});
   out+=`  | ${alt} =>\n`;
   let times=[];
   for(let [i,e] of events.entries()){
      let dt=e.type==="sweep"?`${e.t}*${e.n}`:""+e.t;times.push(dt);
      out+=`    have h${i} : run0 (table ${alt}) (${dt}) ${z(e.from)} = some ${z(e.to)} := by\n`;
      if(e.type==="local")out+="      rfl\n";
      else if(e.type==="rotate"){
         let side=e.side,from=word(e.from[side]),to=word(e.to[side]);
         let expr=`(moveCut ${par(e.pre)} ${par(e.suf)} ${ls(e.Q)} ${bool(e.b)} ${e.n})`+(e.reverse?".symm":"");
         out+=`      have he : ${from} = ${to} := by\n        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using ${expr}\n      simp only [run0,he]\n`;
      }else{
         let fn=e.dir==="L"?"sweepL":"sweepR";
         out+=`      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using\n        (${fn} (table ${alt}) ${e.q} ${ls(e.lp)} ${ls(e.rp)} ${ls(e.I)} ${ls(e.O)} ${e.t}\n          (by intro L R; rfl) ${e.n} ${par(e.L)} ${par(e.R)})\n`;
      }
   }
   for(let i=1;i<events.length;i++)out+=`    have j${i} := join0 ${i===1?"h0":"j"+(i-1)} h${i}\n`;
   let sum=times.join("+"),last=events.length===1?"h0":"j"+(events.length-1);
   out+=`    simpa only [show ${sum} = ${cost} by omega,S,T1,T2,T3,G,H,Q,base,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using ${last}\n`;
   }
 }
 for(let alt of ["false","true"]){let s=[0,"",""];for(let i=0;i<2116;i++)s=local(s,tabs[alt]);assert(eq(s,[0,P+X.repeat(4)+W(5)+X+X+"0",""]),"seed mismatch")}
 out+=`
def Reach (alt : Bool) (a b : Z0) : Prop := ∃ t, run0 (table alt) t a = some b
theorem refl (alt : Bool) (a : Z0) : Reach alt a a := ⟨0,rfl⟩
theorem reachJoin {alt : Bool} {a b c : Z0} (h : Reach alt a b) (g : Reach alt b c) :
    Reach alt a c := by
  obtain ⟨n,hn⟩ := h; obtain ⟨k,hk⟩ := g
  exact ⟨n+k,join0 hn hk⟩

theorem drain (alt : Bool) (p k : Nat) : Reach alt (G p k) (G 0 (k+p)) := by
  induction p generalizing k with
  | zero => simpa only [Nat.add_zero] using refl alt (G 0 k)
  | succ p ih =>
    have h : Reach alt (G (p+1) k) (G p (k+1)) := ⟨_,r5 alt p k⟩
    have j := reachJoin h (ih (k+1))
    simpa only [show k+1+p=k+(p+1) by omega] using j

theorem build (alt : Bool) (p k : Nat) :
    Reach alt (Q (p+1) (k+1)) (Q (p+1+2*k) 1) := by
  induction k generalizing p with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using refl alt (Q (p+1) 1)
  | succ k ih =>
    have h : Reach alt (Q (p+1) (k+2)) (Q (p+3) (k+1)) := ⟨_,r8 alt p k⟩
    have g := ih (p+2)
    have g' : Reach alt (Q (p+3) (k+1)) (Q (p+1+2*(k+1)) 1) := by
      simpa only [show p+2+1=p+3 by omega,show p+2+1+2*k=p+1+2*(k+1) by omega] using g
    exact reachJoin h g'

theorem grow (alt : Bool) (p : Nat) :
    ∃ t, 0<t ∧ run0 (table alt) t (S p) = some (S (2*p+5)) := by
  have h2 : Reach alt (T1 (p+1)) (T2 (p+1)) := ⟨_,r2 alt (p+1) 0⟩
  have h3 : Reach alt (T2 (p+1)) (T3 (p+1)) := ⟨_,r3 alt (p+1) 0⟩
  have h4 : Reach alt (T3 (p+1)) (G p 0) := ⟨_,r4 alt p 0⟩
  have h5 : Reach alt (G p 0) (G 0 p) := by simpa only [Nat.zero_add] using drain alt p 0
  have h6 : Reach alt (G 0 p) (H (p+1)) := ⟨_,r6 alt 0 p⟩
  have h7 : Reach alt (H (p+1)) (Q 1 (p+2)) := ⟨_,r7 alt 0 (p+1)⟩
  have h8 : Reach alt (Q 1 (p+2)) (Q (2*p+3) 1) := by
    simpa only [show 0+1=1 by rfl,show 0+1+2*(p+1)=2*p+3 by omega] using build alt 0 (p+1)
  have h9 : Reach alt (Q (2*p+3) 1) (S (2*p+5)) := by
    exact ⟨_,r9 alt (2*p+2) 0⟩
  obtain ⟨t,ht⟩ := reachJoin (reachJoin (reachJoin (reachJoin (reachJoin (reachJoin (reachJoin h2 h3) h4) h5) h6) h7) h8) h9
  exact ⟨48*p+98+t,by omega,join0 (r1 alt p 0) ht⟩

theorem seed (alt : Bool) : run0 (table alt) 2116 ⟨0,[],[]⟩ = some (S 4) := by
  cases alt <;> rfl

theorem table_eq (alt : Bool) : table alt = fromCodes #[8,16,11,4,17,13,11,18,2,22,if alt then 13 else 5,25] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> cases alt <;> rfl

theorem never (alt : Bool) (m : Machine)
    (hm : compatible (fromCodes #[8,16,11,4,17,13,11,18,2,22,if alt then 13 else 5,25]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  have arbitrary : ∀ k, ∃ t p, k ≤ t ∧ run0 (table alt) t ⟨0,[],[]⟩ = some (S p) := by
    intro k
    induction k with
    | zero => exact ⟨2116,4,by omega,seed alt⟩
    | succ k ih =>
      obtain ⟨t,p,ht,hr⟩ := ih
      obtain ⟨w,hw,hn⟩ := grow alt p
      exact ⟨t+w,2*p+5,by omega,join0 hr hn⟩
  intro n
  obtain ⟨t,p,ht,hr⟩ := arbitrary n
  have hz : (zrun (table alt) t start).map project = some (S p) :=
    (run_project (table alt) t start).trans hr
  cases h : zrun (table alt) t start with
  | none => simp [h] at hz
  | some z =>
    have hrun := zrun_sound (table alt) m hm t start z h
    rw [start_embed] at hrun
    rw [show t=n+(t-n) by omega,run_append] at hrun
    change (run m n BB6Coverage.blank).bind (run m (t-n)) = some (embed z) at hrun
    cases he : run m n BB6Coverage.blank with
    | none => rw [he] at hrun; contradiction
    | some c => rfl

#print axioms grow
#print axioms never
end BB6.Agent48E2B4BlockCycle
`;
 return {out,report};
}
const {out,report}=derive();
if(require.main===module){require('fs').writeFileSync('E2B4BlockCycle.lean',out);console.log(JSON.stringify(report,null,2));}
module.exports={derive};
