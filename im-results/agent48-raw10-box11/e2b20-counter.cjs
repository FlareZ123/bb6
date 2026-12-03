"use strict";
// Exact symbolic proof generator; arbitrary bit-list tails and arbitrary repetition counts.
function derive(){
 const tabs={a:[8,10,11,20,17,13,11,8,2,22,4,25],b:[8,10,11,20,17,13,11,16,2,22,4,25],c:[8,10,11,20,17,13,11,17,2,22,4,25]};
 const lit=s=>({s}), rep=(s,n)=>({s,n}), assert=(b,m)=>{if(!b)throw Error(m)};
 function norm(a){let b=[];for(let x of a){if(!x.s)continue;if(!x.n&&b.length&&!b.at(-1).n)b[b.length-1]={s:b.at(-1).s+x.s};else b.push(x)}return b}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function moveBefore(a,j){const {s:I,n}=a[j],w=a[j-1].s,b=w.at(-1),Q=I.slice(0,-1),pre=norm([...a.slice(0,j-1),lit(w.slice(0,-1))]),suf=a.slice(j+1);
 return {to:norm([...pre,rep(b+Q,n),lit(b),...suf]),pre,suf,Q,b,n,reverse:false}}
 function expose(a){assert(a[0]?.n&&a[1]&&!a[1].n&&a[0].s[0]===a[1].s[0],"cannot expose symbolic head");let {s:I,n}=a[0],b=I[0],Q=I.slice(1),suf=norm([lit(a[1].s.slice(1)),...a.slice(2)]);
 return {to:norm([lit(b),rep(Q+b,n),...suf]),pre:[],suf,Q,b,n,reverse:true}}
 function canon(a){let steps=[];a=norm(a);while(true){let j=a.findIndex((x,i)=>x.n&&i>0&&!a[i-1].n&&a[i-1].s.at(-1)===x.s.at(-1));if(j<0)break;let t=moveBefore(a,j);steps.push({...t,from:a});a=t.to}return {a,steps}}
 function head(a){if(!a.length)return "0";assert(!a[0].n&&/^[01]/.test(a[0].s),"symbolic head");return a[0].s[0]}
 function tail(a){if(!a.length)return [];assert(!a[0].n,"symbolic tail");return norm([{s:a[0].s.slice(1)},...a.slice(1)])}
 function prepend(s,a){return norm([{s},...a])}
 function prim(st,tab){let [q,l,r]=st,v=tab[2*q+Number(head(l))]-1;assert(v>=0&&v<24,"hole");let w=""+(v>>1&1);q=v>>2;return v&1?[q,prepend(head(r)+w,tail(l)),tail(r)]:[q,tail(l),prepend(w,r)]}
 function local(st,tab){let [q,l,r]=st;assert(/^[01]$/.test(l[0]||"0"),"opaque left");let v=tab[2*q+Number(l[0]||0)]-1;assert(v>=0&&v<24,"hole");let w=""+(v>>1&1);q=v>>2;if(v&1){assert(/^[01]$/.test(r[0]||"0"),"opaque right");return [q,(r[0]||"0")+w+l.slice(1),r.slice(1)]}return [q,l.slice(1),w+r]}
 const cache=new Map();
 function one(q,lp,rp,I,dir,alt){let key=JSON.stringify([q,lp,rp,I,dir,alt]);if(cache.has(key))return cache.get(key);let st=[q,lp+(dir==="L"?I:"")+"x",rp+(dir==="R"?I:"")+"y"];for(let t=1;t<=300;t++){try{st=local(st,tabs[alt])}catch{break}let [s,l,r]=st;if(s!==q)continue;let O=null;if(dir==="L"&&l===lp+"x"&&r.startsWith(rp)&&r.endsWith("y")&&!r.slice(0,-1).includes("y"))O=r.slice(rp.length,-1);if(dir==="R"&&r===rp+"y"&&l.startsWith(lp)&&l.endsWith("x")&&!l.slice(0,-1).includes("x"))O=l.slice(lp.length,-1);if(O===null)continue;let ans={q,lp,rp,I,O,t,dir};cache.set(key,ans);return ans}cache.set(key,null);return null}
 function front(a){return a[0]&&!a[0].n?a[0].s:""}
 function find(st,alt,want){let [q,l,r]=st;for(let dir of ["L","R"]){let a=dir==="L"?l:r,b=dir==="L"?r:l,ap=front(a),bp=front(b),i=ap?1:0;if(a[i]?.n===undefined||ap.length>32)continue;for(let j=0;j<=Math.min(32,bp.length)&&!bp.slice(0,j).includes("x");j++){let z=one(q,dir==="L"?ap:bp.slice(0,j),dir==="L"?bp.slice(0,j):ap,a[i].s,dir,alt);if(z&&(!want||["q","lp","rp","I","O","dir"].every(k=>z[k]===want[k])&&a[i].n===want.n)){let n=a[i].n, L=dir==="L"?a.slice(i+1):norm([lit(bp.slice(j)),...b.slice(bp?1:0)]),R=dir==="L"?norm([lit(bp.slice(j)),...b.slice(bp?1:0)]):a.slice(i+1);let aa=norm([lit(ap),...a.slice(i+1)]),bb=norm([lit(bp.slice(0,j)),rep(z.O,n),lit(bp.slice(j)),...b.slice(bp?1:0)]);return {z:{...z,n,L,R},st:dir==="L"?[q,aa,bb]:[q,bb,aa]}}}}}
 function cfg(a){return [0,norm([lit(P),...a,lit("0")]),[]]}
 function same(a,b){return a[0]===b[0]&&[1,2].every(i=>eq(canon(a[i]).a,canon(b[i]).a))}

 const P="11010",Q="10110",Z="1010",O="0110",T=lit("x"),pp=rep(P,"p"),qp=rep(Q,"p"),qk=rep(Q,"k"),zh=rep(Z,"h"),oh=rep(O,"h");
 const C=(p,w)=>[0,norm([lit("0011010"),...p,lit("10"),...w]),[]];
 const K=(p,k,w)=>[0,norm([lit("0010110"),...p,lit(Z),...w]),norm([lit("0"),...k,lit("1")])];
 const H=(p,w)=>[0,norm([lit("001010"),...w]),norm([lit("0"),...p,lit("1")])];
 const G=(p,w)=>[0,norm([lit("010110"),...p,...w]),[]],J=(p,w)=>[0,norm([lit("0010110"),...p,...w]),[]];
 const specs=[
 ["decrement",C([pp],[zh,lit(O),T]),C([lit(P),pp],[oh,lit(Z),T]),"C p (rep Z h ++ O ++ T)","C (p+1) (rep O h ++ Z ++ T)",[59,28,10],[63,32,10]],
 ["overflowInit",C([pp],[zh]),H([qp],[lit(O),oh]),"C p (rep Z h)","H p (rep O (h+1))",[33,7,10],[35,9,10]],
 ["overflowFirst",H([lit(Q),qk],[lit(O),oh]),K([],[qk],[lit(Z),oh]),"H (k+1) (rep O (h+1))","K 0 k (Z ++ rep O h)",[47,0,0],[49,0,0]],
 ["Kstep",K([qp],[lit(Q),qk],[zh,lit(O),T]),K([lit(Q),qp],[qk],[oh,lit(Z),T]),"K p (k+1) (rep Z h ++ O ++ T)","K (p+1) k (rep O h ++ Z ++ T)",[75,28,10],[81,32,10]],
 ["Kend",K([qp],[],[zh,lit(O),T]),G([lit(Q),qp],[lit(O),oh,lit(Z),T]),"K p 0 (rep Z h ++ O ++ T)","G (p+1) (O ++ rep O h ++ Z ++ T)",[38,14,10],[40,16,10]],
 ["postG",G([qp],[lit(O),zh,lit(O)]),J([qp],[oh,lit(O),lit(Z)]),"G p (O ++ rep Z h ++ O)","J p (rep O (h+1) ++ Z)",[55,28,10],[61,32,10]],
 ["postJ",J([qp],[oh,lit(O),lit(Z)]),C([lit(P),pp],[oh,lit(Z)]),"J p (rep O (h+1) ++ Z)","C (p+1) (rep O h ++ Z)",[27,14,0],[29,16,0]]];
 const bool=b=>b==="1"?"true":"false";
 const ls=s=>{assert(/^[01]*$/.test(s),"nonliteral "+s);return "["+Array.from(s,bool).join(",")+"]"};
 const literal=s=>s.endsWith("x")?(s.length===1?"T":ls(s.slice(0,-1))+" ++ T"):ls(s);
 const word=a=>a.length?a.map(x=>x.n?"rep "+ls(x.s)+" "+x.n:literal(x.s)).join(" ++ "):"[]";
 const par=a=>"("+word(a)+")", z=st=>"⟨"+st[0]+", "+word(st[1])+", "+word(st[2])+"⟩";
 let out=`import SweepPumping
import Box11BranchCore

namespace BB6.Agent48E2B20Counter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent49Box6 BB6.Agent48Box11Branch
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

inductive Variant where
  | a | b | c
  deriving DecidableEq

def codes (v : Variant) : Array Nat := #[8,10,11,20,17,13,11,match v with | .a => 8 | .b => 16 | .c => 17,2,22,4,25]

def table (v : Variant) : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => match v with
    | .a => some (some ⟨true,true,1⟩)
    | .b => some (some ⟨true,true,3⟩)
    | .c => some (some ⟨false,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none

abbrev P : List Bool := ${ls(P)}
abbrev Q : List Bool := ${ls(Q)}
abbrev Z : List Bool := ${ls(Z)}
abbrev O : List Bool := ${ls(O)}
def C (p : Nat) (w : List Bool) : Z0 := ⟨0,${ls("0011010")} ++ rep P p ++ [true,false] ++ w,[]⟩
def H (p : Nat) (w : List Bool) : Z0 := ⟨0,${ls("001010")} ++ w,[false] ++ rep Q p ++ [true]⟩
def K (p k : Nat) (w : List Bool) : Z0 := ⟨0,${ls("0010110")} ++ rep Q p ++ Z ++ w,[false] ++ rep Q k ++ [true]⟩
def G (p : Nat) (w : List Bool) : Z0 := ⟨0,${ls("010110")} ++ rep Q p ++ w,[]⟩
def J (p : Nat) (w : List Bool) : Z0 := ⟨0,${ls("0010110")} ++ rep Q p ++ w,[]⟩
def Reach (v : Variant) (a b : Z0) : Prop := ∃ t, run0 (table v) t a = some b
def LiveReach (v : Variant) (a b : Z0) : Prop := ∃ t, 0<t ∧ run0 (table v) t a = some b

`;
 let report=[];
 for(let [name,a,b,fromName,toName,expectA,expectC] of specs){
   out+=`\n/-- Exact arbitrary-length block rewrite. -/\ntheorem ${name} (v : Variant) (p h k : Nat) (T : List Bool) : LiveReach v (${fromName}) (${toName}) := by\n  cases v with\n`;
   let want=[];
   for(let alt of ["a","b","c"]){
   let st=a,target=b,events=[],t=0,blockStart=st,sweeps=0;
   function flush(){if(t){events.push({type:"local",t,from:blockStart,to:st});t=0}blockStart=st}
   function rotateEvent(side,info){flush();let before=st;st=st.slice();st[side]=info.to;events.push({...info,type:"rotate",t:0,from:before,to:st,side});blockStart=st}
   function equivalentTo(goal){assert(same(st,goal),"not algebraically equal");for(let side of [1,2]){if(eq(st[side],goal[side]))continue;let c=canon(st[side]),d=canon(goal[side]);let cw=[st[side],...c.steps.map(x=>x.to)],dw=[goal[side],...d.steps.map(x=>x.to)],best=[c.steps.length,d.steps.length];for(let i=0;i<cw.length;i++)for(let j=0;j<dw.length;j++)if(i+j<best[0]+best[1]&&eq(cw[i],dw[j]))best=[i,j];for(let info of c.steps.slice(0,best[0]))rotateEvent(side,info);for(let info of d.steps.slice(0,best[1]).reverse())rotateEvent(side,{...info,to:info.from,reverse:!info.reverse});assert(eq(st[side],goal[side]),"rotation reconstruction")}}

   for(let i=0;i<2000;i++){
      if(i&&same(st,target)){flush();equivalentTo(target);break}
      let x=alt==="c"&&name==="Kstep"?(sweeps<want.length?find(st,alt,want[sweeps]):null):find(st,alt);
      if(x){if(alt==="a")want.push(x.z);sweeps++;flush();events.push({type:"sweep",from:st,to:x.st,...x.z});st=x.st;blockStart=st;continue}
      if(st[1][0]?.n)rotateEvent(1,expose(st[1]));
      let v=tabs[alt][2*st[0]+Number(head(st[1]))]-1;
      if(v&1&&st[2][0]?.n)rotateEvent(2,expose(st[2]));
      st=prim(st,tabs[alt]);t++;
      if(i===1999)throw Error(name+" limit")
   }
   assert(eq(st,target),name+" wrong output");
   let fixed=0,mult={p:0,k:0,h:0};
   for(let e of events){if(e.type==="sweep")mult[e.n]+=e.t;else fixed+=e.t}
   let expected=alt==="c"?expectC:expectA;
   assert(fixed===expected[0]&&mult.p===expected[1]&&mult.h===expected[2]&&mult.k===0,name+" "+alt+" cost mismatch "+JSON.stringify({fixed,mult}));
   report.push({name,alt,fixed,mult,events:events.length,sweeps:events.filter(e=>e.type==="sweep").map(({q,lp,rp,I,O,t,dir,n})=>({q,lp,rp,I,O,t,dir,n}))});
   out+=`  | ${alt} =>\n`;
   let times=[];
   for(let [i,e] of events.entries()){
      let dt=e.type==="sweep"?`${e.t}*${e.n}`:""+e.t;times.push(dt);
      out+=`    have h${i} : run0 (table .${alt}) (${dt}) ${z(e.from)} = some ${z(e.to)} := by\n`;
      if(e.type==="local")out+="      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl\n";
      else if(e.type==="rotate"){
         let side=e.side,from=word(e.from[side]),to=word(e.to[side]);
         let expr=`(moveCut ${par(e.pre)} ${par(e.suf)} ${ls(e.Q)} ${bool(e.b)} ${e.n})`+(e.reverse?".symm":"");
         out+=`      have he : ${from} = ${to} := by\n        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using ${expr}\n      simp only [run0,he]\n`;
      }else{
         let fn=e.dir==="L"?"sweepL":"sweepR";
         out+=`      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using\n        (${fn} (table .${alt}) ${e.q} ${ls(e.lp)} ${ls(e.rp)} ${ls(e.I)} ${ls(e.O)} ${e.t}\n          (by intro L R; rfl) ${e.n} ${par(e.L)} ${par(e.R)})\n`;
      }
   }
   for(let i=1;i<events.length;i++)out+=`    have j${i} := join0 ${i===1?"h0":"j"+(i-1)} h${i}\n`;
   let sum=times.join("+"),last=events.length===1?"h0":"j"+(events.length-1);
   out+=`    refine ⟨${sum},by omega,?_⟩\n    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using ${last}\n`;
   }
 }
 for(let alt of ["a","b","c"]){
  const n=alt==="c"?280:264; let st=[0,"",""];
  for(let i=0;i<n;i++)st=local(st,tabs[alt]);
  assert(eq(st,[0,"0011010"+P+"10"+O+Z,""]), "seed "+alt+" "+JSON.stringify(st));
 }
 out+=`
theorem seed (v : Variant) : LiveReach v ⟨0,[],[]⟩ (C 1 (O ++ Z)) := by
  cases v with
  | a => exact ⟨264,by decide,by rfl⟩
  | b => exact ⟨264,by decide,by rfl⟩
  | c => exact ⟨280,by decide,by rfl⟩

theorem table_eq (v : Variant) : table v = fromCodes (codes v) := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> cases v <;> rfl

#print axioms decrement
#print axioms overflowInit
#print axioms overflowFirst
#print axioms Kstep
#print axioms Kend
#print axioms postG
#print axioms postJ
#print axioms seed
#print axioms table_eq
end BB6.Agent48E2B20Counter
`;
 return {out,report};
}
const {out,report}=derive();
if(require.main===module){require('fs').writeFileSync('E2B20Counter.lean',out);console.log(JSON.stringify(report,null,2));}
module.exports={derive};
