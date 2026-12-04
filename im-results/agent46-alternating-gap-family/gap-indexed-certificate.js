"use strict";
// Untrusted certificate generator. Lean independently checks every edge,
// including the complete scanner semantics and both parity branches.
const ex=require("./inverse-exact-range.js");
const phase=["a","b","bzero","f","copy","inc"],pending=["first","empty","one","two"];
function pair(a,b){return b?[2,a-1]:[a+1]}
function ending(a){return a===1?[]:[2,a-2]}
function push(p,b){if(p===0)return [1,ending(b?3:2)];if(p===1)return [b?3:2,[]];return [1,pair(b?3:2,p===3)]}
function bits(p,B){let out=[];for(let i=B.length-1;i>=0;i--){let [r,w]=push(p,B[i]);p=r;out.push(...w)}return [p,out]}
function finish(p,a){return p===0?ending(a):p===1?null:pair(a,p===3)}
function exit(p,a,B,J,q=4){let [r,w]=bits(p,B),z=finish(r,a);return z===null?null:[q,1,[...w,...z,...J]]}
function move(q,p,B){let [r,w]=bits(p,B);return [q,r,w]}
function step(f,q,p,g){
 if(q===4)return [4,1,[g]];if(q===5)return [4,1,[g+3]];
 if(q===0){if(g===0)return exit(p,2,[],[]);if(g===1)return move(3,p,[]);if(g===2)return move(1,p,[0]);if(g===3)return move(0,p,[0,0]);return exit(p,1,[0,0],[g-4])}
 if(q===1){if(g===0)return move(2,p,[1]);if(g===1)return move(1,p,[0]);if(g===2)return move(0,p,[0,0]);return exit(p,1,[0,0],[g-3])}
 if(q===2)return g===0?move(0,p,[]):exit(p,1,[],[g-1]);
 if(g===0)return null;
 switch(f){
 case "0RA":return exit(p,1,[0],[g]);
 case "1RA":return exit(p,1,[0],[0,g-1]);
 case "0RE":return exit(p,2,[0],[g-1]);
 case "0RB":return exit(p,2,[],[g+1]);
 case "1LB":return g===1?exit(p,2,[],[],5):exit(p,2,[0],[g-1]);
 case "1LA":return g===1?move(0,p,[0,0]):exit(p,1,[0,0],[g-2]);
 default:throw Error(f)
 }}
function end(f,q,p){
 if(q===4||q===5)return [];
 let e=q===0||q===1?exit(p,1,[0,0],[]):q===2?exit(p,1,[],[]):f==="0RA"?exit(p,1,[0],[]):f==="1RA"?exit(p,1,[0],[0]):f==="0RE"||f==="1LB"?exit(p,2,[0],[]):f==="0RB"?exit(p,2,[],[]):exit(p,1,[0,0],[]);
 return e===null?null:e[2]
}
function read(D,s,w){for(const g of w)s=s===null||g>=D.tr[0].length?null:D.tr[s][g];return s}
function branch(D,p){let [r,w]=push(p,0);return [0,r,read(D,0,w)]}
function bStep(f,D,b,g){if(b===null)return null;let x=step(f,b[0],b[1],g);return x===null?null:[x[0],x[1],read(D,b[2],x[2])]}
function closed(f,D,b){if(b===null)return true;let w=end(f,b[0],b[1]);if(w===null)return true;let s=read(D,b[2],w);return s!==null&&D.acc[s]}
function graph(init,K,step,ok,limit=500000){let Q=[],M=new Map(),edges=[];let id=s=>{let k=JSON.stringify(s);if(!M.has(k)){if(Q.length>=limit)throw Error("product limit");M.set(k,Q.length);Q.push(s)}return M.get(k)};id(init);for(let i=0;i<Q.length;i++){if(!ok(Q[i]))throw Error("bad terminal "+JSON.stringify(Q[i]));edges.push(Array.from({length:K},(_,g)=>id(step(Q[i],g))))}return {Q,edges}}
function closure(f,D){let K=D.tr[0].length;return graph([0,branch(D,0),branch(D,1)],K,(s,g)=>[D.tr[s[0]][g],bStep(f,D,s[1],g),bStep(f,D,s[2],g)],s=>!D.acc[s[0]]||(closed(f,D,s[1])&&closed(f,D,s[2])))}
function rect(xs){let tr=[],acc=[],loops=[];const add=g=>{tr.push(Array.from({length:5},(_,k)=>k===g?tr.length+1:-1));acc.push(false)};add(2);add(0);for(let i=0;i<4;i++){const [n,ray]=xs[i];for(let j=0;j<n;j++)add(3);if(ray)loops.push(tr.length);add(i===3?2:4)}tr.push(Array(5).fill(-1));acc.push(true);for(let i of loops)tr[i][3]=i;let dead=tr.length;tr=tr.map(r=>r.map(j=>j<0?dead:j));tr.push(Array(5).fill(dead));acc.push(false);return {tr,acc}}
function disjoint(D,E){return graph([0,0],5,(s,g)=>[D.tr[s[0]][g],E.tr[s[1]][g]],s=>!(D.acc[s[0]]&&E.acc[s[1]]))}
const arr=a=>"#["+a.join(",")+"]",num=x=>String(x),fin=(x,n)=>"(Fin.ofNat "+n+" "+x+")",opt=(x,n)=>x===null?"none":"(some "+fin(x,n)+")";
function emitDFA(name,D){let n=D.tr.length,K=D.tr[0].length;return [
 "def "+name+"Tr : Array (Array Nat) := "+arr(D.tr.map(arr)),
 "def "+name+"Acc : Array Bool := "+arr(D.acc.map(String)),
 "def "+name+" : GapDFA "+n+" "+K+" := {start := 0, next := fun s g => Fin.ofNat "+n+" (("+name+"Tr.getD s.val #[]).getD g.val 0), accept := fun s => "+name+"Acc.getD s.val false}"
 ].join("\n")}
function bLit(b,n){return b===null?"none":"(some ⟨."+phase[b[0]]+",."+pending[b[1]]+","+opt(b[2],n)+"⟩)"}
function emitClosure(name,D,W){let n=D.tr.length,K=D.tr[0].length,m=W.Q.length;return [
 "def "+name+"States : Array (PairState "+n+") := "+arr(W.Q.map(s=>"⟨"+opt(s[0],n)+","+bLit(s[1],n)+","+bLit(s[2],n)+"⟩")),
 "def "+name+"Edges : Array (Array Nat) := "+arr(W.edges.map(arr)),
 "def "+name+" : IndexedWitness "+n+" "+K+" "+m+" := {states := fun i => "+name+"States.getD i.val ⟨none,none,none⟩, entry := 0, edge := fun i g => Fin.ofNat "+m+" (("+name+"Edges.getD i.val #[]).getD g.val 0)}"
 ].join("\n")}
function emitDisjoint(name,D,E,W){let n=D.tr.length,l=E.tr.length,m=W.Q.length;return [
 "def "+name+"States : Array (Fin "+n+" × Fin "+l+") := "+arr(W.Q.map(s=>"("+fin(s[0],n)+","+fin(s[1],l)+")")),
 "def "+name+"Edges : Array (Array Nat) := "+arr(W.edges.map(arr)),
 "def "+name+" : DisjointWitness "+n+" "+l+" 5 "+m+" := {states := fun i => "+name+"States.getD i.val (0,0), entry := 0, edge := fun i g => Fin.ofNat "+m+" (("+name+"Edges.getD i.val #[]).getD g.val 0)}"
 ].join("\n")}
function generate(f,d=5){
 let D=ex.range(ex.build(f),d),R=require("./depth-three-range-"+f+".json"),cells=R.targets.filter(t=>t.kind==="bounded"&&t.depth!==null&&t.depth<=d),E=cells.map(t=>rect(t.xs)).reduce(ex.union);
 let W=closure(f,D),U=disjoint(D,E),v={"0RA":".ra0","1RA":".ra1","0RE":".re0","1LA":".la1"}[f];
 let proofs=[];
 for(let i=0;i<cells.length;i++){
  const xs=cells[i].xs;
  if(xs.slice(0,3).some(x=>x[1])||!xs[3][1])continue;
  const [m,x,y,z]=xs.map(t=>t[0]),P=[2,0,...Array(m).fill(3),4,...Array(x).fill(3),4,...Array(y).fill(3),4,...Array(z).fill(3)],q=read(E,0,P);
  if(E.tr[q][3]!==q||!E.acc[E.tr[q][2]])continue;
  const pre="([2,0] ++ List.replicate "+m+" 3 ++ [4] ++ List.replicate "+x+" 3 ++ [4] ++ List.replicate "+y+" 3 ++ [4] ++ List.replicate "+z+" 3)";
  const word="("+pre+" ++ List.replicate k 3 ++ [2])",state="(some (Fin.ofNat "+E.tr.length+" "+q+"))";
  proofs.push("theorem targetCell"+i+" (k : Nat) : accepted T "+word+" = true := by\n  unfold accepted\n  rw [dRead_append]\n  rw [show dRead T (some T.start) "+pre+" = "+state+" by decide]\n  rw [dRead_append]\n  rw [dRead_replicate_loop T "+state+" 3 (by decide) k]\n  decide",
  "theorem excludedCell"+i+" (k : Nat) : ¬ LiveReach "+v+" [2,0,2] "+word+" := by\n  intro h\n  have he := rootExcluded _ h\n  rw [targetCell"+i+"] at he\n  contradiction",
  "theorem excludedIterate"+i+" (k j t : Nat) : iterate "+v+" j [2,0,2] ≠ .live t "+word+" := by\n  intro h\n  exact excludedCell"+i+" k (iterate_liveReach "+v+" j t _ _ h)");
 }
 let source=["import GapIndexed","namespace BB6Coverage.Agent46Gap","set_option maxRecDepth 1000000","set_option maxHeartbeats 0",emitDFA("R",D),emitDFA("T",E),emitClosure("W",D,W),emitDisjoint("U",D,E,U),"theorem closed : indexedOK "+v+" R W (terminalClosed "+v+" R) = true := by decide","theorem separated : disjointOK R T U = true := by decide","theorem rootAccepted : accepted R [2,0,2] = true := by decide","theorem rootExcluded (G : List Nat) (h : LiveReach "+v+" [2,0,2] G) : accepted T G = false := root_exclusion "+v+" R W T U closed rootAccepted separated G h","theorem dRead_replicate_loop (D : GapDFA n K) (q : Option (Fin n)) (g : Nat) (h : dNext D q g = q) (k : Nat) : dRead D q (List.replicate k g) = q := by\n  induction k with\n  | zero => rfl\n  | succ k ih => simp [List.replicate_succ,dRead,h,ih]",...proofs,"#print axioms rootExcluded","end BB6Coverage.Agent46Gap"].join("\n");
 return {source,stats:{f,d,cells:cells.length,explicitCells:proofs.length/3,rangeStates:D.tr.length,targetStates:E.tr.length,closureStates:W.Q.length,disjointStates:U.Q.length}}
}
module.exports={generate,closure,disjoint,rect};
if(require.main===module){let r=generate(process.argv[2]||"0RE",Number(process.argv[3]||5));console.error(JSON.stringify(r.stats));console.log(r.source)}
