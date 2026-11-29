// Reproduce the exact raw-zipper run-length action certificate.
// Usage: node gen24475.cjs > Raw56LE24475.lean
function norm(xs){let o=[];for(let [b,n] of xs){if(n<0n)throw Error("negative");if(!n)continue;if(o.length&&o.at(-1)[0]===b)o.at(-1)[1]+=n;else o.push([b,n]);}return o}

function drop(xs,n){let o=xs.map(x=>[...x]);while(n>0n&&o.length){let k=o[0][1];if(k>n){o[0][1]-=n;return o}n-=k;o.shift()}if(n!==0n)throw Error("drop beyond explicit word");return o}

function check(v,msg){if(!v)throw Error(msg)}

function eq(a,b){return a.length===b.length&&a.every((x,i)=>x[0]===b[i][0]&&x[1]===b[i][1])}

function step(l,r){check(!l.length||l[0][0]===0,"E0");let L=l.length?drop(l,1n):[], frame=l.length?L:null;
let a=L[0]?.[0]===1?L[0][1]:0n,P=drop(L,a),pop=l.length?[a,P]:null;
let z=r[0]?.[0]===0?r[0][1]:0n,g=z+1n, rr=drop(r,z);check(rr[0]?.[0]===1,"right one run");let n=rr[0][1],rest=rr.slice(1),h=rest.length?rest[0][1]:null;check(h===null||rest[0][0]===0,"gap");let A,lo,ro,c;
if(g===1n&&(h===null||h>=3n)&&(!l.length||l[0][1]>=2n)){
 if(!l.length&&h===null)return null;
 let q=h===null?l[0][1]-1n:h/3n;if(l.length&&q>l[0][1]-1n)q=l[0][1]-1n;
 if(q>0n){let lt=l.length?drop(l,q):[],rt=h===null?[]:drop(rest,3n*q);A=h===null?["repeatEnd",q,n,lt]:!l.length?["repeatRoot",q,n,rt]:["repeatFinite",q,n,lt,rt];lo=lt;ro=[[1,n+4n*q],...rt];c=q*(2n*n+7n)+4n*q*(q-1n);return [A,norm(lo),norm(ro),c];}
}
if(g>=4n){let R=drop(r,3n);A=["large",pop,R];lo=P;ro=[[0,a],[1,4n],...R];c=7n+a}
else if(g===3n){let R=drop(r,3n);A=["near3",frame,R];lo=[[0,2n],[1,1n],...L];ro=[[1,1n],...R];c=4n}
else if(g===2n){check(h===null||h>=4n,"g2 last");let R=h===null?null:drop(rest,4n);A=["two",frame,n-1n,R];lo=[[0,1n],[1,n],...L];ro=[[0,2n],[1,3n],...(R??[])];c=5n*n+6n}
else if(h===1n){check(rest[1]?.[0]===1&&rest[1][1]>=2n,"g1h1");let R=drop(rest,3n);A=["short1",frame,n,R];lo=[[0,n+1n],[1,1n],...L];ro=[[0,1n],[1,1n],...R];c=n+5n}
else if(h===2n){let R=drop(rest,3n);A=["short2",frame,n,R];lo=[[0,n+2n],[1,1n],...L];ro=[[1,1n],...R];c=n+4n}
else {let R=h===null?null:drop(rest,3n);A=["long1",pop,n,R];lo=P;ro=[[0,a],[1,n+4n],...(R??[])];c=2n*n+7n+a}
return [A,norm(lo),norm(ro),c]
}

function endpoints(A){let [tag,...args]=A;let frame=x=>x===null?[]:[[0,1n],...x],rest=x=>x??[],pop=x=>x===null?[]:[[0,1n],[1,x[0]],...x[1]],a=x=>x===null?0n:x[0],p=x=>x===null?[]:x[1],gap=(k,x)=>x===null?[]:[[0,k],...x];switch(tag){
case "large":{let [f,R]=args;return [[pop(f),[[0,3n],...R]],[p(f),[[0,a(f)],[1,4n],...R]]]}
case "near3":{let [f,R]=args;return [[frame(f),[[0,2n],[1,1n],...R]],[[[0,2n],[1,1n],...rest(f)],[[1,1n],...R]]]}
case "two":{let [f,n,R]=args;return [[frame(f),[[0,1n],[1,n+1n],...gap(4n,R)]],[[[0,1n],[1,n+1n],...rest(f)],[[0,2n],[1,3n],...rest(R)]]]}
case "long1":{let [f,n,R]=args;return [[pop(f),[[1,n],...gap(3n,R)]],[p(f),[[0,a(f)],[1,n+4n],...rest(R)]]]}
case "short1":{let [f,n,R]=args;return [[frame(f),[[1,n],[0,1n],[1,2n],...R]],[[[0,n+1n],[1,1n],...rest(f)],[[0,1n],[1,1n],...R]]]}
case "short2":{let [f,n,R]=args;return [[frame(f),[[1,n],[0,2n],[1,1n],...R]],[[[0,n+2n],[1,1n],...rest(f)],[[1,1n],...R]]]}
case "repeatFinite":{let [q,n,L,R]=args;return [[[[0,q],...L],[[1,n],[0,3n*q],...R]],[L,[[1,n+4n*q],...R]]]}
case "repeatRoot":{let [q,n,R]=args;return [[[],[[1,n],[0,3n*q],...R]],[[],[[1,n+4n*q],...R]]]}
case "repeatEnd":{let [q,n,L]=args;return [[[[0,q],...L],[[1,n]]],[L,[[1,n+4n*q]]]]}
default:throw Error("unknown action")}}

function leanRuns(xs){return "["+xs.map(([b,n])=>`(${b?"true":"false"},${n})`).join(",")+"]"}

function leanWords(l,r){return `(${leanRuns(l)},${leanRuns(r)})`}

function leanAct(A){let [tag,...args]=A;let fr=f=>f===null?"Frame.root":`(Frame.part ${leanRuns(f)})`,pop=f=>f===null?"Pop.root":`(Pop.part ${f[0]} ${leanRuns(f[1])})`,opt=f=>f===null?"none":`(some ${leanRuns(f)})`;
switch(tag){
case "large":return `.large ${pop(args[0])} ${leanRuns(args[1])}`;
case "near3":return `.near3 ${fr(args[0])} ${leanRuns(args[1])}`;
case "two":return `.two ${fr(args[0])} ${args[1]} ${opt(args[2])}`;
case "long1":return `.long1 ${pop(args[0])} ${args[1]} ${opt(args[2])}`;
case "short1":case "short2":return `.${tag} ${fr(args[0])} ${args[1]} ${leanRuns(args[2])}`;
case "repeatFinite":return `.repeatFinite ${args[0]} ${args[1]} ${leanRuns(args[2])} ${leanRuns(args[3])}`;
case "repeatRoot":case "repeatEnd":return `.${tag} ${args[0]} ${args[1]} ${leanRuns(args[2])}`;
default:throw Error(tag)}}

function generate(){
let l=[],r=[[0,1n],[1,3n]],t=7n,rows=[],counts={};
for(let i=0;i<10000;i++){let p=step(l,r);if(!p)break;let [A,L,R,c]=p, [before,after]=endpoints(A);
check(eq(norm(before[0]),l)&&eq(norm(before[1]),r),"before "+i);
check(eq(norm(after[0]),L)&&eq(norm(after[1]),R),"after "+i);
rows.push({A,l,r,L,R,c});counts[A[0]]=(counts[A[0]]??0)+1;[l,r,t]=[L,R,t+c]}
check(rows.length===552,"row count");check(!l.length&&eq(r,[[1,30806781121164149499n]]),"terminal");check(t===384233912164905203193501132799254202111n,"clock");
let code=`import Raw56LE24475Replay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56.LE24475
open BB6Coverage BB6Coverage.Agent31Pump

-- Untrusted discovery data; each chunk is checked by replaySound using rfl.
def c0 : Words := ${leanWords(rows[0].l,rows[0].r)}
`;let width=16,chunks=Math.ceil(rows.length/width);
for(let k=0;k<chunks;k++){let seg=rows.slice(k*width,(k+1)*width),last=seg.at(-1);code+=`def c${k+1} : Words := ${leanWords(last.L,last.R)}\ndef acts${k} : List Act := [\n  ${seg.map(x=>leanAct(x.A)).join(",\n  ")}\n]\ntheorem reach${k} : Reach (cfg c${k}) (cfg c${k+1}) :=\n  replaySound acts${k} c${k} c${k+1} rfl\n\n`;}
code+=`theorem rootReach : Reach ⟨0,[],[]⟩ (E [] (T 30806781121164149499)) := by\n  have h0 : Reach ⟨0,[],[]⟩ (cfg c0) := ofRun entry7\n`;
for(let k=0;k<chunks;k++)code+=`  have h${k+1} := reachTrans h${k} reach${k}\n`;
code+=`  have he : cfg c${chunks} = E [] (T 30806781121164149499) := by\n    change E [] (T 30806781121164149499 ++ []) = _\n    rw [List.append_nil]\n  rw [he] at h${chunks}\n  exact h${chunks}\n\ntheorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=\n  neverFromRoot 30806781121164149499 rootReach m hm\n\n#print axioms rootReach\n#print axioms never\nend BB6.Agent4Raw56.LE24475\n`;
return {code,counts,t:t.toString(),chunks,rows:rows.length};}
process.stdout.write(generate().code);
