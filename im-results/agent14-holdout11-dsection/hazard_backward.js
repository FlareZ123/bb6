/* Exact regular backward reachability from source-proved prepared
 * halting cones. Every accepted word is a sufficient halting condition;
 * rejection is inconclusive. This does not confuse parser failure with halt.
 */
function hazardDFA(A,W){
 const run=(n,g)=>"1".repeat(n)+"0".repeat(g),S=run(8,2),E=run(20,2),D=run(6,2),F=run(4,2),G=run(4,1);
 const g=Array.from({length:6},()=>[[],[],[]]),acc=[false,false,true,true,false,false];
 function node(){g.push([[],[],[]]);acc.push(false);return g.length-1}
 function path(u,v,w){for(let i=0;i<w.length;i++){let z=i===w.length-1?v:node();g[u][1+ +w[i]].push(z);u=z}}
 // Parametric hazard family B* E B* D A G 1 (0|1)*.
 path(0,0,S);path(0,1,E);path(1,1,S);path(1,2,D+F+G+"1");
 g[2][1].push(2);g[2][2].push(2);
 // Exact sharp witness or its arbitrary-tail cylinder.
 g[4][0].push(0,5);path(5,3,E+S+run(12,2)+run(12,2)+"1111");path(3,2,"00");
 // Direct augmented one-gap hazard and the C/B*/X scan cone.
 const h=node(),c=node();g[0][0].push(h);path(h,h,"111111");path(h,2,"1101");
 path(0,c,run(12,2));path(c,c,S);path(c,h,run(8,4));
 return W.determinize(g,acc,[4],A.minimize);
}
function shortest(d){
 let q=[d.start],map=new Map([[d.start,null]]);
 for(let i=0;i<q.length;i++){
   let v=q[i];if(d.accept[v]){let s="";while(map.get(v)!==null){let [p,c]=map.get(v);s=c+s;v=p}return s}
   for(let c=0;c<2;c++){let u=d.delta[v][c];if(!map.has(u)){map.set(u,[v,c]);q.push(u)}}
 }
 return null;
}
// Explicit ordinary-word portion of the first six backward levels.
function ordinaryUnsafe(A,W,O){
 const run=(n,g)=>"1".repeat(n)+"0".repeat(g),S=run(8,2),E=run(20,2),C=run(12,2),F=run(4,2);
 const g=[[[],[],[]]],acc=[false];
 function node(){g.push([[],[],[]]);acc.push(false);return g.length-1}
 function path(u,v,w){for(let i=0;i<w.length;i++){let z=i===w.length-1?v:node();g[u][1+ +w[i]].push(z);u=z}}
 const end=node(),tail=node();acc[end]=acc[tail]=true;g[tail][1].push(tail);g[tail][2].push(tail);path(end,tail,"00");
 for(const w of [E+S+C+C+"1111",F+C+S+C+C+"1111"])path(0,end,w);
 return A.intersection(W.determinize(g,acc,[0],A.minimize),O.ordinary());
}
function backward(A,W,O,B,depth=6){
 const t=A.expand(A.transducer()),H=hazardDFA(A,W);let U=H,rows=[],explicit=ordinaryUnsafe(A,W,O);
 for(let i=0;i<=depth;i++){
   const o=A.intersection(U,O.ordinary()),w=shortest(o);
   if(i>=1&&i<=6&&(A.counterexample(o,explicit)!==null||A.counterexample(explicit,o)!==null))throw Error("ordinary cylinder equality failed "+i);
   rows.push({depth:i,states:U.delta.length,seedInUnsafe:A.accepts(U,"1111"),ordinaryIntersection:o.delta.length,shortestOrdinary:w,shortestRuns:w===null?null:B.rle(A.val(w)),haltQuery:w===null?null:O.primitive(A.val(w)).haltQuery});
   if(i<depth)U=W.union(U,A.preimage(t,U,60000).dfa,A,60000);
 }
 return {rows,unsafe:U};
}
module.exports={hazardDFA,shortest,ordinaryUnsafe,backward};
if(typeof require!=="undefined"&&require.main===module){const r=backward(require("./word_transducer"),require("./word_forward"),require("./ordinary_certificate"),require("./word_invariant_search"));console.log(JSON.stringify(r.rows,null,2));}
