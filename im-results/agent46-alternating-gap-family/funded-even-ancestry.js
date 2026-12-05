"use strict";
const ex=require("./inverse-exact-range.js"),ab=require("./inverse-even.js"),term=require("./terminal-safety.js"),l=require("./laminar-odd-phase.js"),c=require("./correlated-even-ancestry.js");
const K=6;
function lang(prefix,type,min){
 const tr=[],ep=[],acc=[];function st(){tr.push(Array.from({length:K},()=>[]));ep.push([]);acc.push(false);return tr.length-1}
 function path(q,w){for(const x of w){const r=st();tr[q][+x].push(r);q=r}return q}
 let q=path(st(),prefix);if(type==="W1")q=path(q,"201");if(type!=="T")tr[q][3].push(q);
 for(let i=0;i<min;i++){q=path(q,"200");tr[q][3].push(q)}
 const p=path(q,"200");ep[p].push(q);acc[path(q,"2")]=true;
 const cl=a=>{let s=new Set(a),l=[...s];for(let i=0;i<l.length;i++)for(const r of ep[l[i]])if(!s.has(r)){s.add(r);l.push(r)}return l.sort((a,b)=>a-b)};
 let S=[],M=new Map(),d={tr:[],acc:[]};function id(a){a=cl(a);let k=a.join();if(!M.has(k)){M.set(k,S.length);S.push(a)}return M.get(k)}
 id([0]);for(let i=0;i<S.length;i++){let a=S[i];d.acc.push(a.some(q=>acc[q]));d.tr.push(Array.from({length:K},(_,g)=>id(a.flatMap(q=>tr[q][g]))))}return ex.minimize(d)
}
// Exact left quotient by 3*, intersect with empty or first symbol not 3.
function strip(D){
 let s=[],p=0;while(!s.includes(p)){s.push(p);p=D.tr[p][3]}
 let S=[],M=new Map(),d={tr:[],acc:[]};
 function id(a,start=false){a=[...new Set(a)].sort((a,b)=>a-b);let k=+start+":"+a.join();if(!M.has(k)){M.set(k,S.length);S.push([a,start])}return M.get(k)}
 id(s,true);for(let i=0;i<S.length;i++){const [a,start]=S[i];d.acc.push(a.some(q=>D.acc[q]));d.tr.push(Array.from({length:K},(_,g)=>id(start&&g===3?[]:a.map(q=>D.tr[q][g]))))}
 return ex.minimize(d)
}
function imageP(A,D,odd){let n=A.T.length,init=A.init.slice();init[odd?0:1]=n;return ex.image({...A,init,T:A.T.concat([Array.from({length:K},()=>[])]),E:A.E.concat([[]])},D,100000)}
function target(y,z,minx=88){const w=[2,0,4,...Array(minx).fill(3),4,...Array(y).fill(3),4,...Array(z).fill(3),2],D=ex.prefix(w,K);D.tr[w.length]=Array(K).fill(w.length+1);D.tr[2][3]=2;D.tr[3+minx][3]=3+minx;return D}
function terminalRegular(f,depth,y,z){
 const A=ab.build(f),T=target(y,z),hits=[];let rounds=0;
 for(const [p,t] of term.families){let D=lang(p,t,depth-(t==="T"?1:2));let i=0;
  for(;i<20&&!ex.empty(D);i++){if(!ex.empty(ex.inter(imageP(A,D,false),T)))hits.push({p,t,i});D=strip(imageP(A,D,true))}
  if(!ex.empty(D))throw Error("terminal odd image not exhausted");rounds=Math.max(rounds,i)
 }return {f,depth,y,z,rounds,hits}
}
function* shapes(p,t,k){let base=[...p].map(Number);if(t==="W1")base.push(2,0,1);
 for(let n=0;n<3**(k-1);n++){let S=base.slice(),a=n,s=[],v=0;for(let i=0;i<k-1;i++){if(t==="T"||i)S.push(2,0,0);let r=a%3;a=Math.floor(a/3);if(r)S.push(r===1?3:-1);s.push(r===2?{c:2,mask:1<<v++}:{c:r,mask:0})}yield {S:S.concat(2),s}}
}
const expected={4:{"20202:T":5,"203202:T":14,"203201:T":8,"1:T":7},
 5:{"203201:R":8,"13:T":5,"1333:W1":11,"200133:T":8,"20013333:W1":14},
 6:{"203202:T":13,"1:T":6}};
function terminalSymbolic(depth,regular){
 const allowed=new Set(regular.hits.map(h=>h.p+":"+h.t)),rows=[];let nodes=0,shapesN=0,hits=0;
 for(const [p,t] of term.families){const key=p+":"+t;if(!allowed.has(key))continue;
  for(const {S,s} of shapes(p,t,depth)){let r=l.solve("1LA",S,{cap:100000});nodes+=r.nodes;shapesN++;
   if(r.cap.length||r.cycle.length||r.ray.length||r.halt.length)throw Error("unexpected unresolved terminal partition");
   for(const q of r.even){let R=c.runs("1LA",q,[2,0,4,4,4,2]);if(!R)continue;
    let I=c.project(q.C,R.slice(1),[[30,2],[5,0],[1,0]],36);if(!I)continue;hits++;
    const a=expected[depth][key];if(a===undefined)throw Error("new terminal case "+key);
    if(depth===6&&(s[0].c!==0||s[0].mask))throw Error("unexpected s2");
    const add=(a,b)=>({c:a.c+b.c,mask:a.mask|b.mask});
    const lead=depth===4?{c:a,mask:0}:add({c:a,mask:0},s[depth===5?0:1]);
    const shift=depth===4&&["203202:T","1:T"].includes(key)?-2:0;
    const E=[lead,add(s[depth-4],{c:shift,mask:0}),s[depth-3],add(s[depth-2],{c:1,mask:0})];
    if(JSON.stringify(E)!==JSON.stringify(R))throw Error("unexpected output relation "+JSON.stringify({depth,key,S,E,R}));
    rows.push({p,t,S,C:q.C,R,I,d:q.d})
   }
  }
 }return {depth,nodes,shapes:shapesN,hits,rows}
}
function leadFamilies(){const F=[{m:1,a:1,k0:36}];for(let q=0;q<125;q++)for(const [b,a,off] of [[4,-8,26],[7,-17,27]])F.push({m:9*q+b,a:a-27*q,k0:Math.max(36,3*q+off)});return F}
function advance(D,q,n){if(n<0)throw Error("negative exponent");for(let i=0;i<n;i++)q=D.tr[q][3];return q}
function hit(D,{m,a,k0}){let q=advance(D,D.tr[D.tr[0][2]][0],m);q=D.tr[q][4];q=advance(D,q,a+9*k0);let seq=[],seen=new Map();while(!seen.has(q)){seen.set(q,seq.length);seq.push(q);q=advance(D,q,9)}let start=seen.get(q),period=seq.length-start;
 function acc(q){q=D.tr[q][4];q=advance(D,q,14);q=D.tr[q][4];q=D.tr[q][3];return D.acc[D.tr[q][2]]}
 for(let j=0;j<seq.length;j++){let r=advance(D,D.tr[seq[j]][4],75+2*(k0+j));if(j<start){if(acc(r))return true;continue}let seen2=new Set();while(!seen2.has(r)){if(acc(r))return true;seen2.add(r);r=advance(D,r,2*period)}}return false}
function rangeLead(max=150){const A=ex.build("1LA");let R=ex.union(ex.prefix([2,0]),ex.prefix([3])),root=ex.prefix([2,0,2]);root.tr[3]=Array(5).fill(4);
 let remaining=leadFamilies(),excluded=[],log=[];
 for(let i=0;i<=max;i++){if(i)R=ex.inter(R,ex.union(root,ex.image(A,R,500000)));if(i%10===0||i===max){remaining=remaining.filter(z=>{if(hit(R,z))return true;excluded.push({...z,rangeDepth:i});return false});log.push({i,states:R.tr.length,remaining:remaining.length});if(!remaining.length)break}}
 return {max,log,excluded,remaining}
}
function certify(){const regular=[terminalRegular("0RB",4,8,0),terminalRegular("1LA",4,7,0),...[4,5,6,7].map(d=>terminalRegular("1LA",d,5,1))];
 if(regular[0].hits.length||regular[1].hits.length||regular[5].hits.length)throw Error("unbounded-depth terminal exclusion failed");
 return {regular,symbolic:[4,5,6].map((d,i)=>terminalSymbolic(d,regular[2+i])),lead:rangeLead()}
}
module.exports={lang,strip,imageP,target,terminalRegular,terminalSymbolic,leadFamilies,hit,rangeLead,certify};
if(require.main===module)console.log(JSON.stringify(certify(),null,2));
