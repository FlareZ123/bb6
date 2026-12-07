"use strict";
// Exact unary run-token rewriting, no clipping. Agent 7, D116 final A1.
const A="A", E="E", X="X", seed="#A$";
const rules=[
 ["Arrrc","blllA"],["Arcrc","blllA"],["Arcrrrc","blllblA"],
 ["Arrc","Ercc"],["Arrrr","Ercrr"],["A$","Erc$"],
 ["Arccr","Errrr"],["Arccc","Errrc"],["Arcc$","E$"],
 ["blE","Erc"],["lllE","Xrrrc"],["lX","Xr"],["bX","E"],["#E","#blA"]
];
for(const [head,bumped] of [["l","llbl"],["#","#blbl"]]){
 rules.push([head+"Arcrrc",bumped+"Arc"],[head+"Arcrrrr",bumped+"Arrr"],[head+"Arc$",bumped+"A$"],[head+"bllE",bumped+"A"]);
}
const bad=["Ac","Arrrcc","Arcrcc","Arcrrrcc","Ec"];
const marker=w=>w.search(/[AEX]/);
const rr=rules.map(([l,r])=>({l,r,j:marker(l),k:marker(r)}));
function rewrite(w,j=marker(w)){
 const applicable=rr.filter(({l,j:k})=>w.startsWith(l,j-k));
 if(applicable.length!==1)throw Error("rewrite count "+applicable.length+" at "+w.slice(Math.max(0,j-30),j+30));
 const {l,r,j:k,k:out}=applicable[0],p=j-k;
 return {word:w.slice(0,p)+r+w.slice(p+l.length),pos:p+out,p,r};
}
function enc(e,L,R){return "#"+L.slice().reverse().map(n=>"b"+"l".repeat(n)).join("")+(e?"E":"A")+R.map(n=>"r".repeat(n)+"c").join("")+"$";}
function token(e,L,R){
 L=L.slice();R=R.slice();const bump=()=>L.length?L.unshift(1,L.shift()+1):L.unshift(1,1);
 if(e){if(!L.length){L.unshift(1);e=false;}else{const x=L.shift();if(x===2){bump();e=false;}else R.unshift(x);}}
 else if(!R.length){R.unshift(1);e=true;}
 else {const x=R.shift();
 if(x===3)L.unshift(3);
 else if(x===2){R.unshift(1,0);e=true;}
 else if(x>=4){R.unshift(1,x-2);e=true;}
 else if(x===1){if(!R.length)bump();else{const y=R.shift();if(y===0){if(R.length)R[0]+=3;e=true;}else if(y===1)L.unshift(3);else if(y===3)L.unshift(1,3);else{bump();R.unshift(y-1);}}}
 else throw Error("bad token");
 }return [e,L,R];
}
function crosscheck(n=10000){let w=seed,j=1,t=[false,[],[]],micro=0;for(let i=0;i<n;i++){t=token(...t);do{const s=rewrite(w,j);w=s.word;j=s.pos;micro++;}while(w[j]==="X");if(w!==enc(...t))throw Error("disagree "+i);}return {macro:n,micro};}
function sample(W,N){
 const S=new Set([""]);let w=seed,j=1;
 function collect(p,end){for(let i=Math.max(0,p-W+1);i<Math.min(end,w.length);i++)for(let k=Math.max(i+1,p+1);k<=Math.min(w.length,i+W);k++)S.add(w.slice(i,k));}
 collect(0,w.length);
 for(let i=0;i<N;i++){const s=rewrite(w,j);w=s.word;j=s.pos;collect(s.p,s.p+s.r.length);}
 return S;
}
function saturate({W=12,N=10000,maxRounds=100,maxMs=7000,maxFactors=300000}={}){
 const start=Date.now(),S=sample(W,N),initial=S.size,rows=[];
 const tail=w=>w.slice(-(W-1));
 for(let round=0;round<=maxRounds;round++){
  const states=[...S].filter(w=>w.length<W),ix=new Map(states.map((x,i)=>[x,i])),D="blrc#AEX$";
  const go=states.map(w=>[...D].map(a=>S.has(w+a)?ix.get(tail(w+a)):-1));
  const g=(i,a)=>i===-1?-1:go[i][D.indexOf(a)];
  const walk=(q,w)=>{for(const a of w){q=g(q,a);if(q===-1)break;}return q;};
  const empty=ix.get(""),h=g(empty,"#"),P=[h],seenP=new Set(P);
  for(let i=0;i<P.length;i++)for(const a of "bl"){const q=g(P[i],a);if(q!==-1&&!seenP.has(q)){P.push(q);seenP.add(q);}}
  const rev=states.map(()=>[]),Q=[],seenQ=new Set();
  for(let i=0;i<states.length;i++){if(g(i,"$")!==-1){Q.push(i);seenQ.add(i);}for(const a of "rc"){const q=g(i,a);if(q!==-1)rev[q].push(i);}}
  for(let i=0;i<Q.length;i++)for(const p of rev[Q[i]])if(!seenQ.has(p)){Q.push(p);seenQ.add(p);}
  for(const b of bad)for(const p of P){const q=walk(p,b);if(q!==-1&&seenQ.has(q))return {status:"BAD_ADMITTED",W,N,initial,allowed:S.size,rows,bad:b,context:states[p],ms:Date.now()-start};}
  if(round===maxRounds||Date.now()-start>=maxMs||S.size>=maxFactors)return {status:"LIMIT",W,N,initial,allowed:S.size,rows,ms:Date.now()-start};
  const added=new Set(),memo=new Set();let matches=0,expanded=0;
  function emit(h,a){const w=h+a;for(let n=1;n<=w.length;n++){const s=w.slice(-n);if(!S.has(s))added.add(s);}return tail(w);}
  function suffix(q,h,d){if(!d)return;const k=q+"|"+h+"|"+d;if(memo.has(k))return;memo.add(k);expanded++;if(g(q,"$")!==-1)emit(h,"$");for(const a of "rc"){const v=g(q,a);if(v!==-1&&seenQ.has(v))suffix(v,emit(h,a),d-1);}}
  for(const [l,r] of rules)for(const p of l.startsWith("#")?[empty]:P){const q=walk(p,l);if(q===-1||(!l.endsWith("$")&&!seenQ.has(q)))continue;matches++;let h=states[p];for(const a of r)h=emit(h,a);if(!l.endsWith("$"))suffix(q,h,W-1);}
  rows.push({round,states:states.length,left:P.length,right:Q.length,matches,expanded,added:added.size});
  if(!added.size)return {status:"CLOSED",W,N,initial,allowed:S.size,rows,certificate:{W,allowed:[...S].sort()},ms:Date.now()-start};
  for(const f of added)S.add(f);
 }
}
module.exports={rules,bad,seed,rewrite,enc,token,crosscheck,sample,saturate};
if(require.main===module){const [W=12,N=10000,maxRounds=100,maxMs=7000,maxFactors=300000]=process.argv.slice(2).map(Number);console.log(JSON.stringify(crosscheck()));const r=saturate({W,N,maxRounds,maxMs,maxFactors});if(r.certificate)require("fs").writeFileSync("unary-certificate.json",JSON.stringify(r.certificate));console.log(JSON.stringify({...r,certificate:undefined},null,2));}
