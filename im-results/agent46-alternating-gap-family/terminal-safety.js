"use strict";
// Terminal-tail language closure for canonical section, no numerical tail cutoff.
const K=5, COPY=12, BAD=13, CHECK0=14;
function append(p,digits){let out="";for(let d of digits){if(!p)p=d;else{out+=p===1?String(d+2):"2"+d;p=0}}return [p,out]}
function finish(p,a){return p===1?String(a+1):p===2?"2"+(a-1):null}
function action(f,t,g){
 if(t===COPY)return [COPY,String(g)];if(t===BAD)return [BAD,""];
 if(t===CHECK0)return g===0?[COPY,"0"]:[BAD,""];
 const k=Math.floor(t/3),p=t%3;
 const emit=(q,d=[])=>{const [r,o]=append(p,d);return [3*q+r,o]};
 const exit=(a,d=[],tail="",check=false)=>{const [r,o]=append(p,d),z=finish(r,a);return z===null?null:[check?CHECK0:COPY,o+z+tail]};
 if(k===0){
  if(g===3)return emit(0,[1,1]);
  if(g===2)return emit(1);
  if(g===0)return exit(2);
  if(g===4)return exit(1,[1,1],"0");
  if(g===1)return emit(3);
 }
 if(k===1){
  if(g===1)return emit(1,[1]);
  if(g===0)return emit(2,[1,2]);
  if(g===2)return emit(0,[1,1,1]);
  if(g>=3)return exit(1,[1,1,1],String(g-3));
 }
 if(k===2){
  if(g===0)return emit(0);
  return exit(1,[],String(g-1));
 }
 if(k===3){
  if(g!==2&&g!==3)return [BAD,""];
  if(f==="0RA")return exit(1,[1],String(g));
  if(f==="1RA")return exit(1,[1],"0"+(g-1));
  if(f==="0RE"||f==="1LB")return exit(2,[1],String(g-1));
  if(f==="0RB")return exit(2,[],String(g+1));
  if(f==="1LA")return exit(1,[1,1],String(g-2),g===2);
 }
 throw Error("bad transducer action "+[f,t,g]);
}
function end(t){
 if(t===COPY)return {out:""};
 if(t===BAD||t===CHECK0||Math.floor(t/3)===3)return {bad:true};
 const k=Math.floor(t/3),p=t%3,[r,o]=append(p,k===0?[1,1]:k===1?[1,1,1]:[]),z=finish(r,1);
 return z===null?null:{out:o+z};
}
function NFA(){const tr=[],eps=[],acc=[];return {tr,eps,acc,newState(a=false){tr.push(Array.from({length:K},()=>[]));eps.push([]);acc.push(a);return tr.length-1},edge(s,w,t){if(!w){eps[s].push(t);return}for(let i=0;i<w.length;i++){let q=i===w.length-1?t:this.newState();let x=Number(w[i]);if(x>=K)throw Error("alphabet");tr[s][x].push(q);s=q}}}}
function determinize(n,start=0){
 const closure=xs=>{let set=new Set(xs),q=[...set];for(let i=0;i<q.length;i++)for(let v of n.eps[q[i]])if(!set.has(v)){set.add(v);q.push(v)}return q.sort((a,b)=>a-b)};
 const tr=[],acc=[],keys=new Map(),sets=[];
 function id(xs){let ys=closure(xs),key=ys.join(",");if(!keys.has(key)){keys.set(key,sets.length);sets.push(ys)}return keys.get(key)}
 id([start]);for(let i=0;i<sets.length;i++){let s=sets[i];acc.push(s.some(x=>n.acc[x]));tr.push(Array.from({length:K},(_,g)=>id(s.flatMap(x=>n.tr[x][g]))));if(sets.length>50000)throw Error("determinization limit")}
 return minimize({tr,acc});
}
function minimize(d){
 let cls=d.acc.map(x=>+x);
 while(true){let m=new Map(),c=d.tr.map((r,i)=>{let k=[+d.acc[i],...r.map(j=>cls[j])].join(",");if(!m.has(k))m.set(k,m.size);return m.get(k)});if(c.every((x,i)=>x===cls[i]))break;cls=c}
 let tr=[],acc=[];for(let i=0;i<cls.length;i++){tr[cls[i]]=d.tr[i].map(j=>cls[j]);acc[cls[i]]=d.acc[i]}
 if(cls[0]!==0)throw Error("start");return {tr,acc};
}
function init(families){
 let n=NFA(),s=n.newState(),a=n.newState(true);
 // (200 3*)* 2
 let u=n.newState(),v=n.newState();n.edge(u,"2",a);n.edge(u,"200",v);n.edge(v,"3",v);n.edge(v,"",u);
 for(let [prefix,type] of families){let b=n.newState();n.edge(s,prefix,b);
  if(type==="T"){n.edge(b,"200",v)}
  else if(type==="W1"){n.edge(b,"201",v)}
  else if(type==="R"){n.edge(b,"",v)}
  else throw Error(type);
 }
 return determinize(n);
}
function live(d){let c=d.acc.slice(),ch=true;while(ch){ch=false;for(let i=0;i<c.length;i++)if(!c[i]&&d.tr[i].some(j=>c[j])){c[i]=true;ch=true}}return c}
function oddImage(d,f){
 const co=live(d),n=NFA(),s=n.newState(),accept=n.newState(true),states=[],keys=new Map();
 function id(a,t,started,prev=-1,g=-1){let k=[a,t,+started].join(",");if(!keys.has(k)){keys.set(k,states.length);states.push({a,t,started,prev,g,node:n.newState()})}return states[keys.get(k)].node}
 function word(i){let w="";while(i>=0&&states[i].prev>=0){w=states[i].g+w;i=states[i].prev}return w}
 function strip(w,b){return b?w:w.replace(/^3+/,"")}
 if(!co[0])return {tr:[Array(K).fill(0)],acc:[false]};
 n.edge(s,"",id(0,1,false)); // odd parity
 // Even branch also checked for unsafe paths, but never propagated from its initial node.
 id(0,0,true);
 for(let i=0;i<states.length;i++){
  const {a,t,started,node}=states[i],e=end(t);
  if(d.acc[a]&&e){
   if(e.bad)throw Error(f+" unsafe accepted word "+word(i));
   n.edge(node,strip(e.out,started),accept);
  }
  for(let g=0;g<K;g++){
   let a2=d.tr[a][g];if(!co[a2])continue;let z=action(f,t,g);if(!z)continue;
   if(z[0]===BAD)throw Error(f+" unsafe prefix "+word(i)+g);
   let w=strip(z[1],started);
   n.edge(node,w,id(a2,z[0],started||w.length>0,i,g));
  }
 }
 return determinize(n);
}
const F=["0RA","1RA","0RE","1LB","0RB","1LA"];
const families=[
 ["20","T"],["203201","R"],["20201","R"], // residual shortages
 ...["20203","203203","20202","203202","20201","203201","20200"].map(p=>[p,"T"]),
 ...Array.from({length:7},(_,y)=>["1"+"3".repeat(y),"T"]),
 ...Array.from({length:5},(_,i)=>["1"+"3".repeat(i+2),"W1"]),
 ...Array.from({length:5},(_,i)=>["2001"+"3".repeat(i+2),"T"]),
 ...Array.from({length:3},(_,i)=>["2001"+"3".repeat(i+4),"W1"])
];
function certify(){
 let out={};for(let f of F){let d=init(families),sizes=[];for(let i=0;i<40;i++){sizes.push(d.tr.length);if(!live(d)[0])break;d=oddImage(d,f)}if(live(d)[0])throw Error(f+" not exhausted");out[f]=sizes}return out
}
module.exports={action,end,init,oddImage,live,certify,families};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(certify()));
