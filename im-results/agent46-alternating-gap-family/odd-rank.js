"use strict";
// Exact finite weighted graph certificate for arbitrary natural gap words.
// Read OddRank.md for the clamping lemma and relation to the canonical map.
const variants=["0RA","1RA","0RE","1LB","0RB","1LA"],COPY=12,INC=13;
function append(p,d){let o=[];for(let x of d){if(!p)p=x;else{o.push(...(p===1?[x+2]:[2,x]));p=0}}return [p,o]}
function finish(p,a){return p===1?[a+1]:p===2?[2,a-1]:null}
function action(f,t,g){
 if(t===COPY)return [COPY,[g]];
 if(t===INC)return [COPY,[g+3]];
 let k=Math.floor(t/3),p=t%3;
 const emit=(q,d=[])=>{let [r,o]=append(p,d);return [3*q+r,o]};
 const exit=(a,d=[],tail=[],u=COPY)=>{let [r,o]=append(p,d),e=finish(r,a);return e===null?null:[u,o.concat(e,tail)]};
 if(k===0){if(g===3)return emit(0,[1,1]);if(g===2)return emit(1);if(g===0)return exit(2);if(g>=4)return exit(1,[1,1],[g-4]);if(g===1)return emit(3)}
 if(k===1){if(g===1)return emit(1,[1]);if(g===0)return emit(2,[1,2]);if(g===2)return emit(0,[1,1,1]);if(g>=3)return exit(1,[1,1,1],[g-3])}
 if(k===2){if(g===0)return emit(0);return exit(1,[],[g-1])}
 if(k===3){
  if(g===0)return null; // F1
  if(f==="0RA")return exit(1,[1],[g]);
  if(f==="1RA")return exit(1,[1],[0,g-1]);
  if(f==="0RE")return exit(2,[1],[g-1]);
  if(f==="1LB")return g===1?exit(2,[],[],INC):exit(2,[1],[g-1]);
  if(f==="0RB")return exit(2,[],[g+1]);
  if(f==="1LA")return g===1?emit(0,[1,1]):exit(1,[1,1],[g-2]);
 }
 throw Error("unhandled scan state");
}
function end(f,t){
 if(t===COPY||t===INC)return [];
 let k=Math.floor(t/3),p=t%3,a=1,d=[],tail=[];
 if(k===0)d=[1,1];
 else if(k===1)d=[1,1,1];
 else if(k===3){
  if(f==="0RB")a=2;
  else if(f==="0RE"||f==="1LB"){d=[1];a=2}
  else if(f==="1LA")d=[1,1];
  else if(f==="0RA")d=[1];
  else if(f==="1RA"){d=[1];tail=[0]}
  else throw Error("bad variant");
 }
 let [r,o]=append(p,d),z=finish(r,a);return z===null?null:o.concat(z,tail);
}
// Previous-symbol class: -1 start, 0 zero, 1 positive.
function weight(p,g){
 if(p===-1)return g===1?3:g>=4?g+7:0;
 if(g===0)return p===0?6:8;
 return g+(p===0?8:6);
}
const endWeight=p=>p===-1?1:p===0?2:0;
function feed(p,word,strip){
 let c=0;
 for(let g of word){if(strip&&p===-1&&g===3)continue;c+=weight(p,g);p=+(g>0)}
 return [p,c];
}
function rank(word){let [p,c]=feed(-1,word,true);return c+endWeight(p)}
function graph(f){
 const start=[1,-1,-1,0],states=[start,null],map=new Map([[start.join(","),0]]),edges=[];
 function id(s){let k=s.join(",");if(!map.has(k)){map.set(k,states.length);states.push(s)}return map.get(k)}
 for(let i=0;i<states.length;i++){
  const s=states[i];if(s===null)continue;let [t,ip,op,q]=s,z=end(f,t);
  if(z!==null&&q!==2){let [p,c]=feed(op,z,true);edges.push([i,1,endWeight(ip)-c-endWeight(p),null])}
  for(let g=0;g<=9;g++){
   if(q===0&&g===3)continue;let z=action(f,t,g);if(z===null)continue;
   let [u,ws]=z,[p,c]=feed(op,ws,true);
   let q2=q===0&&g===2?1:q===1&&g===0?2:3;
   edges.push([i,id([u,+(g>0),p,q2]),weight(ip,g)-c,g]);
  }
 }
 const co=new Set([1]);for(let prev=-1;prev!==co.size;){prev=co.size;for(let [i,j] of edges)if(co.has(j))co.add(i)}
 return {states,co,edges:edges.filter(([i,j])=>co.has(i)&&co.has(j))};
}
function certify(f){
 const {states,co,edges}=graph(f),d=Array(states.length).fill(Infinity);
 d[0]=0;
 for(let i=0;i<co.size-1;i++)for(let [a,b,c] of edges)if(d[a]+c<d[b])d[b]=d[a]+c;
 for(let [a,b,c] of edges)if(!Number.isSafeInteger(d[a])||!Number.isSafeInteger(d[b])||d[b]>d[a]+c)throw Error("bad potential "+f);
 if(d[0]!==0||d[1]<1)throw Error("bad terminal difference "+f);
 return {variant:f,states:co.size,edges:edges.length,minimum:d[1],potential:[...co].sort((a,b)=>a-b).map(i=>[i,d[i]])};
}
if(require.main===module)console.log(JSON.stringify(variants.map(certify),null,2));
module.exports={variants,action,end,rank,graph,certify};
