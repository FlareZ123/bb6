"use strict";
// Streamed exact scan and reverse decoder for 1LC, 0LC and 0LE.
// The scan consumes one input gap per edge. A null gap is end-of-input.
// State [phase,D]; emitted token [right run length, separation to farther run].
const variants=["1LC","0LC","0LE"];
const O=(r=1,d=1)=>[r,d];
function scan(f,[phase,D],g){
 const eof=g===null;
 const cont=(p="A",d=1,t=[])=>[[p,d],t,null,[]];
 const exit=(a,d=1,t=[],tail=[])=>[["copy",1],t,[a,d],tail];
 const choose=(k,t)=>g===k?cont("A",1,t):exit(1,1,t,eof?[]:[g-k-1]);
 if(phase==="copy")return [["copy",1],[],null,eof?[]:[g]];
 if(phase==="A"){
  let q=O(1,D);
  if(eof)return exit(1,1,[q,O()]);
  if(g===0)return exit(2,D);
  if(g===3)return cont("A",1,[q,O()]);
  if(g>=4)return exit(1,1,[q,O()],[g-4]);
  if(g===2)return cont("2",1,[q]);
  if(g===1)return cont("F",D,f==="0LE"?[]:[q,O()]);
 }
 if(phase==="2"){
  if(g===1)return cont("2",1,[O()]);
  if(g===0)return cont("20",1,[O(2)]);
  if(g===2)return cont("A",1,[O(),O()]);
  return exit(1,1,[O(),O()],eof?[]:[g-3]);
 }
 if(phase==="20")return choose(0,[]);
 if(phase==="F"){
  if(g===0)return null;
  if(f!=="0LE"){
   let x=f==="1LC"?O(2):O(1,2);
   if(g===2)return cont("F",1,[x]);
   if(eof||g>=4)return choose(4,[x]);
   if(g===3)return cont("B0");
   if(g===1)return f==="0LC"?exit(1):cont("F1");
  }
  let q=O(1,D);
  if(g===1)return cont("L0",1,[q,O()]);
  if(g===2)return cont("A",2,[q,O()]);
  // 0LE t>=3: absorb early A0->A1, then scan modified t-3.
  const z=scan(f,["A",1],eof?null:g-3);
  return z===null?null:[z[0],[q,O(2),...z[1]],z[2],z[3]];
 }
 if(["B0","B+","B00","B+0"].includes(phase)){
  let x=f==="1LC"?O(2):O(1,2),y=f==="1LC"?O(3):O(2,2);
  if(phase==="B0"){
   if(g===1)return cont("B+",1,[x]);
   if(g===0)return cont("B00");
   return choose(2,[x,O()]);
  }
  if(phase==="B+"){
   if(g===1)return cont("B+",1,[O()]);
   if(g===0)return cont("B+0");
   return choose(2,[O(),O()]);
  }
  return choose(0,[phase==="B00"?y:O(2)]);
 }
 if(phase==="F1"){
  if(g===0)return cont("E+");
  return choose(1,[O()]);
 }
 if(phase==="E+"){
  if(g===1)return cont("E+",1,[O()]);
  if(g===0)return cont("E+0");
  return choose(2,[O(),O()]);
 }
 if(phase==="E+0")return choose(0,[O(2)]);
 if(phase==="L0"){
  if(g===1)return cont("L1");
  if(g===0)return cont("L00");
  return choose(2,[O(1,2)]);
 }
 if(phase==="L1"){
  if(g===1)return cont("L2",1,[O(1,2)]);
  if(g===0)return cont("L10");
  return choose(2,[O(1,2),O()]);
 }
 if(phase==="L2"){
  if(g===1)return cont("L2",1,[O()]);
  if(g===0)return cont("L20");
  return choose(2,[O(),O()]);
 }
 if(phase==="L00")return choose(0,[O()]);
 if(phase==="L10")return choose(0,[O(2,2)]);
 if(phase==="L20")return choose(0,[O(2)]);
 throw Error("unhandled scan "+JSON.stringify([f,phase,D,g]));
}
function pair(a,D,b){
 if(D===1)return b===1?[a+1]:[2,...Array(b-2).fill(0),a-1];
 if(D===2&&a>=2)return [2,...Array(b).fill(0),a-2];
 throw Error("invalid pair");
}
function append(p,tokens){
 let paths=[[p,[]]];
 for(let [r,d] of tokens){
  let next=[];
  for(let [b,out] of paths){
   if(b===0){if(d===1)next.push([r,out])}
   else{
    next.push([0,out.concat(pair(r+1,d,b))]);
    if(d===2)next.push([r,out.concat(pair(1,1,b))]);
   }
  }
  paths=next;
 }
 return paths;
}
function action(f,[s,p],g){
 let z=scan(f,s,g);if(z===null)return [];
 let [u,t,ex,tail]=z,out=[];
 for(let [b,w] of append(p,t)){
  if(ex!==null){
   if(b===0||ex[1]===2&&ex[0]<2)continue;
   out.push([[u,0],w.concat(pair(ex[0],ex[1],b),tail)]);
  }else out.push([[u,b],w.concat(tail)]);
 }
 return out;
}
function transduce(f,G,odd){
 let paths=[[[["A",1],odd?1:0],odd?[]:[2,0]]];
 for(let g of G.concat([null])){
  paths=paths.flatMap(([s,w])=>action(f,s,g).map(([u,z])=>[u,w.concat(z)]));
 }
 return paths.filter(([[s]])=>s[0]==="copy").map(([,w])=>w);
}
const W={"0,0,0":572,"0,0,1":960,"0,0,2":400,"0,0,3":599,"0,0,4":270,"0,0,5":302,"0,1,0":560,"0,1,1":1071,"0,1,2":459,"0,1,3":587,"0,1,4":614,"0,1,5":306,"0,2,0":388,"0,2,1":1092,"0,2,2":181,"0,2,3":415,"0,2,4":442,"0,2,5":450,"0,3,0":1864,"0,3,1":1557,"0,3,2":997,"0,3,3":792,"0,3,4":887,"0,3,5":915,"0,4,0":2111,"0,4,1":1729,"0,4,2":1220,"0,4,3":1158,"0,4,4":1158,"0,4,5":1087,"0,4,7":95,"0,5,0":1602,"0,5,1":1722,"0,5,2":1602,"0,5,3":1152,"0,5,4":1602,"0,5,5":1081,"0,5,7":16,"1,0,0":776,"1,0,1":960,"1,0,2":400,"1,0,3":599,"1,0,4":270,"1,0,5":302,"1,1,0":645,"1,1,1":948,"1,1,2":336,"1,1,3":464,"1,1,4":491,"1,1,5":183,"1,2,0":496,"1,2,1":1392,"1,2,2":643,"1,2,3":1102,"1,2,4":1140,"1,2,5":935,"1,3,0":1864,"1,3,1":1557,"1,3,2":997,"1,3,3":792,"1,3,4":887,"1,3,5":986,"1,4,0":2066,"1,4,1":1527,"1,4,2":1267,"1,4,3":1524,"1,4,4":1541,"1,4,5":1137,"1,5,0":1586,"1,5,1":1706,"1,5,2":1729,"1,5,3":1151,"1,5,4":1590,"1,5,5":1065,"1,7,7":472,"2,0,0":776,"2,0,1":960,"2,0,2":1304,"2,0,3":1099,"2,0,4":1099,"2,0,5":1277,"2,1,0":1544,"2,1,1":755,"2,1,2":172,"2,1,3":479,"2,1,4":517,"2,1,5":276,"2,2,0":827,"2,2,1":1723,"2,2,2":772,"2,2,3":1231,"2,2,4":1246,"2,2,5":1146,"2,2,7":331,"2,3,0":1864,"2,3,1":1557,"2,3,2":997,"2,3,3":792,"2,3,4":887,"2,3,5":986,"2,4,0":2376,"2,4,1":1527,"2,4,2":1267,"2,4,3":1524,"2,4,4":1541,"2,4,5":1137,"2,5,0":1413,"2,5,1":1413,"2,5,2":1413,"2,5,3":963,"2,5,4":1413,"2,5,5":749,"2,7,7":300,"3,0,1":184,"3,0,2":205,"3,0,5":178,"3,1,0":1456,"3,1,1":667,"3,1,2":280,"3,1,3":587,"3,1,4":614,"3,1,5":188,"3,2,0":388,"3,2,1":1284,"3,2,2":333,"3,2,3":792,"3,2,4":807,"3,2,5":707,"3,3,0":1864,"3,3,1":1557,"3,3,2":997,"3,3,3":792,"3,3,4":887,"3,3,5":986,"3,4,0":2308,"3,4,1":1634,"3,4,2":1199,"3,4,3":1456,"3,4,4":1473,"3,4,5":1069,"3,5,0":1586,"3,5,1":1706,"3,5,2":1586,"3,5,3":1136,"3,5,4":1586,"3,5,5":1065,"3,7,7":677,"4,0,0":506,"4,0,1":690,"4,0,2":130,"4,0,3":329,"4,0,5":103,"4,1,0":1456,"4,1,1":738,"4,1,2":472,"4,1,3":587,"4,1,4":614,"4,1,5":188,"4,2,0":388,"4,2,1":1355,"4,2,2":282,"4,2,3":886,"4,2,4":756,"4,2,5":656,"4,3,0":1936,"4,3,1":1363,"4,3,2":803,"4,3,3":598,"4,3,4":693,"4,3,5":792,"4,4,0":2209,"4,4,1":1535,"4,4,2":1290,"4,4,3":1357,"4,4,4":1564,"4,4,5":1160,"4,4,7":23,"4,5,0":1586,"4,5,1":1706,"4,5,2":1730,"4,5,3":1147,"4,5,4":1586,"4,5,5":1065,"4,7,7":1422,"5,0,0":1376,"5,0,1":1560,"5,0,2":1000,"5,0,3":1199,"5,0,4":870,"5,0,5":902,"5,0,7":600,"5,1,0":1457,"5,1,1":759,"5,1,2":473,"5,1,3":588,"5,1,4":615,"5,1,5":189,"5,1,7":1,"5,2,1":991,"5,2,2":40,"5,2,3":498,"5,2,4":368,"5,2,5":319,"5,3,0":1936,"5,3,1":1542,"5,3,2":982,"5,3,3":777,"5,3,4":872,"5,3,5":971,"5,4,0":1949,"5,4,1":1100,"5,4,2":840,"5,4,3":1097,"5,4,4":1114,"5,4,5":710,"5,5,0":1586,"5,5,1":1706,"5,5,2":1730,"5,5,3":1147,"5,5,4":1586,"5,5,5":1065,"5,7,7":1495,"6,0,0":172,"6,0,1":356,"6,0,4":270,"6,1,2":280,"6,1,3":199,"6,4,2":11,"6,6,0":1272,"6,6,1":1456,"6,6,4":1465,"6,6,5":1116,"6,6,7":472,"8":866};
const strip=(w,b)=>{if(b)return w;let i=0;while(w[i]===3)i++;return w.slice(i)};
function feed(mem,w,boundary=false){
 let c=0;
 for(let g of w){if(!boundary){c+=W["8"]*Math.max(0,g-5);g=Math.min(g,5)}
  c+=W[mem.concat(g).join(",")]||0;mem=[mem[1],g]}
 return [mem,c];
}
function rank(G){let [m,c]=feed([6,6],strip(G,false));return c+feed(m,[7,7],true)[1]}
function graph(f){
 const start=[[["A",1],1],[6,6],[6,6],false,0],states=[start,null],map=new Map([[JSON.stringify(start),0]]),edges=[];
 function id(s){let k=JSON.stringify(s);if(!map.has(k)){map.set(k,states.length);states.push(s)}return map.get(k)}
 for(let i=0;i<states.length;i++){
  const s=states[i];if(s===null)continue;let [t,im,om,b,q]=s;
  for(let [u,z] of action(f,t,null)){
   if(u[0][0]!=="copy"||q===2)continue;
   let [p,c]=feed(om,strip(z,b));
   edges.push([i,1,feed(im,[7,7],true)[1]-c-feed(p,[7,7],true)[1],null]);
  }
  for(let g=0;g<=12;g++){
   if(q===0&&g===3)continue;
   for(let [u,z] of action(f,t,g)){
    let ws=strip(z,b),[im2,a]=feed(im,[g]),[om2,c]=feed(om,ws);
    let q2=q===0&&g===2?1:q===1&&g===0?2:3;
    edges.push([i,id([u,im2,om2,b||ws.length>0,q2]),a-c,g]);
   }
  }
 }
 const co=new Set([1]);for(let prev=-1;prev!==co.size;){prev=co.size;for(let [i,j] of edges)if(co.has(j))co.add(i)}
 return {states,co,edges:edges.filter(([i,j])=>co.has(i)&&co.has(j))};
}
function certify(f){
 const {states,co,edges}=graph(f),d=Array(states.length).fill(Infinity);d[0]=0;
 for(let i=0;i<co.size-1;i++){let changed=false;for(let [a,b,c] of edges)if(d[a]+c<d[b]){d[b]=d[a]+c;changed=true}if(!changed)break}
 for(let [a,b,c] of edges)if(!Number.isSafeInteger(d[a])||!Number.isSafeInteger(d[b])||d[b]>d[a]+c)throw Error("bad potential "+f);
 if(d[0]!==0||d[1]<172)throw Error("bad terminal difference "+f+": "+d[1]);
 return {variant:f,states:co.size,edges:edges.length,minimum:d[1],potential:[...co].sort((a,b)=>a-b).map(i=>[i,d[i]])};
}
if(require.main===module)console.log(JSON.stringify(variants.map(certify),null,2));
module.exports={variants,scan,action,transduce,rank,graph,certify};
