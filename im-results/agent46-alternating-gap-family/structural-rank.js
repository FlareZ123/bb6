"use strict";
// Solver-independent all-path integer certificate: non-3 skeleton potential.
// The existing exact streamed scanner is the only semantic dependency.
const std=require("./odd-rank.js");
const tables={shared:{scale:2,A:6,B:2,extra:{"113":2,"134":2,"135":2,"140":1,"143":2,"144":1,"145":1,"150":2,"153":2,"154":1,"155":1,"203":2,"204":1,"205":1,"210":2,"213":2,"234":2,"235":2,"240":1,"243":2,"244":1,"245":1,"250":2,"253":2,"254":1,"255":1,"301":2,"303":2,"304":1,"305":1,"310":2,"313":4,"314":1,"334":2,"335":2,"343":2,"344":1,"345":1,"350":2,"353":2,"354":1,"355":1,"377":2,"401":1,"403":1,"410":1,"413":3,"434":2,"435":2,"443":2,"444":1,"445":1,"450":2,"453":2,"454":1,"455":1,"477":1,"510":2,"513":3,"534":2,"535":2,"543":2,"544":1,"545":1,"550":2,"553":2,"554":1,"555":1,"577":1,"660":2,"661":4,"664":4,"665":4,"667":2,"034":2,"035":2,"043":2,"044":1,"045":1,"050":2,"053":2,"054":1,"055":1}},
  la:{scale:3,A:24,B:3,extra:{"100":3,"101":3,"103":3,"104":3,"105":3,"111":3,"125":3,"130":3,"131":6,"134":3,"135":12,"140":3,"141":3,"142":7,"143":7,"144":3,"145":9,"150":3,"151":3,"152":9,"153":9,"154":6,"155":9,"202":3,"203":6,"204":6,"205":6,"210":6,"211":3,"213":6,"214":2,"215":6,"222":9,"223":9,"225":3,"230":3,"231":6,"234":3,"235":12,"242":4,"243":4,"245":6,"250":3,"251":3,"252":9,"253":9,"254":6,"255":9,"301":2,"302":3,"303":4,"304":4,"305":6,"310":3,"312":3,"313":3,"314":5,"315":3,"322":9,"323":9,"325":3,"330":3,"331":6,"334":3,"335":12,"340":2,"341":6,"342":4,"343":6,"344":6,"345":6,"350":3,"351":3,"352":9,"353":9,"354":6,"355":9,"377":3,"400":1,"401":1,"403":1,"404":1,"405":3,"410":3,"412":3,"413":3,"414":5,"415":3,"421":2,"422":9,"423":9,"424":2,"425":3,"430":3,"431":6,"434":3,"435":12,"440":3,"441":3,"442":1,"443":3,"444":3,"445":9,"450":3,"451":3,"452":9,"453":9,"454":6,"455":9,"500":3,"501":3,"503":3,"504":3,"505":3,"510":3,"512":3,"513":3,"514":5,"515":3,"522":9,"523":9,"525":3,"530":3,"531":6,"534":3,"535":12,"545":6,"550":3,"551":3,"552":9,"553":9,"554":6,"555":9,"605":3,"660":6,"661":9,"664":9,"665":12,"667":3,"000":1,"001":3,"003":3,"004":3,"005":3,"010":1,"011":6,"012":3,"013":3,"014":3,"015":3,"020":1,"021":3,"024":3,"030":3,"031":6,"034":3,"035":12,"040":3,"041":3,"042":1,"043":3,"044":3,"045":9,"050":3,"051":3,"052":9,"053":9,"054":6,"055":9}}};
const table=f=>f==="1LA"?tables.la:tables.shared;
const clamp=g=>Math.min(g,5),non3=g=>g<6&&g!==3;
function W(T,a,b,g){return (non3(g)?T.scale:0)+(T.extra[""+a+b+g]||0)}
function feed(T,m,w,strip=false,started=true){
 let c=0;
 for(let g of w){if(strip&&!started&&g===3)continue;
  started=true;c+=W(T,m[0],m[1],g);m=[m[1],g];
 }
 return [m,c,started];
}
function rank(f,G){
 const T=table(f);let [m,c]=feed(T,[6,6],G.map(clamp),true,false);
 return c+feed(T,m,[7,7])[1];
}
// BigInt run-compressed rank, with no iteration proportional to the run length.
function rankRLE(f,runs){
 const T=table(f);let m=[6,6],c=0n,started=false;
 for(let [g,n] of runs){
  g=clamp(g);n=BigInt(n);if(n<0n)throw Error("negative run");
  if(n===0n||(!started&&g===3))continue;
  started=true;
  for(let j=0;j<2&&n>0n;j++,n--){c+=BigInt(W(T,m[0],m[1],g));m=[m[1],g]}
  if(n>0n)c+=n*BigInt(W(T,g,g,g));
 }
 return c+BigInt(feed(T,m,[7,7])[1]);
}
function graph(f){
 const T=table(f),states=[[1,[6,6],[6,6],false,false],null],ids=new Map([[JSON.stringify(states[0]),0]]),edges=[];
 function id(s){let k=JSON.stringify(s);if(!ids.has(k)){ids.set(k,states.length);states.push(s)}return ids.get(k)}
 for(let i=0;i<states.length;i++){
  const s=states[i];if(s===null)continue;let [t,im,om,ib,ob]=s,z=std.end(f,t);
  if(z!==null){let [p,c]=feed(T,om,z.map(clamp),true,ob);
   edges.push([i,1,feed(T,im,[7,7])[1]-c-feed(T,p,[7,7])[1]]);
  }
  for(let g=0;g<=5;g++){
   if(!ib&&g===3)continue;
   for(let h=g;h<=(g===5?9:g);h++){
    let z=std.action(f,t,h);if(z===null)continue;
    let [u,w]=z;w=w.map(clamp);
    let [p,a]=feed(T,im,[g]),[q,b,b2]=feed(T,om,w,true,ob);
    edges.push([i,id([u,p,q,true,b2]),a-b]);
   }
  }
 }
 const co=new Set([1]);for(let prev=-1;prev!==co.size;){prev=co.size;for(let [i,j] of edges)if(co.has(j))co.add(i)}
 return {states,co,edges:edges.filter(([i,j])=>co.has(i)&&co.has(j))};
}
// Upper envelope R(G) <= A*(number of non3 gaps) + B.
function envelope(T){
 const C=[[6,6]],ids=new Map([["6,6",0]]),edges=[];
 function id(s){let k=s.join(",");if(!ids.has(k)){ids.set(k,C.length);C.push(s)}return ids.get(k)}
 for(let i=0;i<C.length;i++){let [a,b]=C[i];for(let g=0;g<=5;g++){
  if(i===0&&g===3)continue;
  edges.push([i,id([b,g]),W(T,a,b,g)-(non3(g)?T.A:0)]);
 }}
 let d=Array(C.length).fill(-Infinity);d[0]=0;
 for(let i=0;i<C.length-1;i++){let changed=false;for(let [a,b,c] of edges)if(d[b]<d[a]+c){d[b]=d[a]+c;changed=true}if(!changed)break}
 for(let [a,b,c] of edges)if(!Number.isSafeInteger(d[a])||!Number.isSafeInteger(d[b])||d[b]<d[a]+c)throw Error("bad envelope");
 const B=Math.max(...C.map((m,i)=>d[i]+feed(T,m,[7,7])[1]));
 if(d[0]!==0||B>T.B)throw Error("bad bound");
 for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let g=0;g<8;g++)if(W(T,a,b,g)<(non3(g)?T.scale:0))throw Error("bad lower bound");
 if(W(T,3,3,3)!==0)throw Error("run-length dependence");
 return {states:C.length,edges:edges.length,A:T.A,B,scale:T.scale};
}
function certify(f){
 const T=table(f),{states,co,edges}=graph(f),d=Array(states.length).fill(Infinity);d[0]=0;
 for(let i=0;i<co.size-1;i++){let changed=false;for(let [a,b,c] of edges)if(d[a]+c<d[b]){d[b]=d[a]+c;changed=true}if(!changed)break}
 for(let [a,b,c] of edges)if(!Number.isSafeInteger(d[a])||!Number.isSafeInteger(d[b])||d[b]>d[a]+c)throw Error("bad odd potential "+f);
 if(d[0]!==0||d[1]<0)throw Error("bad terminal difference "+f);
 return {variant:f,states:co.size,edges:edges.length,minDrop:d[1],envelope:envelope(T)};
}
if(require.main===module)console.log(JSON.stringify(std.variants.map(certify),null,2));
module.exports={tables,rank,rankRLE,graph,envelope,certify};
