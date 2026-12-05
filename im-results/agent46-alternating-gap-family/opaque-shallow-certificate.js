"use strict";
// Exact parametric cut classifier. Coefficients [constant,v,x,y] on N^3.
// No count cap: split a zero/nonzero guard into singleton and a full ray.
const S=require("./odd-rank.js"),E=require("./odd-rank-extended.js"),
 F=require("./terminal-safety.js"),B=require("./opaque-barrier.js");
const A=(c,...d)=>[c,...d,...Array(3-d.length).fill(0)],add=(a,b)=>a.map((v,i)=>v+b[i]),mul=(a,n)=>a.map(v=>v*n),sub=(a,n)=>add(a,A(-n));
function pos(a){
 if(a.some(v=>v<0||!Number.isSafeInteger(v)))throw Error("bad affine "+a);
 if(a[0])return true;
 const k=a.slice(1).findIndex(v=>v>0);if(k>=0)throw {split:k};return false
}
function push(O,g,n=A(1)){if(!pos(n))return;let p=O.at(-1);if(p&&p[0]===g)p[1]=add(p[1],n);else O.push([g,n])}
function join(...W){let O=[];for(let P of W)for(let [g,n] of P)push(O,g,n);return O}
const lit=w=>[...w].map(g=>[+g,A(1)]);
function step(f,G){
 let ext=E.variants.includes(f),t0=ext?["A",1]:"A";
 let paths=[{t:ext?[t0,0]:0,O:lit("20"),even:true},{t:ext?[t0,1]:1,O:[],even:false}];
 let scan=t0,action=(t,g)=>ext?E.action(f,t,g):(()=>{let z=S.action(f,t,g);return z?[z]:[]})();
 const key=JSON.stringify;
 for(let [g,n0] of G){
  let n=n0.slice(),k=0;
  while(pos(n)){
   const t=B.scanOne(f,scan,g);if(t===null)return {kind:"halt"};
   const next=paths.map(p=>action(p.t,g));
   // For every path a literal self-loop with homogeneous output proves
   // the entire remaining affine run by induction.
   if(key(t)===key(scan)&&next.every((z,i)=>z.length===1&&key(z[0][0])===key(paths[i].t)&&z[0][1].every(x=>x===z[0][1][0]))){
    for(let i=0;i<paths.length;i++){let w=next[i][0][1];if(w.length)push(paths[i].O,w[0],mul(n,w.length))}
    break
   }
   paths=paths.flatMap((p,i)=>next[i].map(([u,w])=>({t:u,O:join(p.O,w.map(g=>[g,A(1)])),even:p.even})));
   if(paths.length>100)throw Error("paths");scan=t;n=sub(n,1);if(++k>50)throw Error("unhandled cycle")
  }
 }
 if(!B.copying(scan))return {kind:"expose",scan};
 let good=paths.filter(p=>ext?p.t[0][0]==="copy"&&p.t[1]===0:p.t===12);
 if(good.length!==1)throw Error("decoder paths "+JSON.stringify(good));
 return {kind:good[0].even?"even":"odd",G:good[0].O};
}
function classify(f,p,v,h,expect){
 const vs=v===false?[[0,0]]:[...(v===null?[[0,0]]:[]),[1,0],[2,0],[3,0],[4,1]];
 const xs=h?[[0,0],[1,0],[2,1]]:[[0,0]],ys=[[1,0],[2,1]],queue=[],out=[];
 for(const a of vs)for(const b of xs)for(const c of ys)queue.push([a,b,c]);
 const seed=queue.length;let splits=0;
 while(queue.length){
  let d=queue.pop(),a=i=>{let n=A(d[i][0]);n[i+1]=d[i][1];return n};
  try{
   let G=join(lit(p),[[3,a(0)]],h?lit("200"):[],h?[[3,a(1)]]:[],lit("2"),[[3,a(2)]]),i=0,z;
   for(;i<40;i++){z=step(f,G);if(z.kind!=="odd")break;G=z.G}
   if(i===40)throw Error("horizon");
   const q=expect(...d.map(x=>x[0]));
   if(z.kind!==q.kind)throw Error("kind "+JSON.stringify({f,p,v,h,d,z,q}));
   if(q.kind==="expose"){
    const want=join([[3,A(q.lead)]],lit(q.tag),q.tag==="123"?[]:[[3,a(2)]]);
    if(i!==q.i||JSON.stringify(G)!==JSON.stringify(want))throw Error("handoff "+JSON.stringify({f,p,d,i,G,want,q}));
    const scan=E.variants.includes(f)?[q.tag==="123"?"B0":"A",1]:"A";
    if(JSON.stringify(z.scan)!==JSON.stringify(scan))throw Error("scan handoff");
   }
   out.push({d,i,kind:z.kind,G:z.G??G,scan:z.scan,...(q.kind==="expose"?{handoff:q}: {})})
  }catch(e){
   if(e.split===undefined)throw e;
   let i=e.split,[b,k]=d[i],u=d.map(x=>x.slice()),w=d.map(x=>x.slice());
   if(k===0)throw Error("split fixed");u[i]=[b,0];w[i]=[b+k,k];queue.push(w,u);splits++;
  }
  if(out.length+queue.length>3000)throw Error("cell budget")
 }
 if(out.length!==seed+splits)throw Error("partition count");
 return {seed,splits,cells:out}
}
const even={kind:"even"},halt={kind:"halt"},ex=(i,lead,tag)=>({kind:"expose",i,lead,tag});
function run(){
 let out=[];
 function addCase(f,label,p,v,h,expected){
  const z=classify(f,p,v,h,expected);
  out.push({f,label,p,v,h,seed:z.seed,splits:z.splits,cells:z.cells.length,counts:z.cells.reduce((a,x)=>(a[x.kind]=(a[x.kind]??0)+1,a),{}),exposures:z.cells.filter(x=>x.kind==="expose").map(x=>({d:x.d,...x.handoff}))});
 }
 for(const f of ["1LA","0LE"])for(const [p,t] of F.families){
  addCase(f,p+":"+t,p+(t==="W1"?"201":""),t==="T"?false:null,t==="T"?1:0,(v,x)=>{
   if(t==="R"&&p==="20201"&&v===0)return ex(3,3,"2112");
   if(t==="W1"&&p==="133"&&v===0)return ex(5,6,"2112");
   if(t==="T"&&(p==="1"||p==="203202")){
    const j=p==="1"?0:5,l=p==="1"?0:7;
    if(x===0)return ex(2+j,2+l,"212");if(x===1)return ex(5+j,6+l,"200");
   }return even
  })
 }
 for(const f of ["0LC","1LC"]){
  const add=(label,p,v,h,expected)=>addCase(f,"d2:"+label,p,v,h,expected);
  add("shortage","20",false,1,()=>even);
  for(const [b,p]of [[2,"20203"],[3,"203203"],[4,"20202"],[6,"20201"],[7,"203201"],[8,"20200"]])add("b"+b,p,false,1,()=>even);
  for(let y=0;y<=5;y++)add("direct-r0-"+y,"1"+"3".repeat(y),false,1,(_,x)=>{
   if(y===0||f==="0LC"&&y===2)return halt;
   if(y===1){if(f==="0LC"&&x===0)return ex(5,6,"200");if(f==="1LC"&&x===0)return ex(6,6,"212");if(f==="1LC"&&x===1)return ex(9,10,"200")}
   return even
  });
  for(let y=2;y<=4;y++)add("enclosed-r0-"+y,"2001"+"3".repeat(y),false,1,()=>even);
  function lc1(v,s,y,j,l){
   if(s===0){
    if(v===0&&y===1)return ex(6+j,8+l,"123");
    if(v===1)return ex(6+j,8+l,"132");
    if(v===2)return ex(11+j,13+l,"212");
    if(v===3)return ex(14+j,17+l,"200");
   }
   if(s===1&&v===0)return ex(9+j,10+l,"2112");
   return even
  }
  for(let r=1;r<=2;r++)for(let s=0;s<4;s++)for(let v of [false,true])add("direct-r"+r+"-s"+s,"1"+"3".repeat(2*r+s)+(r===1?"201":"202"),v,0,(a,x,y)=>f==="0LC"?r===1&&s===0?halt:even:lc1(a,s,y,5*(r-1),6*(r-1)));
  if(f==="1LC")for(const [s,p]of ["203202","20201","203201","20200"].entries())for(let v of [false,true])add("secondary-s"+s,p,v,0,(a,x,y)=>s===1&&a===0?ex(3,3,"2112"):lc1(a,s,y,-1,-1));
 }
 for(const [label,p,j,l] of [["direct-r1-s0","133201",0,0],["direct-r2-s0","13333202",5,6],["secondary-s0","203202",-1,-1]])
  addCase("1LC","d3:"+label,p,true,1,(v,x)=>v===1&&x===0?ex(12+j,14+l,"212"):v===1&&x===1?ex(15+j,18+l,"200"):even);
 return out
}
if(require.main===module)console.log(JSON.stringify(run(),null,2));
module.exports={step,classify,run};
