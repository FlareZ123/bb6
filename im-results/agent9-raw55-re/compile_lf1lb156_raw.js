// Original zipper symbolic compilation. Every primitive read of a variable
// must be justified by exact bit rotation; every pump uses protected raw caps.
const tm="1RB0RF_1RC0LB_0RD1RA_1LD0RE_---1LF_1LB1RA".replaceAll("_","").match(/.../g);
const check=(x,m)=>{if(!x)throw Error(m)};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const sym=x=>typeof x==="object";
const rep=(x,n)=>Array.from({length:n},()=>x).flat();
const bitword=(a,side)=>a.flatMap(x=>sym(x)?[{id:x.id,block:bitword(x.block,side)}]:side===0?[...rep([1],x),0]:[...rep([0],Math.floor(x/100)),...rep([1],x%100)]);
function read(a){let x=a[0]??0;if(sym(x)||x===-1)throw Error("protected");return x}
function step(q,L,R){
 let x=read(L),z=tm[2*q+x];check(z!=="---","E0 query");
 let w=+z[0],s=z.charCodeAt(2)-65;
 if(z[1]==="R"){let b=read(R);if(R.length)R.shift();if(L.length)L.shift();L.unshift(b,w)}
 else{if(L.length)L.shift();R.unshift(w)}
 return s;
}
function rotate(a,j,dir){
 let x=a[j],b=dir===1?a[j+1]:a[j-1];if(!sym(x)||sym(b))return null;
 if(dir===1&&b===x.block[0])return [...a.slice(0,j),b,{id:x.id,block:[...x.block.slice(1),b]},...a.slice(j+2)];
 if(dir===-1&&j>0&&b===x.block.at(-1))return [...a.slice(0,j-1),{id:x.id,block:[b,...x.block.slice(0,-1)]},b,...a.slice(j+1)];
 return null;
}
function tryCap(q,L,R,c){
 const source=c.side?R:L,target=c.side?L:R,j=source.findIndex(x=>sym(x)&&x.id===c.id);
 if(j<0||source.slice(0,j).some(sym))return null;
 const P=source.slice(0,j),I=source[j].block;
 let max=target.findIndex(sym);if(max<0)max=target.length;
 for(let f=0;f<=Math.min(max,64);f++){
  let F=target.slice(0,f),a=[...P,...I,-1],b=[...F,-1],s=q;
  try{for(let k=0;k<c.cost;k++)s=c.side?step(s,b,a):step(s,a,b)}catch(e){if(e.message==="protected")continue;throw e}
  if(s!==q||!eq(a,[...P,-1])||!eq(b.slice(0,f),F)||b.at(-1)!==-1)continue;
  const O=b.slice(f,-1);if(!O.length||O.some(x=>x!==0&&x!==1))continue;
  const S=[...P,...source.slice(j+1)],T=[...F,{id:c.id,block:O},...target.slice(f)];
  return {L:c.side?T:S,R:c.side?S:T,cap:{q,side:c.side,P,F,I,O,cost:c.cost,id:c.id}};
 }
 return null;
}
function initialBits(initial){
 const {L,R}=initial(),l=bitword(L,0),r=bitword(R,1);l.pop();l.unshift(r.shift());return {q:0,L:l,R:r}
}
function normalize(a){
 a=[...a];for(let j=0;j<a.length;j++)if(sym(a[j])){
  while(j+1<a.length&&!sym(a[j+1])&&a[j+1]===a[j].block[0]){a=rotate(a,j,1);j++}
 }return a;
}
function compile(cert,model){
 let {q,L,R}=initialBits(model.initial),states=[{q,L,R}],events=[],caps=[],capMap=new Map(),baseCost=0,varCost=0,rotations=0,ord=0;
 const record=(event)=>{events.push(event);states.push({q,L:[...L],R:[...R]})};
 let ordinaryStart=0,ordinary=0;
 function flush(){if(ordinary){record({kind:"one",cost:ordinary});ordinary=0}}
 function doRotate(side,j,dir){flush();let a=side?R:L,x=rotate(a,j,dir);check(x,"invalid bit rotation");if(side)R=x;else L=x;record({kind:"rotate",side,j,dir});rotations++}
 function ordinaryStep(){
  for(let tries=0;tries<3;tries++){
   let l=[...L],r=[...R],s;
   try{s=step(q,l,r)}catch(e){
    if(e.message!=="protected")throw e;
    if(sym(L[0])&&rotate(L,0,1)){doRotate(0,0,1);continue}
    if(sym(R[0])&&rotate(R,0,1)){doRotate(1,0,1);continue}
    throw Error("ordinary blocked: "+JSON.stringify({q,L:L.slice(0,10),R:R.slice(0,10)}))
   }
   q=s;L=l;R=r;ordinary++;baseCost++;ord++;if(ordinary===128)flush();return;
  }throw Error("rotation retry")
 }
 let {L:l,R:r}=model.initial(),s=0,idx=0;
 for(let h of cert.schedule){
  idx++;
  try{
   if(h[0]==="one"){
    for(let i=0;i<h[1];i++){
     let [z,k]=model.macro(s,l,r);s=z;for(let j=0;j<k;j++)ordinaryStep();
     check(s===0?q===0:q===1,"macro phase mismatch");
    }
   }else if(h[0]==="rotate"){
    let [_,side,j,n]=h,w=side?r:l;
    for(let k=0;k<n;k++,j++){let p=w[j],x=w[j+1];check(sym(p)&&x===p.block[0],"token rotation");w[j]=x;w[j+1]={id:p.id,block:[...p.block.slice(1),x]}}
    // No raw operation required: both words denote identical tapes.
   }else{
    flush();let c=cert.caps[h[1]],p=tryCap(q,L,R,c);
    if(!p){
     let a=c.side?R:L,j=a.findIndex(x=>sym(x)&&x.id===c.id);
     for(let dir of [1,-1]){
      let w=a,k=j;
      for(let d=1;d<=32;d++){w=rotate(w,k,dir);if(!w)break;k+=dir;
       p=tryCap(q,c.side?L:w,c.side?w:R,c);
       if(p){for(let z=0;z<d;z++){doRotate(c.side,j,dir);j+=dir}break}
      }if(p)break;
     }
    }
    check(p,"raw cap blocked "+JSON.stringify({c,q,L:L.slice(0,16),R:R.slice(0,16)}));
    let key=JSON.stringify(p.cap),id=capMap.get(key);if(id===undefined){id=caps.length;caps.push(p.cap);capMap.set(key,id)}
    L=p.L;R=p.R;record({kind:"pump",cap:id});varCost+=c.cost;
    let a=c.side?r:l,b=c.side?l:r,j=c.prefix.length,f=c.frame.length;
    a.splice(j,1);b.splice(f,0,{id:c.id,block:c.output});
   }
  }catch(e){return {status:"fail",error:e.message,idx,baseCost,varCost,events:events.length,caps:caps.length,rotations}}
 }
 flush();
 let expected=initialBits(()=>model.initial(1));
 return {status:"done",q,L,R,expected,normalized:eq(normalize(L),normalize(expected.L))&&eq(normalize(R),normalize(expected.R)),baseCost,varCost,events,states,caps,rotations,ord};
}
module.exports={compile,initialBits,normalize,rotate,step};
