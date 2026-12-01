// Symbolic pumping proof discovery for LF1LB 156.
// Nearest-first run stacks; symbols v contain an opaque repeated block.
// Every ordinary move and pump cap rejects reads of protected sentinels.
const U=203,V=303,D=503,BASE=100;
const fixed=(n,w)=>Array.from({length:n},()=>w).flat();
const v=(id,block)=>({id,block});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const sym=x=>typeof x==="object";
const token=(a,i=0)=>{let x=a[i]??0;if(sym(x)||x===-1)throw Error("protected");return x};
function one(s,l,r){
 const inc=d=>{if(token(l))l[0]+=d;else l.unshift(d)};
 const gap=d=>{if(token(r))r[0]+=BASE*d};
 const pop=a=>token(a)?a.shift():0;
 let cost=0,root=0;
 if(s===0){
  let x=token(r),g=x?Math.floor(x/BASE):Infinity,m=x%BASE;
  if(g===0){r.shift();if(m>=2){if(m>2)r.unshift(m-2);l.unshift(1);cost=2}else{gap(-1);inc(2);cost=4}}
  else if(g===1){r.shift();let k=pop(l);if(m>1)r.unshift(k*BASE+m-1);else gap(k);s=1;cost=k+10}
  else if(g===2||g===3){if(g===3&&m===1)throw Error("unsafe query");r.shift();if(m>1)r.unshift(m-1);inc(g+1);cost=g===2?3:8}
  else {gap(-4);inc(1);s=1;cost=8}
 }else{
  if(!token(l)){l.unshift(1,2);s=0;root=1;cost=4}
  else {let a=l.shift();if(a===1){inc(3);l.unshift(1);s=0;cost=10}
    else {let b=(a-2)*BASE+3;if(token(r)&&token(r)<BASE)b+=r.shift();r.unshift(b);cost=a+7}}
 }
 return [s,cost,root];
}
function boundary(){return -1}
function attempt(s,L,R,side,j,frameLimit=12){
 let stacks=[L,R],source=stacks[side],target=stacks[1-side],vv=source[j],prefix=source.slice(0,j);
 if(!sym(vv)||prefix.some(sym))return null;
 let max=target.findIndex(sym);if(max<0)max=target.length;
 for(let f=0;f<=Math.min(max,frameLimit);f++){
  let frame=target.slice(0,f), a=[...prefix,...vv.block,boundary()],b=[...frame,boundary()],q=s,steps=0,roots=0;
  let initA=[...a],initB=[...b];
  for(let n=1;n<=Math.max(300,vv.block.length*40);n++){
   let x;
   try{x=side?one(q,b,a):one(q,a,b)}catch(e){if(e.message==="protected")break;throw e}
   [q,costTmp,rootTmp]=x;steps+=costTmp;roots+=rootTmp;
   if(q!==s||roots||!eq(a,[...prefix,boundary()])||b.at(-1)!==boundary()||!eq(b.slice(0,f),frame))continue;
   let out=b.slice(f,-1);
   if(out.some(sym)||out.some(x=>x<=0))continue;
   let ss=[...source.slice(0,j),...source.slice(j+1)],tt=[...frame,...(out.length?[v(vv.id,out)]:[]),...target.slice(f)];
   return {L:side?tt:ss,R:side?ss:tt,cost:steps,macros:n,side,prefix,frame,input:vv.block,output:out,id:vv.id,s};
  }
 }
 return null;
}
let costTmp=0,rootTmp=0;
// Rotate a variable by commuting one matching fixed token across it.
// a^t a = a a^t; (ab)^t a = a(ba)^t. General block length.
function commuteForward(a,j){
 let vv=a[j],x=a[j+1];
 if(!sym(vv)||sym(x)||x!==vv.block[0])return null;
 return [...a.slice(0,j),x,v(vv.id,[...vv.block.slice(1),x]),...a.slice(j+2)];
}
function commuteBackward(a,j){
 let vv=a[j],x=a[j-1];if(j<1||!sym(vv)||sym(x)||x!==vv.block.at(-1))return null;
 return [...a.slice(0,j-1),v(vv.id,[x,...vv.block.slice(0,-1)]),x,...a.slice(j+1)];
}
function initial(a=4,b=15){
 return {L:[1,2],R:[3,603,203,...fixed(2,[U,V]),v("U",fixed(11,[U,V])),...fixed(a-2,[U,V]),...fixed(7,[D]),v("D",fixed(36,[D])),...fixed(b-7,[D]),203,306,103,503,903,206]};
}
function material(a,t){return a.flatMap(x=>sym(x)?fixed(t,x.block):[x])}
function compact(a){return a.map(x=>sym(x)?x.id+"^("+x.block.join(",")+")":x)}
function run(max=200000,verbose=false){
 let {L,R}=initial(),s=0,roots=0,baseCost=0,varCost=0,baseMacros=0,varMacros=0,pumps=[],rotations=0,history=[];
 for(let i=0;i<max;i++){
  if(roots===176&&s===0&&eq(L,[1,2])){
   return {status:"done",L,R,roots,baseCost,varCost,baseMacros,varMacros,pumps,rotations,history};
  }
  let l=[...L],r=[...R],x;
  try{x=one(s,l,r)}catch(e){
   if(e.message!=="protected")return {status:e.message,i,s,L:compact(L),R:compact(R),roots,baseCost,varCost,pumps,rotations,history};
   let p=null;
   // Direct transfer is the most economical; try rotations only if needed.
   for(let side=0;side<2&&!p;side++){
    let a=side?R:L,j=a.findIndex(sym);if(j>=0&&j<=4)p=attempt(s,L,R,side,j);
   }
   if(!p){
    // Find a cap after moving one or more matching fixed tokens to the frame.
    for(let side=0;side<2&&!p;side++){
      let a=side?R:L,j=a.findIndex(sym);if(j<0||j>4)continue;
      let aa=a;
      for(let d=0;d<6;d++){
       aa=commuteForward(aa,j+d);if(!aa)break;
       p=attempt(s,side?L:aa,side?aa:R,side,j+d+1);
       if(p){rotations+=d+1;history.push({rotate:side,dir:1,n:d+1,j});break}
      }
    }
   }
   if(!p){
    // Expose a concrete token by rotation and take an ordinary move.
    for(let side=0;side<2;side++){
      let a=side?R:L,j=a.findIndex(sym);if(j<0||j>2)continue;
      let aa=commuteForward(a,j);if(!aa)continue;
      let ll=side?[...L]:[...aa],rr=side?[...aa]:[...R],z;
      try{z=one(s,ll,rr)}catch(e){if(e.message==="protected")continue;throw e}
      rotations++;history.push({rotate:side,dir:1,n:1,j});[s,costTmp,rootTmp]=z;L=ll;R=rr;baseCost+=costTmp;roots+=rootTmp;baseMacros++;history.push({one:1});p={ordinary:true};break;
    }
   }
   if(!p)return {status:"stuck",i,s,L:compact(L),R:compact(R),roots,baseCost,varCost,pumps,rotations,history};
   if(!p.ordinary){L=p.L;R=p.R;varCost+=p.cost;varMacros+=p.macros;let {L:ll,R:rr,...record}=p;pumps.push(record);history.push({pump:record})}
   continue;
  }
  [s,costTmp,rootTmp]=x;L=l;R=r;baseCost+=costTmp;roots+=rootTmp;baseMacros++;
  let h=history.at(-1);if(h?.one)h.one++;else history.push({one:1});
 }
 return {status:"cap",s,L:compact(L),R:compact(R),roots,baseCost,varCost,pumps,rotations,history};
}
module.exports={one,attempt,initial,material,compact,run,commuteForward,commuteBackward};
