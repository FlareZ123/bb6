// Standalone exact sparse search; diagnostic, not a Lean certificate.
function scan(p,limit=1000){
 let mask=63;for(;;){let m=mask;for(let q=0;q<6;q++)if(mask&(1<<q))for(let b=0;b<2;b++){let x=p[2*q+b];if(x<0||!(mask&(1<<(x%6))))m&=~(1<<q)}if(m===mask)break;mask=m}
 const tail=[0],bit=[0],c0=[0],c1=[-1],lastR=[-1,-1,-1,-1,-1,-1],lastL=[-1,-1,-1,-1,-1,-1],R=[],L=[];
 function cons(b,t){const a=b?c1:c0;let v=a[t];if(v>=0)return v;v=tail.length;a[t]=v;tail.push(t);bit.push(b);c0.push(-1);c1.push(-1);for(let j=0;j<6;j++){lastR.push(-1);lastL.push(-1)}return v}
 let l=0,r=0,a=0,q=0,h=0;
 for(let n=0;n<=limit;n++){
  if(mask&(1<<q))return [3,n,mask];let s=q*2+a,x=p[s];if(x<0)return [1,n,s];
  let wr=cons(a,r),wl=cons(a,l);
  while(R.length&&R.at(-1)[2]>h){let [w,q,h,n,prev]=R.pop();lastR[w*6+q]=prev}
  while(L.length&&L.at(-1)[2]<h){let [w,q,h,n,prev]=L.pop();lastL[w*6+q]=prev}
  if(lastR[wr*6+q]>=0){let e=R[lastR[wr*6+q]];return [2,e[3],n-e[3],1,e[2]]}
  if(lastL[wl*6+q]>=0){let e=L[lastL[wl*6+q]];return [2,e[3],n-e[3],0,e[2]]}
  if(n===limit)break;
  R.push([wr,q,h,n,lastR[wr*6+q]]);lastR[wr*6+q]=R.length-1;L.push([wl,q,h,n,lastL[wl*6+q]]);lastL[wl*6+q]=L.length-1;
  let w=Math.floor(x/12);if(x%12>=6){l=cons(w,l);a=bit[r];r=tail[r];h++}else{r=cons(w,r);a=bit[l];l=tail[l];h--}q=x%6
 }return [0]
}

function parse(s){return s.match(/.../g).map(t=>t==="---"?-1:Number(t[0])*12+(t[1]==="R"?6:0)+t.charCodeAt(2)-65)}

function show(p){return p.map(x=>x<0?"---":Math.floor(x/12)+(x%12>=6?"R":"L")+String.fromCharCode(65+x%6)).join("")}

function census(depth=6,limit=1000) {
 const p=parse("1RB---1RC---0RD0RA1LD0LC------------");const stats={cycle:0,state:0,pump:0,last:0,horizon:0,depth:0,split:0,maxQuery:0};const hard=[];const pumpE=parse("1RB---1RC1RE0RD0RA1LD0LC---0RB------"),pumpF=parse("1RB---1RC1RF0RD0RA1LD0LC---------0RB");
 let depthCounts=Array.from({length:7},()=>({cycle:0,state:0,pump:0,last:0,horizon:0,depth:0,split:0}));
 let branches=Array.from({length:24},()=>({cycle:0,state:0,pump:0,last:0,horizon:0,depth:0,split:0}));let branch=-1;
 const hit=(tag,d)=>{stats[tag]++;depthCounts[d][tag]++;if(branch>=0)branches[branch][tag]++};
 const isPump=(p,t)=>t.every((x,i)=>x<0||p[i]===x);
 function walk(p,cut,holes,d){
  if(isPump(p,pumpE)||isPump(p,pumpF)){hit("pump",d);return}
  if(d===depth){hit("depth",d);return}
  let r=scan(p,limit);
  if(r[0]===3){hit("state",d);return}
  if(r[0]===2){hit("cycle",d);return}
  if(r[0]===0){hit("horizon",d);hard.push({table:show(p),cut,holes,branch});return}
  stats.maxQuery=Math.max(stats.maxQuery,r[1]);
  if(holes===1){hit("last",d);return}
  hit("split",d);
  for(let q=0;q<=Math.min(cut,5);q++)for(let w=0;w<2;w++)for(let dir=0;dir<2;dir++){
   let x=12*w+6*dir+q;if(d===0)branch=x;
   p[r[2]]=x;walk(p,Math.max(cut,q+1),holes-1,d+1);p[r[2]]=-1
  }
 }
 walk(p,4,6,0);return {depth,limit,stats,depthCounts,branches,hard}
}
console.log(JSON.stringify(census(Number(process.argv[2]||6),Number(process.argv[3]||1000)),null,2));
