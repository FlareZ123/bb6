// Independent checker for frozen lf1lb156_epoch_certificate.json.
// Does not use symbolic search or trust the stated cap costs.
// Sentinel -1 denotes an arbitrary protected suffix, not a tape symbol.
const check=(p,m)=>{if(!p)throw Error(m)};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const rep=(w,n)=>Array.from({length:n},()=>w).flat();
const variable=x=>x!==null&&typeof x==="object";
const at=(a,i=0)=>{let x=a[i]??0;check(x!==-1&&!variable(x),"protected read");return x};
const V=(id,block)=>({id,block});
function macro(q,l,r){
 const inc=d=>{if(at(l))l[0]+=d;else l.unshift(d)};
 const gap=d=>{if(at(r))r[0]+=100*d};
 if(q===1){
  let x=at(l);
  if(!x){l.unshift(1,2);return [0,4,1]}
  l.shift();
  if(x===1){inc(3);l.unshift(1);return [0,10,0]}
  let y=at(r);if(y>0&&y<100)r.shift();else y=0;
  r.unshift(100*(x-2)+3+y);return [1,x+7,0];
 }
 check(q===0,"phase");
 let x=at(r),g=x?Math.floor(x/100):Infinity,m=x%100;
 if(g===0){
  r.shift();
  if(m>=2){if(m>2)r.unshift(m-2);l.unshift(1);return [0,2,0]}
  gap(-1);inc(2);return [0,4,0];
 }
 if(g===1){
  r.shift();let k=at(l);if(k)l.shift();
  if(m>1)r.unshift(100*k+m-1);else gap(k);
  return [1,k+10,0];
 }
 if(g===2||g===3){
  check(g!==3||m!==1,"unsafe E0 query");r.shift();
  if(m>1)r.unshift(m-1);inc(g+1);
  return [0,g===2?3:8,0];
 }
 gap(-4);inc(1);return [1,8,0];
}
function initial(extra=0){
 return {L:[1,2],R:[3,603,203,...rep([203,303],2),V("U",rep([203,303],11)),...rep([203,303],2+11*extra),...rep([503],7),V("D",rep([503],36)),...rep([503],8+36*extra),203,306,103,503,903,206]};
}
function material(a,n){return a.flatMap(x=>variable(x)?rep(x.block,n):[x])}
function normalized(a){
 a=[...a];
 for(let j=0;j<a.length;j++){
  if(!variable(a[j]))continue;
  while(j+1<a.length&&!variable(a[j+1])&&a[j+1]===a[j].block[0]){
   let x=a[j+1],w=a[j];a[j]=x;a[j+1]=V(w.id,[...w.block.slice(1),x]);j++;
  }
 }
 return a;
}
function replay(cert){
 check(cert.version===1&&cert.table==="1RB0RF_1RC0LB_0RD1RA_1LD0RE_---1LF_1LB1RA","wrong table");
 for(const c of cert.caps){
  check(c.side===0||c.side===1,"cap side");
  let a=[...c.prefix,...c.input,-1],b=[...c.frame,-1],q=c.s,cost=0,roots=0;
  check(c.macros>0&&c.cost>0&&c.input.length>0&&c.output.length>0,"cap data");
  for(let i=0;i<c.macros;i++){let [z,k,h]=c.side?macro(q,b,a):macro(q,a,b);q=z;cost+=k;roots+=h}
  check(q===c.s&&cost===c.cost&&roots===0,"cap phase/cost");
  check(same(a,[...c.prefix,-1])&&same(b,[...c.frame,...c.output,-1]),"protected cap result");
 }
 let {L,R}=initial(),a=[L,R],q=0,roots=0,baseCost=0,varCost=0,baseMacros=0,varMacros=0;
 for(let h of cert.schedule){
  if(h[0]==="one"){
   check(Number.isInteger(h[1])&&h[1]>0,"one count");
   for(let i=0;i<h[1];i++){let [z,k,t]=macro(q,a[0],a[1]);q=z;baseCost+=k;roots+=t;baseMacros++}
  }else if(h[0]==="rotate"){
   let [_,side,j,n]=h,w=a[side];check(side===0||side===1,"rotation side");
   for(let k=0;k<n;k++,j++){
    let p=w[j],x=w[j+1];check(variable(p)&&!variable(x)&&x===p.block[0],"invalid rotation");
    w[j]=x;w[j+1]=V(p.id,[...p.block.slice(1),x]);
   }
  }else if(h[0]==="pump"){
   let c=cert.caps[h[1]],source=a[c.side],target=a[1-c.side],j=c.prefix.length,f=c.frame.length;
   check(q===c.s&&same(source.slice(0,j),c.prefix)&&same(target.slice(0,f),c.frame),"pump frame");
   check(variable(source[j])&&source[j].id===c.id&&same(source[j].block,c.input),"pump input");
   source.splice(j,1);target.splice(f,0,V(c.id,c.output));varCost+=c.cost;varMacros+=c.macros;
  }else throw Error("unknown instruction");
 }
 let target=initial(1);
 check(q===0&&same(normalized(a[0]),normalized(target.L))&&same(normalized(a[1]),normalized(target.R)),"symbolic endpoint");
 check(same({roots,baseMacros,varMacros,baseCost,varCost},cert.epoch),"epoch totals");
 // Exact entry using independent primitive zipper, not the macro orbit.
 let table=cert.table.replaceAll("_","").match(/.../g),l=[],r=[],state=0;
 for(let i=0;i<19533;i++){
  let b=l[0]||0,z=table[2*state+b];check(z!=="---","entry hole");
  let w=+z[0],next=z.charCodeAt(2)-65;
  if(z[1]==="R"){l=[r[0]||0,w,...l.slice(1)];r=r.slice(1)}
  else{l=l.slice(1);r.unshift(w)}
  state=next;
 }
 const I=initial(),lb=material(I.L,0).map(k=>"1".repeat(k)).join("0"),rb=material(I.R,0).map(x=>"0".repeat(Math.floor(x/100))+"1".repeat(x%100)).join("");
 const trim=x=>x.replace(/0+$/,"");
 check(state===0&&trim(l.slice(1).join(""))===lb&&trim((l[0]||0)+r.join(""))===rb,"primitive entry");
 return {entry:19533,entryZipper:{l:l.join(""),r:r.join("")},roots,baseMacros,varMacros,baseCost,varCost,uniqueCaps:cert.caps.length,instructions:cert.schedule.length};
}
if(typeof require!=="undefined"&&require.main===module){
 let cert=require("./lf1lb156_epoch_certificate.json");console.log(replay(cert));
}
module.exports={macro,replay,initial,material,normalized};
