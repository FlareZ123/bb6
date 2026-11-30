// Exact #424 first-return clock and inverse. BigInt throughout.
"use strict";
const mod=(a,b)=>a%b;
function firstReturn(d) {
  if(d<0n) throw Error("negative fuel");
  let z=6n,S=0n,n=0n;
  while(true){
    const e=z%2n,y=3n*z/2n,w=3n-e,B=d-S;
    if(B>=w+y%2n){S+=w;z=y;n++;continue;}
    let type,value;
    switch(Number(z%4n)){
      case 0: if(B===0n)type="H";else if(B===1n)type="N";else {type="R";value=3n*y-17n;}break;
      case 1: if(B===1n)type="N";else {type="R";value=3n*y-15n;}break;
      case 2: if(B===0n)type="H";else if(B===2n)type="N";else {type="R";value=3n*y-(B===1n?20n:15n);}break;
      case 3: type="R";value=3n*y-17n;break;
    }
    return {type,value,n,z,S,B};
  }
}
function inverseReset(D){
  if(D<=0n)return null;
  let ans=null;
  for(const c of [15n,17n,20n]){
    if((D+c)%3n!==0n)continue;
    let y=(D+c)/3n;
    if(y<=6n)continue;
    const path=[y];
    while(y>6n&&y%3n!==2n){y=(2n*y+2n)/3n;path.push(y);}
    if(y!==6n)continue;
    const z=path[1],r=z%4n;
    let B;
    if(r===0n&&c===17n)B=2n;
    if(r===1n&&c===15n)B=2n;
    if(r===2n&&c===20n)B=1n;
    if(r===2n&&c===15n)B=3n;
    if(r===3n&&c===17n)B=1n;
    if(B===undefined)continue;
    let S=0n;
    for(let j=2;j<path.length;j++)S+=3n-path[j]%2n;
    if(ans!==null)throw Error("nonunique predecessor");
    ans=S+B;
  }
  return ans;
}
function upstream(d){
  let a=2n,c=0n;
  for(;;){
    c+=a/2n;a%=2n;
    if(a===0n){
      if(d===0n)return {type:"H"};
      if(d===1n){a=2n*c+1n;c=0n;d=0n;}
      else{a=2n*c+1n;c=1n;d-=2n;}
    }else{
      if(c%2n===0n){
        if(d===0n)return {type:"N"};
        if(d===1n)return {type:"R",value:3n*c+6n};
        a=3n*c+7n;d-=2n;c=0n;
      }else{
        if(d===0n)return {type:"R",value:3n*c+4n};
        a=3n*c+5n;d--;c=0n;
      }
    }
  }
}
function verify(){
  for(let d=0n;d<=128n;d++){
    const a=firstReturn(d),b=upstream(d);
    if(a.type!==b.type||a.value!==b.value)throw Error("forward mismatch "+d);
    if(a.type==="R"&&inverseReset(a.value)!==d)throw Error("inverse mismatch "+d);
  }
  let d=1n;const chain=[];
  for(let i=0;i<4;i++){
    const out=firstReturn(d);
    if(out.type!=="R"||inverseReset(out.value)!==d)throw Error("root mismatch");
    chain.push({d,...out});d=out.value;
  }
  if(chain[0].value!==7n||chain[1].value!==42n||chain[2].value!==16170n||chain[3].n!==6455n||d.toString().length!==1139)throw Error("root prefix mismatch");
  return chain;
}
module.exports={firstReturn,inverseReset,upstream,verify};
if(require.main===module)console.log(JSON.stringify(verify(),(_,x)=>typeof x==="bigint"?x.toString():x,2));
