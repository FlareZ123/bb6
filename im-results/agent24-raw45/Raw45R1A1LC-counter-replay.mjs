#!/usr/bin/env node
// Independent exact primitive replay; finite tests are not the induction proof.
const cases=[
["defect","1RB1LC_1RC1RA_0RD0LE_1LD1RB_0LF1LE_0RC---"],
["triple","1RB1LC_1RC1RA_0RD0RE_1LD1RB_---0RF_0RC0LD"],
["gRA","1RB1LC_1RC1RA_0RD1RE_1LD1RB_---0LF_0RA1LF"],
["gRB","1RB1LC_1RC1RA_0RD1RE_1LD1RB_---0LF_0RB1LF"],
["gRD","1RB1LC_1RC1RA_0RD1RE_1LD1RB_---0LF_0RD1LF"]];
function run(s,z,n){let a=s.replaceAll("_","").match(/.../g);for(let i=0;i<n;i++){let[q,l,r]=z,b=l[0]||"0";if(!/[01]/.test(b))throw Error("read opaque frame: "+JSON.stringify({i,z}));let k=a[q*2+Number(b)];if(k==="---")throw Error("hole: "+JSON.stringify({i,z}));z=k[1]==="R"?["ABCDEF".indexOf(k[2]),(r[0]||"0")+k[0]+l.slice(1),r.slice(1)]:["ABCDEF".indexOf(k[2]),l.slice(1),k[0]+r]}return z}
function trim(z){return [z[0],z[1].replace(/0+$/,""),z[2].replace(/0+$/,"")]}
function eq(a,b,label){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(label+" "+JSON.stringify({a,b}))}
function t3(n){let t=0;for(let k=0;k<n;k++)t=2*t+6*k+8;return t}
function d3(n){let t=0;for(let k=0;k<n;k++)t=k===0?18:3*t+4*k+18;return t}
function tc(n,c){let t=0;for(let k=0;k<n;k++)t=2*t+2*k+c+2;return t}
function P(n){return [0,"1".repeat(n),""]}
let moves=0,epochs=0,packets=0;
for(const [name,s] of cases){
 eq(trim(run(s,[0,"",""],7)),P(4),name+" entry");
 if(name==="defect"){
  eq(trim(run(s,[0,"111","XY"],16)),[0,"011","XY"],"base reset");packets++;
  for(let k=0;k<=8;k++){
   if(k>0){eq(trim(run(s,[0,"1".repeat(2*k+3),"XY"],2*k+8)),[0,"111","1".repeat(2*k-2)+"01XY"],"reset k");packets++}
   eq(trim(run(s,[2,"1".repeat(2*k+3),"1XY"],2*k+8)),[0,k===0?"011":"111",k===0?"1XY":"1".repeat(2*k-1)+"01XY"],"C reset");packets++;
   let W="11".repeat(k)+"01",q=[0,W[0]+"11",W.slice(1)+"XY"];eq(trim(run(s,q,d3(k)+2)),[0,"X"+"1".repeat(2*k+4),"Y"],"count plus put");packets++;
   let N=2*k+4,c=N+14+d3(k);eq(trim(run(s,P(N),c)),P(N+4),"epoch");moves+=c;epochs++;
  }
 } else if(name==="triple"){
  for(let k=0;k<=8;k++){
   eq(trim(run(s,[0,"1111","011".repeat(k)+"111XY"],6*k+8)),[0,"1111","111".repeat(k)+"011XY"],"carry");packets++;
   eq(trim(run(s,[0,"1111","011".repeat(k)],6*k+12)),[0,"1111","111".repeat(k+1)],"overflow");packets++;
   let c=t3(k)+6*k+12;eq(trim(run(s,[0,"1111","111".repeat(k)],c)),[0,"1111","111".repeat(k+1)],"epoch");moves+=c;epochs++;
  }
 }else{
  let b=name==="gRB"?1:2,c=name==="gRA"?10:name==="gRB"?6:8;
  for(let k=0;k<=8;k++){
   let N=2*k+4;
   function epoch(N){let M=N-1,remaining=M-b,nd=Math.floor(remaining/2),odd=remaining%2;return {N:odd?M:M+4,c:(N-1)+c-b+tc(nd,c)+(odd?0:7)}}
   let e=epoch(N),e2=epoch(e.N),cost=e.c+e2.c;
   eq(e2.N,N+2,"growth width");
   eq(trim(run(s,P(N),cost)),P(N+2),"sweep epoch "+name+" "+N);moves+=cost;epochs++;
  }
 }
}
console.log(JSON.stringify({moves,epochs,packets}));
