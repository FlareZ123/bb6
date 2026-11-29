// Exact finite regression of the arbitrary-tail packets and 100 successive epochs per table.
// This is a test, not a replacement for the universal packet derivation.
function check(){
const tables=["1RB1LB_1RC0LA_0RD1RE_1LD1RB_1RC---_------","1RB1LB_1RC0LA_0RD1RE_1LD1RB_0LD---_------","1RB1LB_1RC0LA_0RD1RE_1LD1RB_1RD---_------"];
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const assert=(h,msg)=>{if(!h)throw Error(msg)};
const tails=[[]];for(let n=1;n<=5;n++)for(let m=0;m<2**n;m++)tails.push(Array.from({length:n},(_,i)=>(m>>i)&1));
let checks=0;
for(let v=0;v<3;v++){
const tr=tables[v].replaceAll("_","").match(/.../g);
const run=(z,n)=>{for(let i=0;i<n;i++){let[q,l,r]=z,a=tr[2*q+(l[0]||0)];assert(a!=="---","undefined instruction");z=a[1]==="R"?["ABCDEF".indexOf(a[2]),[r[0]||0,+a[0],...l.slice(1)],r.slice(1)]:["ABCDEF".indexOf(a[2]),l.slice(1),[+a[0],...r]]}return z};
for(const l of tails){
assert(same(run([2,[0,1,...l],[]],4),[1,[1,1,...l],[1]]),"setup");
assert(same(run([2,[1,...l],v===2?[0,1]:[]],v===0?2:4),[2,[0,...Array(v===2?4:2).fill(1),...l],[]]),"end");
assert(same(run([1,[1],[1,0,...l]],3),[2,[1,1,1],[0,...l]]),"turn");
checks+=3;
for(const r of tails){
assert(same(run([1,[1,1,1,...l],r],2),[1,[1,...l],[1,0,...r]]),"left");
assert(same(run([2,[1,...l],[0,1,...(v===2?[0,1]:[]),...r]],v===0?2:4),[2,[1,...Array(v===2?4:2).fill(1),...l],r]),"right");
checks+=2;
}}
const phase=k=>[2,[0,...Array(4*k+2).fill(1)],[]];
let z=run([0,[],[]],2);assert(same(z,phase(0)),"blank entry");
for(let k=0;k<100;k++){z=run(z,v===1?12*k+17:8*k+13);assert(same(z,phase(k+1)),`epoch ${v}, ${k}`)}
}
return {checks,epochs:300,variants:tables};
}
console.log(JSON.stringify(check(), null, 2));
