// Bulk exact run-length accelerator. Counts checked as safe JS integers; total cost is BigInt.
class Stack {
 constructor(a=[]){this.a=[];for(let i=a.length-1;i>=0;i--)this.push(a[i])}
 get(i=0){for(let j=this.a.length-1;j>=0;j--){let [v,n]=this.a[j];if(i<n)return v;i-=n}return Infinity}
 count(){return this.a.at(-1)?.[1]??0}
 pop(n=1){while(n){let p=this.a.at(-1);if(!p)throw Error("pop empty");if(p[1]>n){p[1]-=n;return}n-=p[1];this.a.pop()}}
 push(v,n=1){if(!n)return;if(!Number.isSafeInteger(n)||n<0)throw Error("count overflow");let p=this.a.at(-1);if(p&&p[0]===v){p[1]+=n;if(!Number.isSafeInteger(p[1]))throw Error("count overflow")}else this.a.push([v,n])}
 dec(k){if(this.a.length){let v=this.get();this.pop();this.push(v-k)}}
 values(){let a=[];for(let i=this.a.length-1;i>=0;i--){let[v,n]=this.a[i];for(let j=0;j<n;j++)a.push(v)}return a}
}
function advance(f,s,bulk=true){let {m,L,R}=s,a=R.get(),b=R.get(1),g=L.get(),c=0,d=0;
 if(m===0){
 if(bulk&&a===2&&b===1){let z=R.a.at(-2)?.[1]??0;let k=Math.floor(z/2);if(k>0){R.pop(1+2*k);R.push(2);L.push(3,k);if(!Number.isSafeInteger(6*k))throw Error("unsafe cost");return {cost:6*k,delta:4*k,steps:k}}}
 if(b===Infinity){if(a===1){s.m=1;R.pop();R.push(1);R.push(2);c=6}else{L.push(a-2);R.pop();R.push(1,2);c=a+5;d=a-1}}
 else if(b===1){R.pop(2);if(R.a.length)R.dec(-1);else R.push(1);L.push(a+1);c=a+4;d=a+2}
 else{R.pop(2);R.push(b-1);R.push(1);L.push(a-1);c=a+8;d=a}
 }else{
 if(bulk&&g===3&&a===2){let n=L.count();L.pop(n);R.pop();R.push(1,2*n);R.push(2);if(!Number.isSafeInteger(4*n))throw Error("unsafe cost");return {cost:4*n,delta:-4*n,steps:n}}
 if(g===0){L.pop();s.m=0;c=3;d=-1}
 else if(g===1){L.pop();let t=L.get();if(t===0)return {halt:3};switch(f){
 case"0RB":L.dec(-1);s.m=0;c=7;d=-1;break;
 case"0RE":L.dec(1);R.dec(1);R.push(2);s.m=0;c=5;d=-3;break;
 case"1LB":if(t===1){L.pop();L.dec(-3);s.m=0;c=9;d=-1}else{L.dec(1);R.dec(1);R.push(2);s.m=0;c=7;d=-3}break;
 case"1LA":if(t===1){L.pop();s.m=1}else{L.dec(2);s.m=0}R.dec(1);R.push(1);R.push(s.m?2:1);c=4;d=-4;break;
 case"1RA":L.dec(1);L.push(0);R.dec(1);R.push(1);s.m=0;c=4;d=-2;break;
 case"0RA":R.dec(1);R.push(1);s.m=0;c=4;d=-2;break;
 default:throw Error(f)
 }}
 else if(g===2){L.pop();let k=L.get()===1?L.count():0;if(k)L.pop(k);let t=L.get();R.dec(1);R.push(1,k);if(t===0){L.pop();if(L.get()===0){L.pop();s.m=1}else{L.dec(1);s.m=0}R.push(2);R.push(s.m?2:1);d=-5-2*k;c=9+4*k}else{if(t===2){L.pop();s.m=1}else{L.dec(3);s.m=0}R.push(1,2);R.push(s.m?2:1);d=-6-2*k;c=8+4*k}}
 else if(g===3){L.pop();R.dec(1);R.push(1);R.push(2);c=4;d=-4}
 else{L.dec(4);R.dec(1);R.push(1,2);s.m=0;c=4;d=-4}
 }
 if(!Number.isSafeInteger(c)||!Number.isSafeInteger(d))throw Error("unsafe cost");
 return {cost:c,delta:d,steps:1};
}
function root(){return {m:1,L:new Stack([2,0,2]),R:new Stack([2,1])}}
function scan(f,n){let s=root(),t=root(),cost=32n,gate=0,maxblocks=0,steps=0n,first=[];
 for(let i=0;i<n;i++){
 let g=s.m===1&&s.L.get()===1;if(g){gate++;if(first.length<20)first.push([cost.toString(),s.L.get(1)])}
 let x=advance(f,s);if(x.halt)return {f,halt:(cost+BigInt(x.halt)+1n).toString(),i,first};
 if(i<10000){let ct=0,dt=0;for(let j=0;j<x.steps;j++){let y=advance(f,t,false);ct+=y.cost;dt+=y.delta}if(ct!==x.cost||dt!==x.delta||s.m!==t.m||JSON.stringify(s.L.a)!==JSON.stringify(t.L.a)||JSON.stringify(s.R.a)!==JSON.stringify(t.R.a))throw Error("bulk mismatch "+f+" "+i)}
 cost+=BigInt(x.cost);steps+=BigInt(x.steps);maxblocks=Math.max(maxblocks,s.L.a.length+s.R.a.length);
 }
 return {f,cost:cost.toString(),steps:steps.toString(),gate,maxblocks,first,state:[s.m,s.L.a,s.R.a]};
}
module.exports={Stack,advance,root,scan};
if(require.main===module)for(const f of ["0RB","0RE","1LB","1LA","1RA","0RA"])console.log(JSON.stringify(scan(f,Number(process.argv[2]||1000000))));
