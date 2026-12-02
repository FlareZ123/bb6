// Exact count-list macro for six literal tables; independent primitive comparison.
function macro(f,s){let {m,L,R}=s,L0=L.slice(),R0=R.slice();let a=R0[0],b=R0[1],g=L0[0]??Infinity,delta=0,cost=0;let push=x=>L0.unshift(x),pop=()=>L0.shift(),dec=(k)=>{if(L0.length)L0[0]-=k};if(m===0){
 if(R0.length===1){if(a===1){m=1;R0=[2,1];cost=6}else{push(a-2);R0=[1,1];delta=a-1;cost=a+5}}
 else if(b===1){R0.splice(0,2);if(R0.length)R0[0]++;else R0=[1];push(a+1);delta=a+2;cost=a+4}
 else{R0[0]=1;R0[1]--;push(a-1);delta=a;cost=a+8}
}else{
 if(g===0){pop();m=0;delta=-1;cost=3}
 else if(g===1){pop();let t=L0[0]??Infinity;if(t===0)return {halt:3};
 switch(f){
 case "0RB":dec(-1);m=0;delta=-1;cost=7;break;
 case "0RE":dec(1);R0[0]--;R0.unshift(2);m=0;delta=-3;cost=5;break;
 case "1LB":if(t===1){pop();dec(-3);m=0;delta=-1;cost=9}else{dec(1);R0[0]--;R0.unshift(2);m=0;delta=-3;cost=7}break;
 case "1LA":if(t===1){pop();m=1}else{dec(2);m=0}R0[0]--;R0.unshift(m?2:1,1);delta=-4;cost=4;break;
 case "1RA":dec(1);push(0);R0[0]--;R0.unshift(1);m=0;delta=-2;cost=4;break;
 case "0RA":R0[0]--;R0.unshift(1);m=0;delta=-2;cost=4;break;
 default:throw Error("unsupported variant "+f)}
 }
 else if(g===2){pop();let k=0;while(L0[0]===1){pop();k++}let t=L0[0]??Infinity;R0[0]--;for(let i=0;i<k;i++)R0.unshift(1);if(t===0){pop();if(L0[0]===0){pop();m=1}else{dec(1);m=0}R0.unshift(m?2:1,2);delta=-5-2*k;cost=9+4*k}else{if(t===2){pop();m=1}else{dec(3);m=0}R0.unshift(m?2:1,1,1);delta=-6-2*k;cost=8+4*k}}
 else if(g===3){pop();R0[0]--;R0.unshift(2,1);delta=-4;cost=4}
 else{dec(4);R0[0]--;R0.unshift(1,1);m=0;delta=-4;cost=4}
}return {m,L:L0,R:R0,delta,cost}}
function verify(f,limit){let tm=("1RB0LC0RC0RB1LD0RE0LE0LF1LA0LB"+f+"---").match(/.../g),a=new Uint8Array(100000),p=50000,q=0,l=p,r=p,i=0,steps=0,maxl=0,maxr=0,gate=0;function step(){let t=tm[2*q+a[p]];if(t==="---")throw Error("halt "+i);a[p]=+t[0];p+=t[1]==="R"?1:-1;q=t[2].charCodeAt(2)-65;l=Math.min(l,p);r=Math.max(r,p);i++}
for(;i<32;)step();let s={m:1,L:[2,0,2],R:[2,1]};function actual(){let L=[],R=[],z=0,n=0;for(let j=p-1;j>=l;j--){if(a[j]){L.push(z);z=0}else z++}for(let j=p;j<=r;j++){if(a[j])n++;else if(n){R.push(n);n=0}}if(n)R.push(n);return {m:a[p],L,R}}
function check(){let t=actual();if(q!==0||s.m!==t.m||s.L.join()!==t.L.join()||s.R.join()!==t.R.join())throw Error(JSON.stringify({f,i,s,t,q,p}));if(s.R.length===0||s.R[0]>3||s.R.slice(1).some(x=>x>2)||s.m===1&&s.R[0]<2)throw Error("domain "+i)}
check();while(i<limit){if(s.m===1&&s.L[0]===1)gate++;let t=macro(f,s);if(t.halt)throw Error("macro halt "+i);let p0=p;for(let j=0;j<t.cost;j++)step();if(p!==p0+t.delta)throw Error("delta "+i);s=t;check();maxl=Math.max(maxl,...s.L);maxr=Math.max(maxr,...s.R);steps++}return {f,i,steps,maxl,maxr,gate}}
const variants=["0RB","0RE","1LB","1LA","1RA","0RA"];
if(require.main===module)for(const f of variants)console.log(verify(f,Number(process.argv[2]||1000000)));
module.exports={macro,verify,variants};
