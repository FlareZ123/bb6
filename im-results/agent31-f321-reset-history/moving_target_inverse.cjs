'use strict';
// Moving-target inverse cylinders, exact BigInt implementation.
function mod(a,m){return ((a%m)+m)%m;}

function inv(a,m){if(m===1n)return 0n;let x=1n;for(let b=1n;b<m;b*=b===1n?2n:b){x=mod(x*(2n-a*x),m);}if(mod(a*x,m)!==1n)throw Error("inverse");return x;}

function* profiles(L){if(!Number.isSafeInteger(L)||L<2||L%2)throw Error("even L>=2");const q=[{p:0,S:0n,u:3n,v:4n,z:1n,f:0,initial:true}];while(q.length){const w=q.pop();if(w.p>=L){yield w;continue;}const t=1n<<BigInt(w.p);q.push({...w,p:w.p+1,S:w.S+1n,initial:false});q.push({p:w.p+2,S:w.S+6n,u:w.u+12n*t,v:w.v-(3n*w.S+6n)*t,z:w.z+3n*t,f:w.f+(w.initial?1:0),initial:w.initial});}}

function coverK(L,s){s=BigInt(s);const M=1n<<BigInt(L), out=new Set();for(const w of profiles(L)){const C=(7n*w.v-58n*w.u)/2n;out.add(mod((C-7n*w.z*s)*inv(21n*w.u,M),M));}return out;}

function target(k){k=BigInt(k);if(k<0n)throw Error("negative k");return ((1n<<(24n*k+25n))-42n*k-58n)/7n;}

function coverS(k,L){k=BigInt(k);if(BigInt(L)>24n*k+18n)throw Error("depth exceeds barrier");const M=1n<<BigInt(L),A=target(k),out=new Map();for(const w of profiles(L)){const q=1n<<BigInt(2*w.f);if((A+2n)%q)continue;const g=q>M?M:q;const rhs=(7n*w.v-58n*w.u)/2n-21n*w.u*k;if(rhs%g)continue;const m=M/g;let s=mod((rhs/g)*inv(7n*w.z/g,m),m);while(s%3n)s+=m;if(s<=A)out.set(`${s}/${3n*m}`,[s,3n*m]);}return [...out.values()];}

function phase(a,d){return a%2n===0n?(d%6n===1n||d%6n===2n):d%6n===5n;}

function literal(A,D,L){function dfs(a,d,p){if(!phase(a,d))return false;if(p>=L)return true;if(d>=3n&&d%2n===1n){const y=(d-3n)/2n;if(dfs(a+y+2n,y,p+1))return true;}if(a>=6n&&a%4n===2n&&d>=1n){const x=(a-6n)/4n;if(dfs(x,d+3n*x,p+2))return true;}return false;}return dfs(A,D,0);}

function selftest(){let tests=0;for(let k=0;k<=16;k++){const A=target(k);for(let L=2;L<=12;L+=2){const C=coverS(k,L),K=coverK(L,0);for(let j=0;j<64;j++){const s=j===0?0n:j===1?A-A%3n:3n*((BigInt(j)*104729n+BigInt(j*j*k)*8191n)%(A/3n+1n));const hit=C.some(([r,m])=>s>=r&&(s-r)%m===0n);const exact=literal(A,3n*A+1n-2n*s,L);if(hit!==exact)throw Error(`mismatch ${k}/${L}/${s}`);if(s===0n&&hit!==K.has(BigInt(k)%(1n<<BigInt(L))))throw Error("k mismatch");tests++;}}}return tests;}

module.exports={profiles,coverK,target,coverS,literal,selftest};
if(require.main===module){console.log('independent literal inverse comparisons:',selftest());const L=Number(process.argv[2]||12),k=BigInt(process.argv[3]||0);console.log('FarOne residue classes:',coverK(L,0).size,'of',String(1n<<BigInt(L)));const C=coverS(k,L);console.log('offset progressions:',C.length);if(process.argv.includes('--list'))for(const [r,m] of C)console.log(String(r),String(m));}
