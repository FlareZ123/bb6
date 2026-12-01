// Node.js 18+, exact modular construction and certificates.
function witness(){
const mod=(a,m)=>(a%m+m)%m;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function pow(a,e,m){let x=1n%m;a=mod(a,m);while(e){if(e&1n)x=x*a%m;a=a*a%m;e>>=1n}return x}
function inv(a,m){if(m===1n)return 0n;let x=1n,y=0n,b=m;while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error('nonunit');return mod(x,m)}
function factors(n){let out=[];for(let p=2n;p*p<=n;p+=(p===2n?1n:2n)){if(n%p)continue;let e=0;while(n%p===0n){n/=p;e++}out.push([p,e])}if(n>1n)out.push([n,1]);return out}
function order(a,m){let t=m;for(const [p] of factors(m))t=t/p*(p-1n);if(pow(a,t,m)!==1n)throw Error('nonunit');for(const [p] of factors(t))while(t%p===0n&&pow(a,t/p,m)===1n)t/=p;return t}
function geom(x,y,k,M){let a=1n,b=1n,g=0n;for(let i=k.toString(2).length-1;i>=0;i--){g=g*(a+b)%M;a=a*a%M;b=b*b%M;if((k>>BigInt(i))&1n){g=(x*g+b)%M;a=a*x%M;b=b*y%M}}return mod(g,M)}
function data(hist){let L=1n,d=0n,S=0n,rows=[];for(let j of hist){let A=1n<<j,C=d+L*(5n-2n*j);L*=A+3n;d=A*C;S+=j;rows.push({j,L,C,d,S})}return {L,d,S,B:d+5n*L,rows}}
function inspect(hist,k0){let {L,d,S,B,rows}=data(hist),u=order(2n,L),v=order(L-3n,L),t=u*v/gcd(u,v),M=2n*L*t,M0=M;while(M0%3n===0n)M0/=3n;let p=order(3n,M0),period=p*L*t/gcd(p,L*t);if(period%2n)period*=2n;let P=3n**k0;if((P+B)%(2n*L))throw Error('not integral');let m=(P+B)/(2n*L),N=k0*m-S,x=pow(2n,m,L),g=geom(x,L-3n,k0,L);if(k0%2n||g||m<4n*k0+2n||N<2n)throw Error('bad witness');for(let r of rows){if(mod(pow(2n,N+r.S,r.L)+r.d,r.L)!==0n)throw Error('bad prefix');if(N<BigInt((3n*r.L+(r.C<0n?-r.C:r.C)).toString(2).length))throw Error('small prefix');}if(m<BigInt((3n*L+3n).toString(2).length))throw Error('small final quotient');if(pow(3n,k0+period,M)!==pow(3n,k0,M)||period%(L*t))throw Error('bad period');return {hist,k0,L,d,S,B,t,M,M0,p,period,m,N,mModT:m%t,x,g,powerResidue:pow(3n,k0,M),rows};}
function repeated(s){
 const L=5n**s,t=4n*5n**(s-1n),B=7n*L-(1n<<(s+1n));
 let k=0n,M=5n,period=4n;
 while(pow(3n,k,M)!==pow(2n,s+1n,M))k++;
 for(let i=1n;i<s;i++){M*=5n;let target=pow(2n,s+1n,M),found=false;for(let a=0n;a<5n;a++){let test=k+a*period;if(pow(3n,test,M)===target){k=test;found=true;break}}if(!found)throw Error('digit lift');period*=5n;}
 if(period!==t||k%4n)throw Error('bad log');if(k===0n)k=t;
 const Q=5n**(s-1n),M2=2n*L*Q,g=gcd(k,Q),R=Q/g,mTarget=mod(((s+1n)/g)*inv(k/g,R),R);
 if((s+1n)%g)throw Error('gcd');
 let h=0n,hstep=1n;
 while(hstep<R){let q=hstep*5n,found=false;for(let a=0n;a<5n;a++){let H=h+a*hstep,z=pow(3n,k+t*H,M2);if((z+B)%(2n*L))throw Error('bad m');let m=mod((z+B)/(2n*L),q);if(m===mTarget%q){h=H;found=true;break}}if(!found)throw Error('no h lift');hstep=q;}
 const exponent=k+t*h,step=t*Q,z=pow(3n,exponent,2n*L*t),m=mod((z+B)/(2n*L),t);
 if((z+B)%(2n*L)||m%4n!==2n||mod(exponent*m-(s+1n),t))throw Error('repeated certificate');
 return {s,L,t,k,h,exponent,step,mModT:m};
}
return {examples:[inspect([6n,1n],390n),inspect([1n,1n,1n],1172n),inspect([3n,2n,5n],60n)],repeated:[3n,7n,11n,15n,19n,23n,27n,31n].map(repeated)};
}
console.log(JSON.stringify(witness(),(k,v)=>typeof v==="bigint"?v.toString():v,2));
