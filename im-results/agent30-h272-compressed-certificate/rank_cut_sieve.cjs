// Exact finite H272 rank-cut sieve. Number arithmetic is bounded by 2^53;
// all configurations, Cantor integers, and terminal simulations use BigInt.
const n=44,h=14,C=7n*4n**44n-4n**14n,L=2166395068749415480603705096n,H=2166395068749415480838585835n;
const mod=(a,m)=>(a%m+m)%m;
const pow2=Array.from({length:n},(_,i)=>2**i);
const bit=(x,i)=>Math.floor(x/pow2[i])%2;
function cantor(m,len=n){let v=0n;for(let i=0;i<len;i++)if(bit(m,i))v+=4n**BigInt(i);return v}
function pair(s,A){
 const a=A-6n,b=s-a;if(a<6n||a%2n||b<1n||b%2n!==1n)return null;
 let e,d,c;
 if(b>a+3n){const a1=2n*a+6n,b1=b-a-3n;if(b1<=a1+3n)return null;e=0;d=6n;c=0n;}
 else if(b>=5n&&b!==a+1n&&b!==a+3n){
  if(s%4n===3n){const a1=a-b+11n,b1=2n*b-4n;if(b1<=a1+3n)return null;e=1;d=10n;c=10n;}
  else {const a1=a-b+19n,b1=2n*b-8n;if(b1<=a1+3n)return null;e=1;d=14n;c=26n;}
 }else return null;
 return {e,s:s+d,A:4n*A-2n*BigInt(e)*s+c};
}
function outcome(S,A){
 let a=A-6n,b=S-a,w="";
 for(let i=0;i<10000;i++){
  const R=a+b;
  if(R>=L&&R<=H&&((a===6n&&R%4n===3n)||(a===22n&&R%4n===0n)))return {type:"basin",a:String(a),b:String(b),rank:String(R),steps:i,word:w};
  if(b===a+3n)return {type:"halt",a:String(a),b:String(b),rank:String(R),steps:i,word:w};
  if(a>=14n&&mod(a,4n)===2n&&b===2n*a+18n)return {type:"ray",a:String(a),b:String(b),rank:String(R),steps:i,word:w};
  if(R>H)return {type:"escaped",a:String(a),b:String(b),rank:String(R),steps:i,word:w};
  let l,ap,bp;
  if(b>a+3n){l="D";ap=2n*a+6n;bp=b-a-3n;}
  else if(b===1n){if(a%4n===2n){l="A";ap=6n;bp=a+7n}else{l="B";ap=22n;bp=a-2n}}
  else if(b===3n){if(a%4n===2n){l="C";ap=6n;bp=a+13n}else{l="E";ap=a+8n;bp=2n}}
  else if(b%2n){if(b===a+1n){l="F";ap=6n;bp=a+b+2n}else if(mod(a-b+5n,4n)===2n){l="U";ap=a-b+11n;bp=2n*b-4n}else{l="V";ap=a-b+19n;bp=2n*b-8n}}
  else{if(mod(a-b,4n)===2n){l="W";ap=6n;bp=a+b+7n}else{l="X";ap=22n;bp=a+b-2n}}
  a=ap;b=bp;w+=l;
 }
 return {type:"cap",word:w};
}
function run(eps){
 const S=C+BigInt(eps),mask=2**h-1,leaves=[],uniq=new Map();
 let visits=0,valid=0,peak=0,tm=Date.now();
 const phases=Array.from({length:n},(_,j)=>((eps-2*(j+1))%4+4)%4);
 const ds=phases.map(x=>x===3?10:14),cs=phases.map(x=>x===3?10:26);
 function verify(gm,k,fm,em){
  const A=14n*cantor(fm)-2n*cantor(gm,h)+BigInt(k);
  let s=S,a=A;const row={gm,k,fm,em,A:String(A),forward:false,backward:false};
  leaves.push(row);
  for(let i=n-1;i>=0;i--){const p=pair(s,a);if(!p||p.e!==bit(fm,i))return;s=p.s;a=p.A;}
  row.forward=true;row.outcome=outcome(S,A);s=S;a=A;
  for(let j=0;j<n;j++){
   const e=bit(em,j),d=BigInt(e?ds[j]:6),c=BigInt(e?cs[j]:0),sp=s-d,aa=a+2n*BigInt(e)*sp-c;
   if(aa%4n)return;
   let ap=aa/4n,p=pair(sp,ap);if(!p||p.e!==e||p.s!==s||p.A!==a)return;
   s=sp;a=ap;
  }
  row.backward=true;valid++;uniq.set(String(A),{A:String(A),a:String(A-6n),b:String(S-A+6n),...row.outcome});
 }
 function dfs(j,carry,v,hist,gm,k,fm,em){
  visits++;peak=Math.max(peak,j);
  if(!Number.isSafeInteger(carry)||Math.abs(carry)>10000)throw Error("carry bound");
  if(carry%2!==0)return;
  if(j===n){verify(gm,k,fm,em);return;}
  const delayed=j>=h?(hist>>(h-1))&1:0;
  for(let e=0;e<=1;e++)for(let g=0;g<=(j<h?1:0);g++){
   const v1=v+(e?ds[j]:6),D=e?(-2*eps+2*v1+cs[j]):0;
   const x=carry-D-2*delayed-2*g,f=x%4===0?0:1;
   if(j>=n-h&&f!==bit(gm,j-(n-h)))continue;
   dfs(j+1,(x+14*f)/4,v1,((hist<<1)|e)&mask,gm+g*pow2[j],k,fm+f*pow2[j],em+e*pow2[j]);
  }
 }
 for(let k=-10;k<=20;k+=2)dfs(0,k,0,0,0,k,0,0);
 return {eps,visits,leaves:leaves.length,forward:leaves.filter(x=>x.forward).length,valid,unique:[...uniq.values()],rows:leaves,peak,ms:Date.now()-tm};
}
module.exports={run};
if(require.main===module)for(const e of process.argv.length>2?process.argv.slice(2).map(Number):[1,3,5,7,9,11,13]){if(e<1||e>13||e%2!==1)throw Error("epsilon");console.log(JSON.stringify(run(e)));}
