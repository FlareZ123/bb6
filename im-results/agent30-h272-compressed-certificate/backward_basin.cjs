// Exact positive basin of an a=22 reset. All arithmetic is BigInt.
function basin(T,maxDef=1000000000n,maxRows=10000,maxSweep=10000) {
  const N=4n, MAX=1n<<92n, min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b, mod=(a,m)=>(a%m+m)%m;
  const MAP={D:[3n,-1n,2n,-3n],A:[12n,1n,0n,6n],B:[19n,1n,0n,-3n],C:[16n,1n,0n,10n],E:[7n,0n,0n,2n],F:[8n,1n,0n,2n],U:[7n,0n,2n,-4n],V:[11n,0n,2n,-8n],W:[13n,1n,0n,7n],X:[20n,1n,0n,-2n]};
  const NEED={D:[[-1n,2n,-4n]],A:[[0n,1n,-1n],[0n,-1n,1n]],B:[[0n,1n,-1n],[0n,-1n,1n]],C:[[0n,1n,-3n],[0n,-1n,3n]],E:[[0n,1n,-3n],[0n,-1n,3n]],F:[[0n,1n,-5n],[-1n,2n,-1n],[1n,-2n,1n]],U:[[0n,1n,-5n],[1n,-2n,-1n]],V:[[0n,1n,-5n],[1n,-2n,-1n]],W:[[1n,-2n,2n]],X:[[1n,-2n,2n]]};
  function letter(s,b){let a=s-b;if(a<6n||a%2n||b<1n)throw Error("bad invariant");if(b===a+3n)return null;if(b>a+3n)return "D";if(b===1n)return a%4n===2n?"A":"B";if(b===3n)return a%4n===2n?"C":"E";if(b%2n)return b===a+1n?"F":mod(a-b+5n,4n)===2n?"U":"V";return mod(a-b,4n)===2n?"W":"X"}
  function sweep(a0,s0){let s=s0,b=s0-a0,m=1n,lo=0n,hi=MAX,w="";function bound(alpha,beta,c){let v=alpha*s+beta*b+c,k=alpha+beta*m;if(v<0n)throw Error("guard");if(k>0n)lo=max(lo,s0-v/k);if(k<0n)hi=min(hi,s0+v/(-k))}
    for(let i=0;i<maxSweep;i++){bound(1n,-1n,-6n);bound(0n,1n,-1n);let l=letter(s,b);if(!l)return {halt:true,s,b,w,lo:s0,hi:s0};for(let f of NEED[l])bound(...f);
      let [d,x,y,c]=MAP[l]; b=x*s+y*b+c;s+=d;m=x+y*m;w+=l;
      if("ABCFWX".includes(l)){let a=s-b;if((a!==6n&&a!==22n)||m!==1n)throw Error("bad reset");lo+=mod(s0-lo,N);hi-=mod(hi-s0,N);if(lo>s0||hi<s0)throw Error("bad interval");return {a,s,w,lo,hi};}
    }return {cap:true,s,b,w}}
  let rows=[],good=1n,covered=0n,longest=[0n,0n],carry=1n,maxStride=0n,stop="limit",maxLen=0n;
  function rowAt(n){let lo=0,hi=rows.length;while(lo<hi){let mid=(lo+hi)>>1;if(rows[mid].hi<n)lo=mid+1;else hi=mid;}let r=rows[lo];if(!r||n<r.lo)throw Error("uncovered "+n);return r;}
  function get(n){if(n<0n)return false;if(n===0n)return true;let r=rowAt(n);return r.mask===null?r.good:r.mask[Number((n-r.lo)%r.d)];}
  function record(end){if(carry>longest[1]-longest[0]+1n)longest=[end-carry+1n,end];}
  for(let n=1n;n<=maxDef && rows.length<maxRows;){let s=T-4n*n, p=sweep(22n,s);if(p.cap){stop="sweep cap at "+n;break}let lo=n,hi=n,d=1n,w1=p.w,w2="",mask=null,rg=false;
    if(!p.halt){let low=p.lo,delta=p.s-s, valid=true;if(p.a===6n){let q=sweep(6n,p.s);if(q.cap||q.halt||q.a!==22n)valid=false;else{low=max(low,q.lo-delta);delta=q.s-s;w2=q.w;}}
      if(valid){if(delta<=0n||delta%4n)throw Error("stride");
      d=delta/4n; if(d>100000n){stop="large stride";break;}
      hi=min(maxDef,(T-low)/4n); if(hi<n)throw Error("interval");
      maxStride=max(maxStride,d);mask=[];
      for(let j=0n;j<d;j++)mask.push(get(n+j-d));
      let active=mask.slice(0,Number(min(hi-lo+1n,d)));
      rg=active.every(Boolean);if(rg||active.every(x=>!x))mask=null;
      }
    }
    const row={lo,hi,d,w1,w2,mask,good:rg};rows.push(row);let len=hi-lo+1n,cnt=rg?len:0n;
    if(mask){let ones=BigInt(mask.filter(Boolean).length),rest=Number(len%d);cnt=(len/d)*ones+BigInt(mask.slice(0,rest).filter(Boolean).length);}
    good+=cnt;covered=hi;maxLen=max(maxLen,len);
    if(rg){carry+=len;record(hi);}
    else if(mask===null){carry=0n;}
    else{let k=min(len,2n*d);for(let j=0n;j<k;j++){carry=mask[Number(j%d)]?carry+1n:0n;record(lo+j);}if(len>k){carry=0n;for(let j=len-1n;j>=0n&&mask[Number(j%d)];j--)carry++;record(hi);}}
    n=hi+1n;
  }
  function path(n){let out=[];if(!get(n))throw Error("not positive");while(n>0n){let r=rowAt(n);let q=(n-r.lo)/r.d+1n,e=n-q*r.d;if(e<0n||!get(e))throw Error("invalid exit");out.push({n,e,q,lo:r.lo,hi:r.hi,d:r.d,w:r.w1+r.w2});n=e;}return out;}
  let best=covered;while(best>0n&&!get(best))best--;
  return {rows,stats:{T,covered,rows:rows.length,good,longest,maxStride,maxLen,stop,best,pathLength:path(best).length},path};
}
module.exports={basin};
if(require.main===module){
const target=BigInt(process.argv[2]??'2166395068749415480946728244');
const r=basin(target,BigInt(process.argv[3]??'1000000000'),Number(process.argv[4]??'20000'));
const ser=x=>JSON.stringify(x,(_,v)=>typeof v==='bigint'?v.toString():v,2);
console.log(ser(r.stats));
if(process.argv[5]){const fs=require('node:fs');const n=process.argv[6]?BigInt(process.argv[6]):r.stats.best;fs.writeFileSync(process.argv[5],ser({stats:r.stats,path:r.path(n)}));}
}
