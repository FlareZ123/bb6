'use strict';
// H369Separator.lean is the specification; ordinary clock excludes the halt query.
// Local prefix blocks are exact when neither side reads its opaque -1 marker.
// H369Frames.lean proves the corresponding arbitrary-tail composition rule.
const A=0,B=1,C=2,D=3,E=4,F=5,W=-1;
function step(q,L,U){
  const a=L[0],x=U[0],y=U[1],l=L.slice(1),u=U.slice(1),v=U.slice(2);
  if(q===A){if(U.length)throw Error('A invariant');return [D,L,[1],3]}
  if(q===B||q===D){
    if(a===undefined)return [E,[],U,5];
    if(a===0)return [D,l,[1,...U],2];
    if(a===1)return [D,l,[2,...U],3];
    if(a===2)return [D,l,[3,...U],4];
    if(a===4)return [C,[0,0,...l],U,5];
    if(a===5)return [C,[0,1,...l],U,5];
    throw Error('left alphabet '+a);
  }
  if(q===C){
    if(x===undefined)return [A,L,[],2];
    if(x===0)return [D,L,y===undefined?[]:[y+1,...v],1];
    if(x===1)return [E,L,u,4];
    return [D,L,[1,x-2,...u],5];
  }
  if(q===E){
    if(x===undefined)return [A,[1,...L],[],1];
    if(x===0)return [F,[1,...L],u,1];
    if(x===1)return [C,[4,...L],u,2];
    if(x===2)return [E,[1,...L],u,3];
    return [D,L,[2,1,x-3,...u],7];
  }
  if(q===F){
    if(x===undefined)return [D,L,[2],5];
    if(x===0)return null;
    if(x===1)return [C,[0,...L],u,2];
    if(x===2){
      if(y===undefined)return [A,[2,...L],[],4];
      if(y===0)return [F,[2,...L],v,4];
      if(y===1)return [C,[5,...L],v,5];
      if(y===2)return [E,[2,...L],v,6];
      return [D,[2,...L],[1,y-3,...v],7];
    }
    return [D,L,[2,x-3,...u],5];
  }
  throw Error('bad mode');
}
function ready(q,L,U){
  if(q===B||q===D)return L[0]!==W;
  if(U[0]===W)return false;
  if((q===C&&U[0]===0)||(q===F&&U[0]===2))return U[1]!==W;
  return true;
}
function split(a,K){return a.length>K?[a.slice(0,K).concat(W),a.slice(K)]:[a,[]]}
function join(a,t){
  if(a.at(-1)===W){if(!t.length)return a;return a.slice(0,-1).concat(t)}
  if(t.length)throw Error('lost suffix');return a;
}
function make(Ks,cacheLimit=300000){
  const caches=Ks.map(()=>new Map()),stats=Ks.map(()=>({calls:0,miss:0,max:0n,ops:0}));
  function block(level,q,L,U){
    const cache=caches[level],st=stats[level];st.calls++;
    const key=q+'|'+L.join(',')+'|'+U.join(',');let ans=cache.get(key);
    if(ans)return ans;
    st.miss++;let n=0n,c=0n,ops=0;
    while(ops<100000&&ready(q,L,U)){
      if(level===0){
        const z=step(q,L,U);if(!z){q=-1;break}
        c+=BigInt(z[3]);[q,L,U]=z;n++;
      }else{
        const [l,lt]=split(L,Ks[level-1]),[u,ut]=split(U,Ks[level-1]);
        const [s,x,y,nn,cc]=block(level-1,q,l,u);
        q=s;L=join(x,lt);U=join(y,ut);n+=nn;c+=cc;
        if(q<0)break;if(nn===0n)throw Error('zero child '+key);
      }
      ops++;if(q===A)break;
    }
    ans=[q,L,U,n,c];if(n===0n&&q!==-1)throw Error('zero block '+key);
    st.ops+=ops;if(n>st.max)st.max=n;
    if(cache.size<cacheLimit)cache.set(key,ans);return ans;
  }
  function jump(q,L,U){
    const level=Ks.length-1,[l,lt]=split(L,Ks[level]),[u,ut]=split(U,Ks[level]);
    const [s,x,y,n,c]=block(level,q,l,u),xx=join(x,lt),yy=join(y,ut);
    if(xx.includes(W)||yy.includes(W))throw Error('opaque marker escaped');
    return [s,xx,yy,n,c];
  }
  return {jump,info:()=>stats.map((s,i)=>[Ks[i],s.calls,s.miss,String(s.max),s.ops,caches[i].size])};
}
function directReturn(L){let q=A,U=[],n=0n,c=0n;do{const z=step(q,L,U);if(!z)return [-1,L,U,n,c];[q,L,U]=z;n++;c+=BigInt(z[3]);}while(q!==A);return[q,L,U,n,c]}
function validate(){
  const m=make([2,4,8]),same=(a,b)=>a[0]===b[0]&&a[1].join()===b[1].join()&&a[2].join()===b[2].join()&&a[3]===b[3]&&a[4]===b[4];
  let L=[];
  for(let i=0;i<60;i++){
    const d=directReturn(L);let q=A,U=[],n=0n,c=0n;
    do{const z=m.jump(q,L,U);[q,L,U]=z;n+=z[3];c+=z[4]}while(q!==A&&q!==-1);
    if(!same(d,[q,L,U,n,c]))throw Error('direct mismatch at return '+i);
  }
  // Five-symbol alphabet alone cannot be a nonhalting invariant.
  const bad=directReturn([1,5,4,0,1,4]);
  if(bad[0]!==-1)throw Error('expected counterexample');
  console.log('alphabet counterexample',bad.map(x=>typeof x==='bigint'?String(x):x));
}
function main(){
  const goal=+(process.argv[2]||140),Ks=(process.argv[3]||'6,12,24,48,96,192').split(',').map(Number);
  if(!Number.isSafeInteger(goal)||goal<0||Ks.some((x,i)=>!Number.isSafeInteger(x)||x<2||(i&&x<=Ks[i-1])))throw Error('invalid args');
  validate();const m=make(Ks);let q=A,L=[],U=[],returns=0,n=0n,c=0n,blocks=0;
  const start=Date.now();while(returns<goal){
    const z=m.jump(q,L,U);[q,L,U]=z;n+=z[3];c+=z[4];blocks++;
    if(q===-1){console.log('HALT',String(n),String(c),L,U);break}
    if(q===A){returns++;if(returns<=15||returns%5===0||returns===goal)console.log('A',returns,String(n),String(c),L.join(''),JSON.stringify(m.info()),Date.now()-start);}
  }
  console.log(JSON.stringify({returns,blocks,macroSteps:String(n),ordinary:String(c),q,L,U,stats:m.info(),ms:Date.now()-start}));
}
if(require.main===module)main();module.exports={step,make,directReturn};
