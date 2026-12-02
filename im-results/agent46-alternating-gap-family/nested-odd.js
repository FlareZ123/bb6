function join(...parts){let O=[];for(const P of parts)for(const [s,n] of P){if(n<0n)throw Error("negative run");if(n===0n)continue;let z=O[O.length-1];if(z&&z[0]===s)z[1]+=n;else O.push([s,n])}return O}

function classify(G){if(!G)return "halt";if(G[0][0]>=3)return "odd";if(G[0][0]===2&&G[0][1]===1n&&G[1]?.[0]===0&&G[1][1]===1n)return "even";throw Error("bad output parity prefix")}

function prefix(G){let i=0,n=0n;if(G[0]?.[0]===3){n=G[0][1];i++}if(G[i]?.[0]===2&&G[i][1]===1n&&G[i+1]?.[0]===0&&G[i+1][1]===1n&&G[i+2]&&G[i+2][0]>0)return {n,i,g:G[i+2][0],m:G[i+2][1],U:G.slice(i+3)};return null}

function min(a,b){return a<b?a:b}

function addGates(dst,src){for(const [k,v] of Object.entries(src))dst[k]=(dst[k]||0n)+v}

function oddPrefix(f,G,L,step,stats,depth=0){
 let r=0n,cost=0n,gates={};stats.depth=Math.max(stats.depth,depth);
 while(r<L){
  if(stats.calls>=stats.budget)return {G,r,cost,gates,stop:"budget"};
  const p=prefix(G);
  if(p&&p.g===3&&p.m>=3n&&L-r>=5n){
   const cap=min(p.m/3n,(L-r)/5n);
   const inner=oddPrefix(f,p.U,cap,step,stats,depth+1);
   const k=inner.r;
   if(k>0n){
    G=join([[3,p.n+6n*k],[2,1n],[0,1n],[3,p.m-3n*k]],inner.G);
    r+=5n*k;cost+=inner.cost+k*(50n*p.n+10n*p.m+254n)+135n*k*(k-1n);
    addGates(gates,inner.gates);stats.wraps++;stats.wrapped+=5n*k;
    if(inner.stop==="budget")return {G,r,cost,gates,stop:"budget"};
    continue;
   }
   if(inner.stop==="budget")return {G,r,cost,gates,stop:"budget"};
  }
  if(p){
   const k=min(BigInt(p.g),L-r),tail=join([[p.g,p.m-1n]],p.U);
   G=join([[3,p.n+k],[2,1n],[0,1n],[p.g-Number(k),1n]],tail);
   cost+=10n*p.n*k+5n*k*(k-1n)+35n*k;r+=k;stats.countdowns++;continue;
  }
  stats.calls++;const q=step(f,G),kind=classify(q.G);
  if(kind!=="odd")return {G,r,cost,gates,stop:kind};
  G=q.G;r++;cost+=q.cost;if(q.gates)addGates(gates,q.gates);else if(q.gate!==null)gates[q.gate]=(gates[q.gate]||0n)+1n;
 }
 return {G,r,cost,gates,stop:"limit"};
}

function driveOdd(f,target,step,budget=1000000,maxEven=1000000){
 let G=[[2,1n],[0,1n],[2,1n]],n=0n,cost=32n,gates={},even=0,stats={calls:0,budget,depth:0,wraps:0,wrapped:0n,countdowns:0},maxOdd=0n,events=[],halt=false;
 while(n<target&&even<maxEven&&stats.calls<budget){
  let r=oddPrefix(f,G,target-n,step,stats);
  G=r.G;n+=r.r;cost+=r.cost;addGates(gates,r.gates);if(r.r>maxOdd)maxOdd=r.r;
  if(r.stop==="budget"||r.stop==="limit")break;
  const q=step(f,G);stats.calls++;cost+=q.cost;if(q.gates)addGates(gates,q.gates);else if(q.gate!==null)gates[q.gate]=(gates[q.gate]||0n)+1n;
  if(!q.G){halt=true;break}
  if(classify(q.G)!=="even")throw Error("expected even");
  G=q.G;n++;even++;
  if(events.length<20||even%1000===0)events.push({even,n,odd:r.r,blocks:G.length,head:G.slice(0,6),tail:G.slice(-6)});
 }
 return {f,n,cost,G,gates,even,stats,maxOdd,events,halt};
}

module.exports={join,classify,prefix,oddPrefix,driveOdd};
