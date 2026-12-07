function parse(s){return s.match(/.{3}/g).map(x=>x==="---"?-1:+x[0]*12+(x[1]==="R"?6:0)+x.charCodeAt(2)-65)}

function show(p){return p.map(x=>x<0?"---":`${x>=12?1:0}${x%12>=6?"R":"L"}${String.fromCharCode(65+x%6)}`).join("")}

function scan(p,limit){
 let l=0n,r=0n,a=0,q=0,h=0,rs=[],ls=[],rm=new Map(),lm=new Map();
 let mask=63;while(true){let m=mask;for(let i=0;i<6;i++)if(mask&(1<<i))for(let b=0;b<2;b++){let x=p[2*i+b];if(x<0||!(mask&(1<<(x%6)))){m&=~(1<<i);break}}if(m===mask)break;mask=m}
 for(let n=0;n<=limit;n++){
  let slot=2*q+a,x=p[slot];if(x<0)return ["hole",n,slot];
  if(mask&(1<<q))return ["state",n*64+mask];
  for(let [s,m,d] of [[rs,rm,true],[ls,lm,false]])while(s.length&&(d?s.at(-1).h>h:s.at(-1).h<h)){let e=s.pop();if(e.prev===undefined)m.delete(e.key);else m.set(e.key,e.prev)}
  let kr=((2n*r+BigInt(a))<<3n)+BigInt(q),kl=((2n*l+BigInt(a))<<3n)+BigInt(q);
  let e=rm.get(kr);if(e!==undefined)return ["cycle",e.n,n-e.n,true,e.h];e=lm.get(kl);if(e!==undefined)return ["cycle",e.n,n-e.n,false,e.h];
  if(n===limit)break;
  let er={key:kr,h,n,prev:rm.get(kr)},el={key:kl,h,n,prev:lm.get(kl)};rs.push(er);ls.push(el);rm.set(kr,er);lm.set(kl,el);
  let w=BigInt(x>=12?1:0);q=x%6;
  if(x%12>=6){l=2n*l+w;a=Number(r&1n);r>>=1n;h++}else{r=2n*r+w;a=Number(l&1n);l>>=1n;h--}
 }
 return ["open"]
}

function gram(k){return [0,(x,b)=>((x<<1)|b)&((1<<k)-1),x=>x]}

function rle(n,cap,mod){return [[0,[0]],([bit,rs],b)=>bit!==b?[b,[1,...rs.slice(0,n-1)]]:rs[0]===0?[bit,rs]:[b,[rs[0]<cap+mod-1?rs[0]+1:cap,...rs.slice(1)]],JSON.stringify]}

function blockRle(width,runs,cap,mod){
 return [[0,0,[]],([k,v,rs],b)=>{if(!k&&!rs.length&&!v&&!b)return [0,0,[]];let a=2*v+b;if(k+1<width)return [k+1,a,rs];if(rs.length&&rs[0][0]===a){let j=rs[0][1];return [0,0,[[a,j<cap+mod-1?j+1:cap],...rs.slice(1)]]}return [0,0,[[a,1],...rs.slice(0,runs-1)]]},JSON.stringify]
}

// Explicit asymmetric push tables are untrusted descriptors; the emitted
// FAR certificate is independently validated by FARReuse.lean.
function explicitPair(dl,dr){
 const asym=[dl,dr].map(tab=>{
  if(!Array.isArray(tab)||tab.length<2||tab.length%2||
    tab.some(x=>!Number.isInteger(x)||x<0||x>=tab.length/2))throw Error("bad explicit DFA");
  return [0,(s,b)=>tab[2*s+b],x=>x];
 });
 return {asym};
}

function learn(p,desc,limit=20000){
 const ds=desc.asym??[desc,desc],tab=ds.map(z=>[z[0]]),ids=ds.map(z=>new Map([[z[2](z[0]),0]])),D=[[],[]],edges=[[[[0,0]]],[[[0,0]]]],wait=[[[]],[[]]];
 const todo=[[0,0,0,0]],seen=new Set([0]);let failure=false,capped=false;
 function dfa(d,i,b){let j=D[d][i]?.[b];if(j!==undefined)return j;let y=ds[d][1](tab[d][i],b),k=ds[d][2](y);j=ids[d].get(k);if(j===undefined){j=tab[d].length;tab[d].push(y);ids[d].set(k,j);edges[d].push([]);wait[d].push([])}(D[d][i]??=[])[b]=j;return j}
 function add(q,b,l,r){if(failure||capped)return;let k=((2*q+b)*65536+l)*65536+r;if(seen.has(k))return;seen.add(k);todo.push([q,b,l,r]);if(p[2*q+b]<0)failure=true;if(todo.length>=limit)capped=true}
 function pop(c,e,j){let [q,b,l,r]=c,m=p[2*q+b],s=m%6,[bit,pre]=e;if(m%12>=6)add(s,bit,j,pre);else add(s,bit,pre,j)}
 function addEdge(d,x,b,pre){let es=edges[d][x];if(es.some(e=>e[0]===b&&e[1]===pre))return;let e=[b,pre];es.push(e);for(let [c,j] of wait[d][x]){pop(c,e,j);if(failure||capped)return}}
 for(let i=0;i<todo.length&&!failure&&!capped;i++){
   let c=todo[i],[q,b,l,r]=c,m=p[2*q+b];if(m<0){failure=true;break}let w=m>=12?1:0,d=m%12>=6?0:1,x=d?r:l,j=dfa(d,x,w);addEdge(d,j,w,x);
   let z=d?l:r;wait[1-d][z].push([c,j]);for(let e of edges[1-d][z]){pop(c,e,j);if(failure||capped)break}
 }
 if(failure||capped)return null;
 return {edges,pushes:tab.map((t,d)=>t.map((_,k)=>[D[d][k]?.[0]??0,D[d][k]?.[1]??0])),seen:todo}
}

function baseSpecs(){let specs=[];for(let k=1;k<=10;k++)specs.push(["gram",k]);let x=[];for(let n=1;n<=4;n++)for(let c=1;c<=4;c++)for(let m=1;m<=4;m++)x.push(["rle",n,c,m]);x.sort((a,b)=>a[1]*(a[2]+a[3]-1)-b[1]*(b[2]+b[3]-1)||a[1]-b[1]||a[2]-b[2]||a[3]-b[3]);return specs.concat(x)}

function extraSpecs(){let x=[];for(let w=2;w<=6;w++)for(let n=1;n<=5;n++)for(let c=1;c<=4;c++)for(let m=1;m<=5;m++)x.push(["blockRle",w,n,c,m]);return x.sort((a,b)=>a[1]*a[2]*(a[3]+a[4]-1)-b[1]*b[2]*(b[3]+b[4]-1)||a[1]-b[1]||a[2]-b[2]||a[3]-b[3]||a[4]-b[4])}

function far(p,specs,limit=20000){const descs={gram,rle,blockRle};for(const spec of specs){let cert=learn(p,descs[spec[0]](...spec.slice(1)),limit);if(cert)return {spec,cert}}return null}

function enumerate(limit=10000){const root=parse("1RB0LF1RC1RA0RD0RB1LE---0LA------1LA"),target="1RB0LF1RC1RA0RD0RB1LE---0LA1LE1RD1LA",stats={},open=[];let maxQuery=0;
 function visit(p){let t=show(p);if(t===target){stats.target=(stats.target||0)+1;return ["target"]}let v=scan(p,limit),holes=p.filter(x=>x<0).length;if(v[0]==="hole"){maxQuery=Math.max(maxQuery,v[1]);if(holes===1){stats.last=(stats.last||0)+1;return ["last",v[1],v[2]]}stats.split=(stats.split||0)+1;let kids=[];for(let x=0;x<24;x++){let c=p.slice();c[v[2]]=x;kids.push(visit(c))}return ["split",v[1],v[2],kids]}stats[v[0]]=(stats[v[0]]||0)+1;if(v[0]==="open"){open.push(t);return ["open",t]}return v}
 return {tree:visit(root),stats,maxQuery,open}
}

module.exports={parse,show,scan,gram,rle,blockRle,explicitPair,learn,baseSpecs,extraSpecs,far,enumerate};
