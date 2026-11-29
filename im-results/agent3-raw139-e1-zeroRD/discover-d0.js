/* Exact untrusted candidate discovery for the literal Raw139 E1=0RD D0 family.
   This generator is not an acceptance oracle. Reproduce its ordered census
   with original replay.cpp, and check every selected leaf in Lean. */
function census(parent,limit=140){
 const p=parent.slice(),qh=new Int8Array(limit+1),hh=new Int16Array(limit+1),lh=[],rh=[],masks=Array.from({length:limit+2},(_,i)=>(1n<<BigInt(i))-1n);
 let counts={cycle:0,last:0,split:0,far:0,open:0,maxquery:0},opens=[];
 const DF=[];for(let d=1;d<=2;d++)for(let j=0;j<d**(2*d-1);j++){let x=j,dd=new Int8Array(2*d);for(let i=2*d-1;i>0;i--){dd[i]=x%d;x=Math.floor(x/d)}for(let rev=0;rev<=1;rev++)DF.push([d,dd,rev])}
 function far(){for(const [d,D,rev] of DF){let N=6*d+1,H=1<<(N-1),T=new Int32Array(2*N),rules=[];T[N-1]=T[2*N-1]=H;for(let b=0;b<2;b++)for(let l=0;l<d;l++)for(let q=0;q<6;q++){let a=p[2*q+b],dst=b*N+6*l+q;if(a===24){T[dst]=H;continue}let n=a>>2,w=a>>1&1,r=a&1;if(r!==rev)T[dst]=1<<(6*D[2*l+w]+n);else for(let j=0;j<d;j++)for(let x=0;x<2;x++)if(D[2*j+x]===l)rules.push([dst,x*N+6*j+n,w*N])}let change=true;while(change){change=false;for(let [dst,src,off] of rules){let v=T[src],nw=T[dst];while(v){let b=31-Math.clz32(v&-v);v&=v-1;nw|=T[off+b]}if(nw!==T[dst]){T[dst]=nw;change=true}}}let z=H,old;do{old=z;for(let i=0;i<N;i++)if(T[i]&z)z|=1<<i}while(old!==z);if(!(z&1))return true}return false}
 function run(t,q,h,l,r,holes){for(;t<=limit;t++){let lo=h,hi=h;for(let i=t-1;i>=0;i--){let zh=hh[i];if(zh<lo)lo=zh;if(zh>hi)hi=zh;if(qh[i]!==q)continue;let shift=h-zh;if(shift>=0&&rh[i]===r&&((lh[i]^l)&masks[zh-lo])===0n){counts.cycle++;return}if(shift<=0&&lh[i]===l&&((rh[i]^r)&masks[hi-zh+1])===0n){counts.cycle++;return}}let s=2*q+Number(r&1n),v=p[s];qh[t]=q;hh[t]=h;lh[t]=l;rh[t]=r;if(v===24){counts.maxquery=Math.max(counts.maxquery,t);if(holes===1){counts.last++;return}counts.split++;for(let w=0;w<2;w++)for(let dr=0;dr<2;dr++)for(let q2=0;q2<6;q2++){p[s]=4*q2+2*w+dr;let b=BigInt(w);if(dr)run(t+1,q2,h+1,(l<<1n)|b,r>>1n,holes-1);else run(t+1,q2,h-1,l>>1n,((r>>1n)<<2n)|(b<<1n)|(l&1n),holes-1)}p[s]=24;return}let b=BigInt(v>>1&1);if(v&1){l=(l<<1n)|b;r>>=1n;h++}else{r=((r>>1n)<<2n)|(b<<1n)|(l&1n);l>>=1n;h--}q=v>>2}if(far()){counts.far++;return}counts.open++;opens.push(p.slice())}
 run(0,0,0,0n,0n,p.filter(v=>v===24).length);
 if(counts.cycle+counts.last+counts.far+counts.open!==1+23*counts.split)throw Error('census cardinality');
 return {parent:p,limit,maxd:2,counts,open:opens,recipes:{},residual:[],processed:0};
}
function block(p,width,cap,mod,runs,flip,phase,lim=50000){
 const alpha=2**width,macros=new Map(),left=[[]],li=new Map([["[]",0]]),delta=new Map(),pred=[[]],pend=[new Set()],nodes=[["T"]],ni=new Map([["T",0]]),edges=[new Set()],copier=[new Set()],event=[];
 function macro(q,d,a){let key=(q*2+d)*alpha+a;if(macros.has(key))return macros.get(key);let h=d?0:width-1,seen=new Set();while(h>=0&&h<width){let k=(q*width+h)*alpha+a;if(seen.has(k)){macros.set(key,null);return null}seen.add(k);let v=p[2*q+((a>>h)&1)];if(v===24){macros.set(key,null);return null}a=(a&~(1<<h))|(((v>>1)&1)<<h);d=(v&1)^Number(flip);q=v>>2;h+=d?1:-1}let m=[q,d,a];macros.set(key,m);return m}
 function node(k){let s=k.join(",");if(ni.has(s))return ni.get(s);let j=nodes.length;ni.set(s,j);nodes.push(k);edges.push(new Set());copier.push(new Set());return j}
 function ctrl(l,q,d){return node(["c",l,q,d])}
 function add(s,a,t){let k=t*alpha+a;if(!edges[s].has(k)){edges[s].add(k);event.push([s,a,t])}}
 function copy(q,v){if(!copier[v].has(q)){copier[v].add(q);for(let k of [...edges[v]])add(q,k%alpha,Math.floor(k/alpha))}}
 function apply(l,b,q,w,v){let p=ctrl(l,q,0),x=node(["x",p,b]);add(x,w,v);add(p,b,x)}
 function push(l,a){let k=l*alpha+a;if(delta.has(k))return delta.get(k);let xs=left[l],ys;if(!xs.length&&!a)ys=[];else if(phase)ys=[[a,...(xs.length?xs[0].slice(0,runs-1):[])],((xs.length?xs[1]:0)+1)%mod];else if(xs.length&&xs[0][0]===a){let [s,n,m]=xs[0];ys=[[s,Math.min(cap,n+1),(m+1)%mod],...xs.slice(1)]}else ys=[[a,1,1%mod],...xs.slice(0,runs-1)];let str=JSON.stringify(ys);let j=li.get(str);if(j===undefined){j=left.length;li.set(str,j);left.push(ys);pred.push([]);pend.push(new Set())}delta.set(k,j);pred[j].push([l,a]);for(let key of pend[j]){let v=Math.floor(key/(6*alpha)),rem=key%(6*alpha),q=Math.floor(rem/alpha),w=rem%alpha;apply(l,a,q,w,v)}return j}
 push(0,0);add(0,0,0);copy(ctrl(0,0,1),0);
 for(let i=0;i<event.length;i++){if(i>=lim)return null;let [s,a,v]=event[i];for(let q of [...copier[s]])add(q,a,v);let k=nodes[s];if(k[0]!=="c")continue;let [,l,q,d]=k,m=macro(q,d,a);if(!m)return null;let [q2,d2,w]=m;if(d2)copy(ctrl(push(l,w),q2,1),v);else{let key=(v*6+q2)*alpha+w;if(!pend[l].has(key)){pend[l].add(key);for(let [l0,b] of pred[l])apply(l0,b,q2,w,v)}}}
 return [left.length,nodes.length,event.length]
}
function walk(p,lim=12000){let q=0,h=0,l=0n,r=0n,heads=[],mr=new Map(),ml=new Map(),mask=(1n<<32n)-1n;for(let n=0;n<=lim;n++){let s=2*q+Number(r&1n);if(p[s]===24)return ["hole",n,s];heads.push(h);let kr=q+":"+(l&mask)+":"+r,kl=q+":"+l+":"+(r&mask),i=mr.get(kr);if(i!==undefined&&h>=heads[i]){let lo=h;for(let j=i;j<n;j++)lo=Math.min(lo,heads[j]);if(heads[i]-lo<=32)return ["cycle",i,n-i,true,lo]}i=ml.get(kl);if(i!==undefined&&h<=heads[i]){let hi=h;for(let j=i;j<n;j++)hi=Math.max(hi,heads[j]);if(hi-heads[i]<32)return ["cycle",i,n-i,false,hi]}mr.set(kr,n);ml.set(kl,n);let v=p[s],b=BigInt(v>>1&1);if(v&1){l=(l<<1n)|b;r>>=1n;h++}else{r=((r>>1n)<<2n)|(b<<1n)|(l&1n);l>>=1n;h--}q=v>>2}return ["open"]}
const quick=[];for(let w of [2,3])for(let flip of [false,true])for(let [c,m,r,ph] of [[1,1,1,false],[1,1,2,false],[1,2,1,false],[1,2,2,false],[1,3,2,false],[1,1,2,true],[1,1,3,true],[1,2,3,false],[2,1,2,false],[1,1,4,true],[1,1,3,false],[1,3,3,false],[2,2,2,false],[1,5,2,false],[1,1,5,true],[1,1,6,true],[1,2,4,false],[1,3,4,false],[1,5,4,false],[2,1,3,false]])quick.push([w,c,m,r,flip,ph]);
function classify(data,deadline=Infinity){
 for(let i=data.processed;i<data.open.length;i++){if(Date.now()>deadline)break;let t=data.open[i],hit=null;for(let a of quick){if(block(t,...a,20000)){hit=a;break}}if(hit){data.recipes[i]=["block",hit]}else{let w=walk(t);if(w[0]==="cycle")data.recipes[i]=["cycle",w.slice(1)];else if(w[0]==="hole"&&t.filter(x=>x===24).length===1)data.recipes[i]=["last",w.slice(1)];else data.residual.push({index:i,table:t,status:w})}data.processed=i+1}
 return data
}
function summarize(data){const counts={};for(const r of Object.values(data.recipes))counts[r[0]]=(counts[r[0]]||0)+1;return {parent:data.parent,census:data.counts,classified:counts,unresolved:data.residual,unprocessed:data.open.length-data.processed,bound:data.processed===data.open.length&&!data.residual.length?Math.max(data.counts.maxquery,...Object.values(data.recipes).filter(x=>x[0]==="last").map(x=>x[1][0]))+6:null}}
function discover(code,limit=140,deadline=Infinity){return classify(census([7,24,11,24,14,24,code,16,24,13,24,24],limit),deadline)}

if (typeof module !== 'undefined') module.exports={census,block,walk,quick,classify,summarize,discover};
