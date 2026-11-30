// Candidate discovery (not a proof): exact first-hole scan and finite saturation.
function discover(root,limit=500){
const MAX=2*limit+10,tail=new Int32Array(MAX),bit=new Uint8Array(MAX),child=new Int32Array(2*MAX),lastL=new Int32Array(6*MAX),lastR=new Int32Array(6*MAX),lr=new Int32Array(5*(limit+1)),rr=new Int32Array(5*(limit+1));let nodes=0;
function addNode(b,t){let i=nodes++;tail[i]=t;bit[i]=b;child[2*i]=child[2*i+1]=-1;lastL.fill(-1,6*i,6*i+6);lastR.fill(-1,6*i,6*i+6);return i}
function cons(b,t){const k=2*t+b;return child[k]===-1?(child[k]=addNode(b,t)):child[k]}
function scan(p){nodes=0;addNode(0,0);child[0]=0;let l=0,r=0,a=0,q=0,h=0,ls=0,rs=0;
for(let n=0;n<=limit;n++){const sl=q*2+a,act=p[sl];if(act<0)return [1,n,sl];let wr=cons(a,r),wl=cons(a,l);
while(rs>0&&rr[5*(rs-1)+2]>h){let i=5*(--rs);lastR[rr[i]*6+rr[i+1]]=rr[i+4]}
while(ls>0&&lr[5*(ls-1)+2]<h){let i=5*(--ls);lastL[lr[i]*6+lr[i+1]]=lr[i+4]}
if(lastR[wr*6+q]>=0||lastL[wl*6+q]>=0)return [2];if(n===limit)break;
let i=5*rs;rr[i]=wr;rr[i+1]=q;rr[i+2]=h;rr[i+3]=n;rr[i+4]=lastR[wr*6+q];lastR[wr*6+q]=rs++;
i=5*ls;lr[i]=wl;lr[i+1]=q;lr[i+2]=h;lr[i+3]=n;lr[i+4]=lastL[wl*6+q];lastL[wl*6+q]=ls++;
let w=act/12|0;if(act%12>=6){l=cons(w,l);a=bit[r];r=tail[r];h++}else{r=cons(w,r);a=bit[l];l=tail[l];h--}q=act%6}return [0]}
function closed(p){let seen=1,todo=1;while(todo){let d=todo&-todo;let q=31-Math.clz32(d);todo^=d;for(let a=0;a<2;a++){let m=p[2*q+a];if(m<0)return false;let e=1<<(m%6);todo|=e&~seen;seen|=e}}return true}
function parse(s){return Array.from({length:12},(_,i)=>s[3*i]==="-"?-1:12*(+s[3*i])+6*(s[3*i+1]==="R")+s.charCodeAt(3*i+2)-65)}
function show(p){return p.map(x=>x<0?"---":`${x/12|0}${x%12>=6?"R":"L"}${String.fromCharCode(65+x%6)}`).join("")}
const p=parse(root);let cnt=[0,0,0,0,0],opens=[];
function dfs(c,holes){if(closed(p)){cnt[3]++;return}let [ty,n,s]=scan(p);if(ty===2){cnt[2]++;return}if(ty===0){cnt[0]++;opens.push(p.slice());return}cnt[holes===1?1:4]++;if(holes===1)return;for(let q=0;q<=Math.min(c,5);q++)for(let w=0;w<2;w++)for(let r=0;r<2;r++){p[s]=12*w+6*r+q;dfs(Math.max(c,q+1),holes-1)}p[s]=-1}
function saturate(p,lp,rp,cap=10000){const edges=[new Map([[0,[0]]]),new Map([[0,[0]]])],wait=[new Map(),new Map()],seen=new Set(),todo=[];let fail=false;
const push=[lp,rp], B=1048576;
function add(slot,x,y){if(fail)return;const z=(slot*B+x)*B+y;if(seen.has(z))return;if(p[slot]<0||seen.size>=cap){fail=true;return}seen.add(z);todo.push([slot,x,y])}
function pop(s,e){let [sl,x,y]=s,m=p[sl],w=m/12|0,q=m%6,b=e%2,d=e>>1;if(m%12>=6)add(2*q+b,lp(x,w),d);else add(2*q+b,d,rp(y,w))}
add(0,0,0);
for(let i=0;i<todo.length&&!fail;i++){const s=todo[i],[sl,x,y]=s,m=p[sl],w=m/12|0,right=m%12>=6,side=right?1:0,old=right?x:y,dest=push[1-side](old,w),e=2*old+w;let es=edges[1-side].get(dest);if(!es){es=[];edges[1-side].set(dest,es)}if(!es.includes(e)){es.push(e);for(const s2 of wait[1-side].get(dest)||[]){pop(s2,e);if(fail)break}}
if(fail)break;let a=right?y:x,ws=wait[side].get(a);if(!ws){ws=[];wait[side].set(a,ws)}ws.push(s);for(const e2 of edges[side].get(a)||[]){pop(s,e2);if(fail)break}}
return fail?0:seen.size}
function block([k,width,t,m,align]){const ids=new Map([["",0]]),data=[{runs:[],phase:0,partial:0}],cache=[];return(s,b)=>{const idx=s*2+b;if(cache[idx]!==undefined)return cache[idx];if(s===0&&b===0)return cache[idx]=0;let {runs,phase,partial}=data[s];if(s===0)phase=align;phase++;partial=2*partial+b;
if(phase===width){runs=runs.slice();let top=runs.at(-1);if(top&&top[0]===partial){runs[runs.length-1]=[partial,top[1]<t+m-1?top[1]+1:t]}else{runs.push([partial,1]);if(runs.length>k)runs.shift()}phase=partial=0}
const key=JSON.stringify([runs,phase,partial]);let id=ids.get(key);if(id===undefined){id=data.length;ids.set(key,id);data.push({runs,phase,partial})}return cache[idx]=id}}
const c=1+Math.max(0,...p.filter(x=>x>=0).map(x=>x%6));dfs(c,p.filter(x=>x<0).length);
const pairs=[];for(let l=1;l<=8;l++)for(let r=1;r<=8;r++)pairs.push([l,r]);pairs.sort((a,b)=>a[0]+a[1]-b[0]-b[1]||a[0]-b[0]);
const ng=w=>(s,b)=>((s<<1)|b)&((1<<w)-1);let rem=[],solved=0;
for(const p of opens){let n=0;for(const [l,r] of pairs){n=saturate(p,ng(l),ng(r));if(n)break}if(n)solved++;else rem.push(p)}
let pars=[];for(let k=1;k<=4;k++)for(let t=1;t<=3;t++)for(let m=1;m<=4;m++)pars.push([k,1,t,m,0]);for(let k=1;k<=2;k++)for(let w=2;w<=6;w++)for(let t=1;t<=3;t++)for(let m=1;m<=3;m++)for(let a=0;a<w;a++)pars.push([k,w,t,m,a]);pars.sort((a,b)=>a[0]*a[1]*(a[2]+a[3])-b[0]*b[1]*(b[2]+b[3]));
let hard=[],sym=0;
for(const p of rem){let n=0;for(const a of pars){n=saturate(p,block(a),block(a),3000);if(n)break}if(n)sym++;else hard.push(show(p))}
return {root,cnt,ngram:solved,symmetric:sym,hard};
}
for(const root of process.argv.slice(2))console.log(JSON.stringify(discover(root)));
