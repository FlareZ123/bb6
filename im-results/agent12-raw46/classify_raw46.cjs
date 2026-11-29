// Standalone exact sparse search; diagnostic, not a Lean certificate.
function scan(p,limit=1000){
 let mask=63;for(;;){let m=mask;for(let q=0;q<6;q++)if(mask&(1<<q))for(let b=0;b<2;b++){let x=p[2*q+b];if(x<0||!(mask&(1<<(x%6))))m&=~(1<<q)}if(m===mask)break;mask=m}
 const tail=[0],bit=[0],c0=[0],c1=[-1],lastR=[-1,-1,-1,-1,-1,-1],lastL=[-1,-1,-1,-1,-1,-1],R=[],L=[];
 function cons(b,t){const a=b?c1:c0;let v=a[t];if(v>=0)return v;v=tail.length;a[t]=v;tail.push(t);bit.push(b);c0.push(-1);c1.push(-1);for(let j=0;j<6;j++){lastR.push(-1);lastL.push(-1)}return v}
 let l=0,r=0,a=0,q=0,h=0;
 for(let n=0;n<=limit;n++){
  if(mask&(1<<q))return [3,n,mask];let s=q*2+a,x=p[s];if(x<0)return [1,n,s];
  let wr=cons(a,r),wl=cons(a,l);
  while(R.length&&R.at(-1)[2]>h){let [w,q,h,n,prev]=R.pop();lastR[w*6+q]=prev}
  while(L.length&&L.at(-1)[2]<h){let [w,q,h,n,prev]=L.pop();lastL[w*6+q]=prev}
  if(lastR[wr*6+q]>=0){let e=R[lastR[wr*6+q]];return [2,e[3],n-e[3],1,e[2]]}
  if(lastL[wl*6+q]>=0){let e=L[lastL[wl*6+q]];return [2,e[3],n-e[3],0,e[2]]}
  if(n===limit)break;
  R.push([wr,q,h,n,lastR[wr*6+q]]);lastR[wr*6+q]=R.length-1;L.push([wl,q,h,n,lastL[wl*6+q]]);lastL[wl*6+q]=L.length-1;
  let w=Math.floor(x/12);if(x%12>=6){l=cons(w,l);a=bit[r];r=tail[r];h++}else{r=cons(w,r);a=bit[l];l=tail[l];h--}q=x%6
 }return [0]
}

function parse(s){return s.match(/.../g).map(t=>t==="---"?-1:Number(t[0])*12+(t[1]==="R"?6:0)+t.charCodeAt(2)-65)}

function show(p){return p.map(x=>x<0?"---":Math.floor(x/12)+(x%12>=6?"R":"L")+String.fromCharCode(65+x%6)).join("")}

// Exact two-stack finite abstraction learner, diagnostic port of generate_slice.py.
function gram(k){return {init:0,push:(x,b)=>((x<<1)|b)&((1<<k)-1)}}

function rle(n,cap,mod){return {init:[0,[0]],push:(x,b)=>{let [bit,runs]=x;if(bit!==b)return [b,[1,...runs.slice(0,n-1)]];let j=runs[0];if(!j)return x;return [b,[j<cap+mod-1?j+1:cap,...runs.slice(1)]]}}}

function learn(row,desc,limit=20000){
 const key=x=>typeof x==="number"?x:JSON.stringify(x),tab=[[desc.init],[desc.init]],ids=[new Map([[key(desc.init),0]]),new Map([[key(desc.init),0]])],D=[[],[]],edges=[[new Set([0])],[new Set([0])]],wait=[[[]],[[]]];
 let todo=[[0,0,0,0]],seen=new Set(["0,0,0,0"]),failure=false,capped=false;
 function dfa(d,i,b){let pair=D[d][i]??(D[d][i]=[-1,-1]);if(pair[b]>=0)return pair[b];let y=desc.push(tab[d][i],b),k=key(y),j=ids[d].get(k);if(j===undefined){j=tab[d].length;tab[d].push(y);ids[d].set(k,j);edges[d].push(new Set());wait[d].push([])}pair[b]=j;return j}
 function add(x){let k=x.join(",");if(seen.has(k))return;seen.add(k);todo.push(x);if(row[2*x[0]+x[1]]<0)failure=true;if(todo.length>=limit)capped=true}
 function pop(x,edge,pushed){let m=row[2*x[0]+x[1]],s=m%6,c=edge%2,pre=Math.floor(edge/2);if(m%12>=6)add([s,c,pushed,pre]);else add([s,c,pre,pushed])}
 function addEdge(d,x,b,pre){let e=2*pre+b;if(edges[d][x].has(e))return;edges[d][x].add(e);for(let [c,j] of wait[d][x]){pop(c,e,j);if(failure||capped)return}}
 for(let i=0;i<todo.length&&!failure&&!capped;i++){let c=todo[i],[q,b,l,r]=c,m=row[2*q+b];if(m<0){failure=true;break}let w=Math.floor(m/12),d=Number(m%12<6),x=d?r:l,j=dfa(d,x,w);addEdge(d,j,w,x);let z=d?l:r;wait[1-d][z].push([c,j]);for(let e of edges[1-d][z]){pop(c,e,j);if(failure||capped)break}}
 return failure||capped?null:{states:todo.length,left:tab[0].length,right:tab[1].length}
}

function specs(){let a=Array.from({length:10},(_,i)=>["gram",i+1]);let b=[];for(let n=1;n<=4;n++)for(let c=1;c<=4;c++)for(let m=1;m<=4;m++)b.push(["rle",n,c,m]);b.sort((x,y)=>x[1]*(x[2]+x[3]-1)-y[1]*(y[2]+y[3]-1)||x[1]-y[1]||x[2]-y[2]||x[3]-y[3]);return a.concat(b)}


// Diagnostic counterpart of the opt-in Python block-RLE source generator.
function block(w,n,cap,mod){return{init:[0,0,[]],push:(x,b)=>{let [k,v,rs]=x;if(!k&&!rs.length&&!v&&!b)return x;let a=2*v+b;if(k+1<w)return [k+1,a,rs];if(rs.length&&rs[0][0]===a){let j=rs[0][1];return [0,0,[[a,j<cap+mod-1?j+1:cap],...rs.slice(1)]]}return [0,0,[[a,1],...rs.slice(0,n-1)]]}}}
function extraSpecs(){let s=[];for(let w=2;w<=6;w++)for(let n=1;n<=5;n++)for(let c=1;c<=4;c++)for(let m=1;m<=5;m++)s.push(["block",w,n,c,m]);s.sort((a,b)=>a[1]*a[2]*(a[3]+a[4]-1)-b[1]*b[2]*(b[3]+b[4]-1));let v=[];for(let n=1;n<=7;n++)for(let c=1;c<=7;c++)for(let m=1;m<=7;m++)if(n>4||c>4||m>4)v.push(["rle",n,c,m]);v.sort((a,b)=>a[1]*(a[2]+a[3]-1)-b[1]*(b[2]+b[3]-1));return s.concat(v)}
function classify(parent,limit=1000,depth=6,extra=true){
 let p=parse(parent),cut=1+Math.max(...p.filter(x=>x>=0).map(x=>x%6)),holes=p.filter(x=>x<0).length;
 let stats={cycle:0,state:0,last:0,horizon:0,depth:0,split:0,maxQuery:0},hard=[],root=scan(p,limit),accepted=0,failed=[],usage={},extraAccepted=[];
 function walk(c,h,d){
  if(d===depth){stats.depth++;return}
  let a=scan(p,limit);
  if(a[0]===3){stats.state++;return}
  if(a[0]===2){stats.cycle++;return}
  if(a[0]===0){stats.horizon++;hard.push({table:show(p),cut:c,holes:h});return}
  stats.maxQuery=Math.max(stats.maxQuery,a[1]);
  if(h===1){stats.last++;return}
  stats.split++;
  for(let q=0;q<=Math.min(c,5);q++)for(let w=0;w<2;w++)for(let r=0;r<2;r++){p[a[2]]=12*w+6*r+q;walk(Math.max(c,q+1),h-1,d+1);p[a[2]]=-1}
 }
 walk(cut,holes,0);
 let base=specs(),sp=base.concat(extra?extraSpecs():[]);
 for(const t of hard){
  let row=parse(t.table),found=null;
  for(let i=0;i<sp.length;i++){
   const s=sp[i],d=s[0]==="gram"?gram(s[1]):s[0]==="rle"?rle(...s.slice(1)):block(...s.slice(1));
   const v=learn(row,d,i<base.length?20000:50000);
   if(v){found=s;if(i>=base.length)extraAccepted.push({...t,spec:s,certificateSize:v});break}
  }
  if(found){accepted++;let k=found.join(",");usage[k]=(usage[k]??0)+1}else failed.push(t);
 }
 return {parent,cut,holes,root,stats,accepted,failed,usage,extraAccepted};
}
module.exports={scan,parse,show,gram,rle,learn,specs,block,extraSpecs,classify};
if(require.main===module){const parent=process.argv[2];if(!parent)throw Error("Usage: node classify_raw46.cjs TABLE [LIMIT] [DEPTH]");console.log(JSON.stringify(classify(parent.replaceAll("_",""),Number(process.argv[3]||1000),Number(process.argv[4]||6)),null,2));}
