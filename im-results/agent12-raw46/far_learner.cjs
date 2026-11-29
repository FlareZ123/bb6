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
module.exports={gram,rle,learn,specs};
