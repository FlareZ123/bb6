// Discovery only. Exact state keys; no floating-point aliasing.
// Independent JS search for parameters consumed by block_pair_cert.py.
// Run: node search_aligned_block.js TABLE [TABLE ...]
function find(table,cap=20000){
const p=table.match(/.../g);
function test(w,ld,rd){const ex=new Map(),state=[[[]],[[]]],ids=[new Map([["",0]]),new Map([["",0]])],edge=[[new Set([0])],[new Set([0])]],wait=[[],[]],seen=new Set(),todo=[],depth=[ld,rd],B=1048576,A=1<<w;let fail=false;
function exit(q,d,a){let k=(q*2+d)*A+a;if(ex.has(k))return ex.get(k);let h=d?0:w-1,b=a,v=new Set();while(h>=0&&h<w){let t=(q*w+h)*A+b;if(v.has(t)){ex.set(k,null);return null}v.add(t);let m=p[2*q+((b>>h)&1)];if(m==="---"){ex.set(k,null);return null}b=(b&~(1<<h))|(+m[0]<<h);q=m.charCodeAt(2)-65;h+=m[1]==="R"?1:-1}let out=[q,+(h===w),b];ex.set(k,out);return out}
function push(s,i,b){let par=depth[s],a=state[s][i],z;if(typeof par==="number"){z=[...a,b].slice(-par);while(z.length&&!z[0])z.shift()}else{let [mode,k,t,m]=par;if(!a.length&&!b)z=[];else if(a.length&&((mode===0&&a.at(-2)===b)||(mode===1&&(a.at(-2)^b)===A-1))){let n=a.at(-1);z=[...a.slice(0,-2),b,n<t+m-1?n+1:t]}else z=[...a,b,1].slice(-2*k)}let key=z.join(",");let j=ids[s].get(key);if(j===undefined){j=state[s].length;state[s].push(z);ids[s].set(key,j)}return j}
function add(q,d,a,l,r){if(fail)return;let k=(((q*2+d)*A+a)*B+l)*B+r;if(!Number.isSafeInteger(k)||l>=B||r>=B)throw Error("key overflow");if(seen.has(k))return;if(seen.size>=cap){fail=true;return}let x=exit(q,d,a);if(!x){fail=true;return}seen.add(k);todo.push([q,d,a,l,r,x])}
function pop(z,e){let [q,d,a,l,r,x]=z,[n,dr,b]=x,old=e>>w,v=e&(A-1);if(dr)add(n,1,v,push(0,l,b),old);else add(n,0,v,old,push(1,r,b))}
add(0,1,0,0,0);for(let z of todo){if(fail)break;let [q,d,a,l,r,x]=z,[n,dr,b]=x,s=dr,old=dr?l:r,dst=push(1-s,old,b),e=(old<<w)|b;let es=edge[1-s][dst]??(edge[1-s][dst]=new Set());if(!es.has(e)){es.add(e);for(let t of wait[1-s][dst]??[]){pop(t,e);if(fail)break}}if(fail)break;let i=dr?r:l;(wait[s][i]??(wait[s][i]=[])).push(z);for(let e of edge[s][i]??[]){pop(z,e);if(fail)break}}return fail?null:{w,ld,rd,n:seen.size,states:state.map(x=>x.length)}}
for(let w=2;w<=8;w++)for(let total=2;total<=8;total++)for(let l=1;l<=4;l++){let r=total-l;if(r<1||r>4)continue;let v=test(w,l,r);if(v)return v}
for(let w=2;w<=8;w++)for(let mode=0;mode<=1;mode++)for(let k=2;k<=4;k++)for(let t=1;t<=3;t++)for(let m=1;m<=3;m++){let par=[mode,k,t,m],v=test(w,par,par);if(v)return v}return null
}
for(const t of process.argv.slice(2)) console.log(JSON.stringify({t,cert:find(t)}));
