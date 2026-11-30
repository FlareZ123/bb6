// Search aligned block-window candidates (not itself a proof).
function macroSearch(t, maxWidth=15, cap=10000){
function build(t,w){let p=t.match(/.../g),m=2**w,cache=new Map;return (s,a)=>{let i=s*m+a;if(cache.has(i))return cache.get(i);let q=(s/w)|0,h=s%w,b=a,seen=new Set;while(h>=0&&h<w){let k=(q*w+h)*m+b;if(seen.has(k)){let v={loop:true};cache.set(i,v);return v}seen.add(k);let r=p[q*2+(Math.floor(b/2**h)%2)];if(r==="---"){cache.set(i,null);return null}b+=(+r[0]-Math.floor(b/2**h)%2)*2**h;q=r.charCodeAt(2)-65;h+=r[1]==="R"?1:-1}let right=h===w,v={a:b,right,q:q*w+(right?0:w-1)};cache.set(i,v);return v}}
function ng(m,k){let ids=new Map([["",0]]),data=[[]],cache=new Map;return(s,b)=>{let code=s*m+b;if(cache.has(code))return cache.get(code);let a=data[s].concat(b).slice(-k);while(a.length&&a[0]===0)a.shift();let key=a.join(","),id=ids.get(key);if(id===undefined){id=data.length;ids.set(key,id);data.push(a)}cache.set(code,id);return id}}
function sat(p,m,init,lp,rp,cap){const edges=[new Map([[0,[0]]]),new Map([[0,[0]]])],wait=[new Map(),new Map()],seen=new Set(),todo=[];let fail=false;const push=[lp,rp];function add(q,a,x,y){if(fail)return;let z=`${q},${a},${x},${y}`;if(seen.has(z))return;let r=p(q,a);if(!r||seen.size>=cap){fail=true;return}seen.add(z);todo.push([r,x,y])}
function pop(s,e){let [r,x,y]=s,b=e%m,d=Math.floor(e/m);if(r.right)add(r.q,b,lp(x,r.a),d);else add(r.q,b,d,rp(y,r.a))}
add(init,0,0,0);for(let i=0;i<todo.length&&!fail;i++){const s=todo[i],[r,x,y]=s;if(r.loop){fail=true;break;}let side=r.right?1:0,old=r.right?x:y,dest=push[1-side](old,r.a),e=m*old+r.a;let es=edges[1-side].get(dest);if(!es){es=[];edges[1-side].set(dest,es)}if(!es.includes(e)){es.push(e);for(const s2 of wait[1-side].get(dest)||[]){pop(s2,e);if(fail)break}}if(fail)break;let a=r.right?y:x,ws=wait[side].get(a);if(!ws){ws=[];wait[side].set(a,ws)}ws.push(s);for(const e2 of edges[side].get(a)||[]){pop(s,e2);if(fail)break}}return fail?0:seen.size}
// Parameterized exact discovery for arbitrary asymmetric run-block summaries.
// Stop on every internal macro loop, matching the Python certificate emitter.
function run(m,k,t,mod,mode){let ids=new Map([["",0]]),data=[[]],cache=new Map;return(s,b)=>{let code=s*m+b;if(cache.has(code))return cache.get(code);let a=data[s].slice();if(!a.length&&b===0)return 0;let z=a.at(-1);if(z&&(mode?(z[0]^b)===m-1:z[0]===b)){a[a.length-1]=[b,z[1]<mod+t-1?z[1]+1:t]}else{a.push([b,1]);a=a.slice(-k)}let key=JSON.stringify(a),id=ids.get(key);if(id===undefined){id=data.length;ids.set(key,id);data.push(a)}cache.set(code,id);return id}}
function push(m,p){if(typeof p==="number")return ng(m,p);const [mode,k,t,mod]=p;return run(m,k,t,mod,mode)}
const [w,l,r]=JSON.parse(process.argv[3]);
const m=2**w,p=build(t,w),n=sat(p,m,0,push(m,l),push(m,r),cap);
return {w,l,r,n};
}
const t=process.argv[2];
if(!t||t.length!==36||!process.argv[3])throw Error("usage: node candidate_aligned.js TABLE '[width,left,right]' [cap]; each side integer or [mode,k,threshold,period]");
console.log(JSON.stringify({t,certificate:macroSearch(t,16,Number(process.argv[4]||20000))}));
