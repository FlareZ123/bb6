const fs=require("node:fs");
function build(out,fs){
function macro(L,R){let h=R[0];if(h<0||h>1)throw Error("right-head");let g=R[1],a=L[0];if(a<0)throw Error("left-empty");
if(h===1){if(g<0)return {p:0,w:[11],q:1,v:[0,0],t:18};return {p:0,w:[11,12+g],q:2,v:[],t:9+3*g};}
if(a>=30){if(g<0)return {p:1,w:[11,51,a-20],q:1,v:[0,0],t:48};return {p:1,w:[11,13+g,a-20],q:2,v:[],t:14+3*g};}
let n=0;while(L[n]===11)n++;if(n===L.length)throw Error("lookahead");let z=L[n];if(z>=30){if(n<1||g<0)throw Error("alt-big");return {p:n+1,w:[11,12,z-20],q:2,v:[...Array(n-1).fill(0),g+1],t:11+2*n};}
if(z===12&&L[n+1]!==undefined&&L[n+1]>=0){if(g<0)throw Error("alt-gap2");return {p:n+1,w:[11],q:2,v:[...Array(n+1).fill(0),g+1],t:2*(n+1)+5};}
if(z===12&&L[n+1]===undefined)throw Error("lookahead");
if(z<0||z>=12&&z<20){let m=z<0?n:n+1;let gap=z>=13?z-12:1;return {p:z<0?n:n+1,w:[10*(2*m+3)+gap],q:1,v:[],t:4*m+6};}
throw Error("left-shape");}
const pad=(a,n)=>a.concat(Array(Math.max(0,n-a.length)).fill(-1)).slice(0,n),key=a=>a.join(",");
const k=6,m=8,gl=new Map(),gr=new Map(),head=new Map(),states=[],queue=[],inqueue=new Set(),dl=new Map(),dr=new Map(),L=[11,31],R=[0,0];let cur=-1,ops=0;
function enqueue(id){if(!inqueue.has(id)){inqueue.add(id);queue.push(id);}}
function add(map,dep,a){let x=key(a.slice(0,-1)),v=a.at(-1),s=map.get(x);if(!s){s=new Set();map.set(x,s)}if(!s.has(v)){s.add(v);let d=dep.get(x);if(d)for(let id of d)enqueue(id);}}
function observe(a,n,map,dep){let b=a.concat(Array(n).fill(-1));for(let i=0;i<=a.length;i++)add(map,dep,b.slice(i,i+n));}
function insert(l,r){let h=key(l)+"|"+key(r);if(!head.has(h)){let id=states.length;head.set(h,id);states.push([l,r]);enqueue(id);}}
observe(L,k,gl,dl);observe(R,m,gr,dr);insert(pad(L,k),pad(R,m));
function succ(a,p,w,n,map,dep){let out=new Map();function go(b,j){if(j===0){let z=w.concat(b.slice(p)),pref=z.slice(0,n);out.set(key(pref),pref);for(let i=0;i<w.length;i++)add(map,dep,z.slice(i,i+n));return;}let k=key(b.slice(-(n-1)));let d=dep.get(k);if(!d){d=new Set();dep.set(k,d);}d.add(cur);let s=map.get(k);if(s)for(let v of s)go(b.concat(v),j-1);}go(a,p);return [...out.values()];}
for(let i=0;i<queue.length;i++){cur=queue[i];inqueue.delete(cur);let [l,r]=states[cur],z=macro(l,r);let sl=succ(l,z.p,z.w,k,gl,dl),sr=succ(r,z.q,z.v,m,gr,dr);for(let a of sl)for(let b of sr)insert(a,b);ops++;if(head.size>250000||ops>1000000)throw Error("limit");}
function graph(map,shift){let windows=[];for(let [x,v] of map)for(let y of v)windows.push(x.split(",").map(Number).concat(y));const ids=new Map(windows.map((w,i)=>[key(w),i])),pre=new Map();for(let i=0;i<windows.length;i++){let p=key(windows[i].slice(0,-1));if(!pre.has(p))pre.set(p,[]);pre.get(p).push(i)}let nodes=windows.map(w=>({sym:w[0]<0?0:w[0]+shift,next:pre.get(key(w.slice(1)))||[],prev:[]}));for(let i=0;i<nodes.length;i++)for(let j of nodes[i].next)nodes[j].prev.push(i);return {nodes,ids};}
let G=graph(gl,0),H=graph(gr,1),rules=[],rids=new Map(),rows=G.nodes.map(()=>[]);
for(let [l,r] of states){let z=macro(l,r),p=z.p,w=z.w.slice(),q=z.q,v=z.v.map(x=>x+1),le=false,re=false;
if(r[0]===1){p=1;w.push(l[0]);re=r[1]<0;}
else if(l[0]>=30)re=r[1]<0;
else {let n=0;while(l[n]===11)n++;let a=l[n];if(a===12&&l[n+1]>=0){w.push(l[p]);p++;}else if(a<0||a===12)le=true;}
let rule=[l.slice(0,p),r.slice(0,q).map(x=>x+1),w,v,le,re,z.t],s=JSON.stringify(rule);if(!rids.has(s)){rids.set(s,rules.length);rules.push(rule);}let i=G.ids.get(key(l)),j=H.ids.get(key(r));if(i===undefined||j===undefined)throw Error("missing head");rows[i].push([j,rids.get(s)]);}
function pop(g,i,p,e){if(!p.length){if(e&&g[i].sym!==0)throw Error("end");return [i]}if(g[i].sym!==p[0]||p[0]===0)throw Error("guard");return g[i].next.flatMap(j=>pop(g,j,p.slice(1),e))}
function push(g,i,p){for(let x of p.slice().reverse()){i=g[i].prev.find(j=>g[j].sym===x&&g[j].next.includes(i));if(i===undefined)throw Error("push");}return i;}
for(let i=0;i<rows.length;i++)for(let [j,rid] of rows[i]){let [lp,rp,lo,ro,le,re]=rules[rid];for(let a of pop(G.nodes,i,lp,le))for(let b of pop(H.nodes,j,rp,re)){let x=push(G.nodes,a,lo),y=push(H.nodes,b,ro);if(!rows[x].some(z=>z[0]===y))throw Error("missing successor "+JSON.stringify({i,j,rid,x,y}));}}
const write=(name,s)=>fs.writeFileSync(out+"/"+name+".lean",s),list=a=>"["+a.join(",")+"]",ns="namespace BB6.Agent48D22\nopen BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent48RunStack\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n",header="import E2B4D22MacroCore\n"+ns;
let s=header+`def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,3⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => some (some ⟨true,true,2⟩)
  | _,_ => none
`;
for(let i=0;i<rules.length;i++){let [a,b,c,d,e,f,t]=rules[i];s+=`def r${i} : Rule := ⟨${list(a)},${list(b)},${list(c)},${list(d)},${e},${f},${t}⟩\ntheorem r${i}_ok : r${i}.Valid table := by\n  constructor\n  · decide\n  · intro l r hl hr\n${e?"    have h : l = [] := hl rfl\n    subst l\n":""}${f?"    have h : r = [] := hr rfl\n    subst r\n":""}    rfl\n`;}
function dispatch(a,b,leaf){if(b-a===1)return leaf(a);let mid=(a+b)>>1;return `(if i < ${mid} then ${dispatch(a,mid,leaf)} else ${dispatch(mid,b,leaf)})`;}
s+=`def rules (i : Nat) : Certified table := ${dispatch(0,rules.length,i=>`⟨r${i},r${i}_ok⟩`)}\n`;
function chunks(name,a,ty,show){const size=24,n=Math.ceil(a.length/size);for(let j=0;j<n;j++)s+=`def ${name}C${j} : Array (${ty}) := #[${a.slice(j*size,(j+1)*size).map(show).join(",\n")}]\n`;
s+=`def ${name} (j : Nat) : ${ty} :=\n  let i := j / ${size}\n  (${dispatch(0,n,i=>name+"C"+i)})[j % ${size}]!\n`;}
chunks("left",G.nodes,"Node",n=>`⟨${n.sym},${list(n.next)},${list(n.prev)}⟩`);chunks("right",H.nodes,"Node",n=>`⟨${n.sym},${list(n.next)},${list(n.prev)}⟩`);chunks("rows",rows,"List (Nat × Nat)",a=>list(a.map(p=>`(${p.join(",")})`)));
s+=`def data : Data table := ⟨left,right,${G.nodes.length},rows,rules⟩\n`;
function rep(g,a,k,shift){let ids=a.concat(-1).map((_,i)=>g.ids.get(key(pad(a.slice(i),k))));let st=`Rep.nil ${ids.at(-1)} (by decide +kernel)`;for(let i=a.length-1;i>=0;i--)st=`Rep.cons ${ids[i]} ${ids[i+1]} ${a[i]+shift} ${list(a.slice(i+1).map(x=>x+shift))} (by decide) (by decide +kernel) (by decide +kernel) (${st})`;return [ids[0],st];}
let [i,lr]=rep(G,L,k,0),[j,rr]=rep(H,R,m,1),rid=rows[i].find(z=>z[0]===j)[1];
s+=`theorem seed_inv : Inv data [11,31] [1,1] := by\n  refine ⟨${i},${j},${rid},?_,?_,by decide +kernel⟩\n  · exact ${lr}\n  · exact ${rr}\ntheorem seed : run0 table 30 ⟨0,[],[]⟩ = some (cfg [11,31] [1,1]) := by rfl\nend BB6.Agent48D22\n`;
write("E2B4D22MacroData",s);
let count=G.nodes.length,shards=[],checks=[];
for(let lo=0;lo<count;lo+=32){let z=Math.min(32,count-lo),id=shards.length,mod="E2B4D22MacroCheck"+String(id).padStart(3,"0");shards.push(mod);checks.push([lo,z,id]);write(mod,"import E2B4D22MacroData\n"+ns+`theorem checked${id} : checkRange data ${lo} ${z} = true := by decide +kernel\nend BB6.Agent48D22\n`);}
let root=shards.map(x=>"import "+x).join("\n")+"\n"+ns+"open BB6.Agent49Box6\n";
root+=`theorem all_checked (i : Nat) : checkRow data i = true := by\n  by_cases h : i < ${count}\n  · have hh : ${checks.map(([a,b])=>`(${a} ≤ i ∧ i < ${a+b})`).join(" ∨ ")} := by omega\n    rcases hh with ${checks.map((_,i)=>"h"+i).join(" | ")}\n${checks.map(([a,b,id])=>`    · exact checkRange_sound data checked${id} (by omega) (by omega)`).join("\n")}\n  · have hn : ¬ i < data.nleft := h\n    simp [checkRow,headRow,hn]\ndef codes : Array Nat := #[8,16,11,4,17,13,11,22,2,20,12,25]\ntheorem table_eq : table = fromCodes codes := by\n  funext s\n  rcases s with ⟨q,b⟩\n  have h : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega\n  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl\ntheorem never (m : Machine) (hm : compatible (fromCodes codes) m) : NeverHalts m := by\n  rw [← table_eq] at hm\n  exact never_of_inv data all_checked 30 [11,31] [1,1] seed seed_inv m hm\n#print axioms never\nend BB6.Agent48D22\n`;
write("E2B4D22Macro",root);
return {left:count,right:H.nodes.length,pairs:states.length,rules:rules.length,shards:shards.length,ops,bytes:s.length};}
console.log(JSON.stringify(build(process.argv[2]||".",fs)));
