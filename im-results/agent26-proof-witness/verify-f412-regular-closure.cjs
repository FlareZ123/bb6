// Independent symbolic certificate replay. No bounded sampling of the parameters.
function engine(){
const fail=m=>{throw Error(m)},assert=(b,m)=>{if(!b)fail(m)};
function primitive(p){for(let j=1;j<=p.length;j++)if(p.length%j===0&&p.slice(0,j).repeat(p.length/j)===p)return [p.slice(0,j),p.length/j];fail("empty period")}
const raw=(w)=>w.split(".").filter(Boolean).flatMap(x=>{let [p,a,b]=x.split(":");if(a===undefined)return [p];let n=a==="n"?1:a==="k"?0:+a,k=a==="k"?1:0,c=b===undefined?0:+b;assert(Number.isInteger(n)&&n>=0&&Number.isInteger(c)&&c>=0,"bad exponent");return [...(n||k?[{p,n,k}]:[]),p.repeat(c)]});
function norm(w,shift=false){const out=[];function add(x){if(typeof x==="string"){if(!x)return;if(typeof out.at(-1)==="string")out[out.length-1]+=x;else out.push(x);return;}let [p,s]=primitive(x.p),n=x.n*s,k=x.k*s;let tail="";if(shift&&typeof out.at(-1)==="string"){let u=out.pop();while(u&&u.at(-1)===p.at(-1)){let c=u.at(-1);u=u.slice(0,-1);p=c+p.slice(0,-1);tail=c+tail}add(u)}let last=out.at(-1);if(last&&typeof last!=="string"&&last.p===p){last.n+=n;last.k+=k}else out.push({p,n,k});add(tail)}w.forEach(add);return out}
const cfg=z=>{let[q,l,r]=z.split("/");return [+q,norm(raw(l)),norm(raw(r))]};
const eqw=(a,b)=>JSON.stringify(norm(a,true))===JSON.stringify(norm(b,true));
const eq=(a,b)=>a[0]===b[0]&&eqw(a[1],b[1])&&eqw(a[2],b[2]);
const inst=(w,n,k)=>norm(w.map(x=>typeof x==="string"?x:x.p.repeat(x.n*n+x.k*k)));
const sub=(w,nn,kk,nc,kc)=>norm(w.flatMap(x=>typeof x==="string"?[x]:[{p:x.p,n:x.n*nn,k:x.k*kk},x.p.repeat(x.n*nc+x.k*kc)]).filter(x=>typeof x==="string"||x.n||x.k));
const subst=(z,...a)=>[z[0],sub(z[1],...a),sub(z[2],...a)];
function pop(w){if(!w.length)return ["0",[]];let x=w[0];assert(typeof x==="string"&&/^[01]/.test(x),"read of opaque or variable tail");return [x[0],norm([x.slice(1),...w.slice(1)])]}
function run(t,z,c){for(let i=0;i<c;i++){let[q,l,r]=z,[b,L]=pop(l),m=t[2*q+ +b];assert(m&&m!=="---","undefined row");let [w,d,Q]=m;Q=Q.charCodeAt()-65;if(d==="L")z=[Q,L,norm([w,...r])];else{let[a,R]=pop(r);z=[Q,norm([a,w,...L]),R]}}return z}
const cat=(...w)=>norm(w.flat());
function stages(key,src,steps,dst){const t=key.match(/.{3}/g);let z=cfg(src),C=[0,0,0],sweeps=0,fix=0;for(let [s,end] of steps){let zz=cfg(end);if(/^\d+$/.test(s)){let c=+s;assert(eq(run(t,z,c),zz),"fixed endpoint "+s+" "+end);C[0]+=c;fix++;}else{let[d,lp,rp,I,O,c,L,R]=s.split("/"),q=z[0],[P,a,b]=I.split(":"),n=a==="n"?1:a==="k"?0:+a,k=a==="k"?1:0,h=b===undefined?0:+b;assert(c>0&&P&&O,"bad sweep");let l=raw(L),r=raw(R),p=raw(I),o=raw([O,a,b].filter(x=>x!==undefined).join(":"));let li,ri,lo,ro,li1,ri1,lo1,ro1;if(d==="L"){li=cat([lp],p,l);ri=cat([rp],r);lo=cat([lp],l);ro=cat([rp],o,r);li1=cat([lp,P,"?"]);ri1=cat([rp,"!"]);lo1=cat([lp,"?"]);ro1=cat([rp,O,"!"])}else{li=cat([lp],l);ri=cat([rp],p,r);lo=cat([lp],o,l);ro=cat([rp],r);li1=cat([lp,"?"]);ri1=cat([rp,P,"!"]);lo1=cat([lp,O,"?"]);ro1=cat([rp,"!"])}assert(eq(z,[q,li,ri]),"sweep source "+s);assert(eq(run(t,[q,li1,ri1],+c),[q,lo1,ro1]),"arbitrary tail sweep "+s);assert(eq(zz,[q,lo,ro]),"sweep target "+s);C[0]+=+c*h;C[1]+=+c*n;C[2]+=+c*k;sweeps++;}z=zz}assert(eq(z,cfg(dst)),"final endpoint "+key);assert(C[0]>0&&C[1]>=0&&C[2]>=0,"nonpositive cost");return {C,sweeps,fix};}
return {cfg,eq,run,stages,assert};}

function verifyRegular(engine,c){
const {cfg,eq,run,stages,assert}=engine;const {key,K,allowed,trie}=c,P="011",t=key.match(/.{3}/g),start="^".repeat(K-1),A=new Set(allowed);
assert(K>=4&&A.size===allowed.length&&allowed.every(w=>w.length===K&&/^[01^$]+$/.test(w)),"invalid local factors");
const move=(s,b)=>s!==null&&A.has(s+b)?(s+b).slice(1):null,read=(s,w)=>{for(let b of w){s=move(s,b);if(s===null)return null}return s},accept=s=>move(s,"$")!==null;
assert(accept(read(start,"01101"))&&eq(run(t,[0,[],[]],16),cfg("5/01101/")),"entry");
const map=new Map(trie.map(r=>[[r.parity,r.u,+r.any].join("/"),r]));
assert(map.size===trie.length,"duplicate rule");
let visited=new Set(),proofs=0,pairs=0,active=0;
function suffixTest(a,b,u){let queue=[[a,b,u.slice(0,3)]],seen=new Set(),hit=false;for(let[x,y,v]of queue){if(x===null||v===P)continue;let k=JSON.stringify([x,y,v]);if(seen.has(k))continue;seen.add(k);if(accept(x)){hit=true;assert(accept(y),"nonclosed tail "+k)}for(let z of "01")queue.push([move(x,z),move(y,z),(v+z).slice(0,3)])}return hit}
function check(r){
const {parity,u,any,out}=r;let prefix="",period="",suffix="";
if(out){let j=out.findIndex(x=>typeof x!=="string");assert(j>=0&&out.filter(x=>typeof x!=="string").length===1,"one repeat expected");prefix=out.slice(0,j).join("");period=out[j].p;suffix=out.slice(j+1).join("");assert(/^[01]*$/.test(prefix+period)&&/^[01]*\??$/.test(suffix)&&suffix.endsWith("?")===any,"bad target tail");let src=`5/${P.repeat(parity)}.${P.repeat(2)}:1:0.${u}${any?"?":""}/`,dst=`5/${prefix}.${period}:1:0.${suffix}/`;assert(eq(cfg(src),cfg(r.src)),"rule source mismatch");stages(key,src,r.stages,dst);proofs++;if(any)suffix=suffix.slice(0,-1)}
let a=read(start,P.repeat(parity)),b=out?read(start,prefix):null,seen=new Set(),used=false;
for(;;){let id=JSON.stringify([a,b]);if(seen.has(id)||a===null)break;seen.add(id);let x=read(a,u),y=read(b,suffix);if(any){if(suffixTest(x,y,u))used=true;}else if(accept(x)){used=true;assert(accept(y),"nonclosed exact rule "+id)}pairs++;a=read(a,P.repeat(2));b=read(b,period)}
if(used){assert(!!out,"active missing rule");active++}
}
function visit(parity,u){if(u.startsWith(P))return;assert(u.length<=12,"uncovered prefix");let id=[parity,u,0].join("/"),r=map.get(id);if(r){visited.add(id);check(r)}let aid=[parity,u,1].join("/"),a=map.get(aid);if(a){visited.add(aid);check(a);return}assert(r,"uncovered EOF");visit(parity,u+"0");visit(parity,u+"1")}
visit(1,"");visit(2,"");assert(visited.size===trie.length,"orphaned rules");
// Every accepted word begins P: check the finite DFA for any accepting word with a wrong first three bits.
let q=[[start,""]],seen=new Set();for(let [x,v]of q){if(x===null||v===P)continue;let k=JSON.stringify([x,v]);if(seen.has(k))continue;seen.add(k);assert(!accept(x),"language contains word not beginning P");for(let b of "01")q.push([move(x,b),(v+b).slice(0,3)])}
return {key,K,factors:A.size,proofs,pairs,active};
}
if(typeof module!=="undefined"){module.exports={verifyRegular,engine};if(require.main===module){const fs=require("node:fs"),p=require("node:path");for(const c of JSON.parse(fs.readFileSync(p.join(__dirname,"F412F1RegularCandidates.json"),"utf8")))if(c.allowed)console.log(JSON.stringify(verifyRegular(engine(),c)));}}
