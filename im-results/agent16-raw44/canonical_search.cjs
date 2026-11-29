// Untrusted candidate search. Lean independently checks every retained leaf.
const fs = require('fs');
const base = ['1RB',null,'1RC',null,'0RD',null,'1LD','1LB',null,null,null,null];
const enc = s => s === null || s === '---' ? -1 : (s.charCodeAt(2)-65)*4+(s[1]==='R'?2:0)+Number(s[0]);
const fmt = v => v<0?'---':`${v&1}${v&2?'R':'L'}${String.fromCharCode(65+(v>>2))}`;
const str = p => Array.from({length:6},(_,i)=>fmt(p[2*i])+fmt(p[2*i+1])).join('_');
function run(p,T,W) {
 let q=0,l=0n,r=0n,h=0,his=[];
 for(let t=0;t<=T;t++) {
  let lo=h,hi=h;
  for(let i=his.length-1;i>=0&&i>=his.length-W;i--){
   const s=his[i];lo=Math.min(lo,s.h);hi=Math.max(hi,s.h);
   if(s.q!==q)continue;
   const d=h-s.h;
   if(d>=0&&r===s.r&&((l^s.l)&((1n<<BigInt(s.h-lo))-1n))===0n)return ['c',i,t-i,true,lo];
   if(d<=0&&l===s.l&&((r^s.r)&((1n<<BigInt(hi-s.h+1))-1n))===0n)return ['c',i,t-i,false,hi];
  }
  const j=q*2+Number(r&1n),m=p[j];
  if(m<0)return ['h',t,j];
  if(t===T)return ['u'];
  his.push({q,l,r,h});
  const w=BigInt(m&1);
  if(m&2){l=(l<<1n)|w;r>>=1n;h++}else{r=((r>>1n)<<2n)|(w<<1n)|(l&1n);l>>=1n;h--}
  q=m>>2;
 }
}
function stateMask(p) {
 let mask=1,old=0;
 while(mask!==old){old=mask;for(let q=0;q<6;q++)if(mask&(1<<q))for(let a=0;a<2;a++){let m=p[2*q+a];if(m<0)return 0;mask|=1<<(m>>2)}}
 return mask;
}
function ngram(p,k,limit=200000) {
 const K=2**k,M=K-1,H=K>>1;
 const edges=[new Uint8Array(K),new Uint8Array(K)];
 const waiting=[Array.from({length:K},()=>[]),Array.from({length:K},()=>[])];
 const seen=new Set(),todo=[];let fail=false,over=false;
 function add(s,l,r){const id=(s*K+l)*K+r;if(seen.has(id))return;seen.add(id);todo.push(id);if(p[s]<0)fail=true;if(todo.length>limit)over=true}
 function pop(id,e){let r=id%K,z=Math.floor(id/K),l=z%K,s=Math.floor(z/K),m=p[s],q=m>>2,w=m&1;if(m&2)add(2*q+(r&1),((l<<1)|w)&M,(r>>1)|(e*H));else add(2*q+(l&1),(l>>1)|(e*H),((r<<1)|w)&M)}
 function edge(d,x,e){if(edges[d][x]&(1<<e))return;edges[d][x]|=1<<e;for(let id of waiting[d][x]){pop(id,e);if(fail||over)break}}
 edges[0][0]=edges[1][0]=1;add(0,0,0);
 for(let i=0;i<todo.length&&!fail&&!over;i++){let id=todo[i],r=id%K,z=Math.floor(id/K),l=z%K,s=Math.floor(z/K),m=p[s],w=m&1,R=Boolean(m&2),push=R?l:r,popx=R?r:l,d=R?1:0;edge(1-d,((push<<1)|w)&M,push>>(k-1));if(fail||over)break;waiting[d][popx].push(id);for(let e=0;e<2;e++)if(edges[d][popx]&(1<<e))pop(id,e)}
 return {ok:!fail&&!over,over,states:todo.length,edges:edges.map(x=>Array.from(x)),ids:todo};
}
function discover(opt={}) {
 const p=base.map(enc);let cut=4;
 if(opt.b1){p[3]=enc(opt.b1);cut=Math.max(cut,(p[3]>>2)+1)}
 if(opt.c1){p[5]=enc(opt.c1);cut=Math.max(cut,(p[5]>>2)+1)}
 const root=str(p),holes=p.filter(x=>x<0).length;
 const prior=opt.resume?JSON.parse(fs.readFileSync(opt.resume,'utf8')):null;
 const priorHard=new Set(prior?prior.hard.map(x=>x[0]):[]);
 let priorTree=null;
 if(prior){if(!opt.b1)throw Error('resume requires b1');const mv=enc(opt.b1);const i=12*(mv&1)+6*((mv>>1)&1)+(mv>>2);if(prior.tree[0]!=='b'||prior.tree[2]!==3)throw Error('unexpected prior root');priorTree=prior.tree[3][i];if(!priorTree)throw Error('missing prior subtree');}
 const stats={nodes:0,splits:0,cycles:0,state:0,last:0,ngram:0,open:0,known:0,maxQuery:0};
 const mass={halt:0n,cycles:0n,state:0n,last:0n,ngram:0n,open:0n,known:0n};
 const hard=[],boundary=[];let aborted=false;
 const pow=h=>25n**BigInt(h);
 function visit(c,h,mul,depth,old=null){
  if(old&&old[0]!=='u'){
   stats.nodes++;if(stats.nodes>(opt.cap??2000000)){aborted=true;throw Error('node cap')}
   const k=old[0];
   if(k==='b'){const [,n,j,kids]=old;stats.maxQuery=Math.max(stats.maxQuery,n);stats.splits++;mass.halt+=mul*pow(h-1);const out=[];
    for(let i=0;i<24;i++){const q=i%6,r=Math.floor(i/6)%2,w=Math.floor(i/12);if(q>c){out.push(['u']);continue}p[j]=4*q+2*r+w;out.push(visit(Math.max(c,q+1),h-1,mul*BigInt(q===c?6-c:1),depth-1,kids[i]));p[j]=-1;}return ['b',n,j,out];}
   if(k==='c'){stats.cycles++;mass.cycles+=mul*pow(h);return old;}
   if(k==='s'){stats.state++;mass.state+=mul*pow(h);return old;}
   if(k==='l'){stats.last++;stats.maxQuery=Math.max(stats.maxQuery,old[1]);mass.last+=mul*25n;return old;}
   if(k==='n'){stats.ngram++;mass.ngram+=mul*pow(h);return old;}
   if(k==='k'){stats.known++;mass.known+=mul*pow(h);return old;}
   throw Error('unknown prior leaf '+k);
  }
  if(old&&priorHard.has(str(p))){stats.nodes++;stats.open++;mass.open+=mul*pow(h);hard.push([str(p),h,c,String(mul)]);return ['u'];}
  stats.nodes++;if(stats.nodes>(opt.cap??2000000)){aborted=true;throw Error('node cap')}
  let mask=stateMask(p);if(mask){stats.state++;mass.state+=mul*pow(h);return ['s',mask]}
  if(opt.skip0RC && p[3]===enc('0RC')&&h===6){stats.known++;mass.known+=mul*pow(h);return ['k']}
  let z=run(p,opt.short??120,64);if(z[0]==='u')z=run(p,opt.long??1600,128);
  if(z[0]==='c'){stats.cycles++;mass.cycles+=mul*pow(h);return z}
  if(z[0]==='h'){
   let [,n,j]=z;stats.maxQuery=Math.max(stats.maxQuery,n);
   if(h===1){stats.last++;mass.last+=mul*25n;return ['l',n,j]}
   if(depth===0){stats.open++;mass.open+=mul*pow(h);boundary.push([str(p),c,n,j,String(mul)]);return ['u']}
   stats.splits++;mass.halt+=mul*pow(h-1);const kids=[];
   // Standard TNF order, same indexing as byCutMove.
   for(let w=0;w<2;w++)for(let r=0;r<2;r++)for(let q=0;q<6;q++){
    if(q>c){kids.push(['u']);continue}
    p[j]=4*q+2*r+w;kids.push(visit(Math.max(c,q+1),h-1,mul*BigInt(q===c?6-c:1),depth-1));p[j]=-1;
   }
   return ['b',n,j,kids];
  }
  for(let k=1;k<=(opt.maxWidth??8);k++){const res=ngram(p,k,opt.ngramLimit??200000);if(res.ok){stats.ngram++;mass.ngram+=mul*pow(h);return ['n',str(p),k,res.edges,res.ids]}if(res.over)break}
  stats.open++;mass.open+=mul*pow(h);hard.push([str(p),h,c,String(mul)]);return ['u'];
 }
 let tree;try{tree=visit(cut,holes,1n,opt.depth??holes,priorTree)}catch(e){if(!aborted)throw e;console.error('aborted',JSON.stringify(stats));throw e}
 const total=Object.values(mass).reduce((a,b)=>a+b,0n);if(total!==pow(holes))throw Error(`mass mismatch ${total} != ${pow(holes)}`);
 return {root,cut,holes,stats,mass:Object.fromEntries(Object.entries(mass).map(([k,v])=>[k,String(v)])),hard,boundary,tree};
}
if(require.main===module){const opt=JSON.parse(process.argv[2]||'{}');let r=discover(opt);console.log(JSON.stringify(r));}
module.exports=discover;
Object.assign(module.exports,{run,ngram,enc,str});
