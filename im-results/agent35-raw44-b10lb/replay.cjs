// Replays exact witness descriptors; no new search over entry points.
const fs=require('fs'), path=require('path'), crypto=require('crypto'), zlib=require('zlib'), Module=require('module');
const base=path.join(__dirname,'../agent16-raw44'), source=path.join(base,'search_symbolic_pumps.cjs');
const m=new Module(source,module);m.filename=source;m.paths=module.paths;
m._compile(fs.readFileSync(source,'utf8')+'\nmodule.exports={witness,parse,find,step,norm,front,canonical,pump,nxt,evaluate,form,insert};',source);
const P=m.exports;
function solveTimed(p,c,A,B,maxStates=100000){
 const t=P.nxt(c),tkey=JSON.stringify([t[0],P.canonical(t[1]),P.canonical(t[2])]),todo=[[c,[],0,0]],seen=new Set();let num=0;
 while(todo.length){let [z,ops,a,b]=todo.pop();if(a===A&&b===B){if(JSON.stringify([z[0],P.canonical(z[1]),P.canonical(z[2])])===tkey)return ops;continue}
  const k=JSON.stringify([z,a,b]);if(seen.has(k))continue;seen.add(k);if(++num>maxStates)return null;
  if(b<B){let w=P.step(p,z);if(w)todo.push([w,[...ops,1],a,b+1]);}
  if(a<A)for(let side of ['L','R'])for(let [w,op] of P.pump(p,z,side))if(a+op.at(-1)<=A)todo.push([w,[...ops,op],a+op.at(-1),b]);
 }
 return null;
}
function single(s,t){let d=t.length-s.length;if(!d)return s===t?null:false;if(d<0)return false;let pre=0,suf=0;while(pre<s.length&&s[pre]===t[pre])pre++;while(suf<s.length&&s[s.length-1-suf]===t[t.length-1-suf])suf++;if(pre+suf<s.length)return false;let pos=s.length-suf;return [pos,t.slice(pos,pos+d)]}
function align(words,cap=512){
 const [s,t]=words,L=s.length,D=t.length-L;if(D<0||D>cap||words.some((w,n)=>w.length!==L+n*D))return null;
 if(D===0)return words.every(w=>w===s)?P.norm([s]):null;
 let memo=new Map();function rec(i,d){if(i===L&&d===D)return [0,[]];let key=i*(D+1)+d;if(memo.has(key))return memo.get(key);let best=null;
  if(i<L&&words.every((w,n)=>w[i+n*d]===s[i])){let z=rec(i+1,d);if(z)best=[z[0],[s[i],...z[1]]]}
  for(let b=D-d;b>=1;b--){let w=t.slice(i+d,i+d+b);if(!words.every((v,n)=>v.slice(i+n*d,i+n*d+n*b)===w.repeat(n)))continue;let z=rec(i,d+b);if(z&&(!best||z[0]+1<best[0]))best=[z[0]+1,['*'+w,...z[1]]];if(best?.[0]===1)break}
  memo.set(key,best);return best;
 }let z=rec(0,0);return z&&P.norm(z[1]);
}
function rebuild(i,t,e,A,B,kind,fam){const p=P.parse(t),times=[e,e+B,e+2*B+A,e+3*B+3*A];let c=[0,[],[]],z=[];for(let n=0;n<=times[3];n++){if(n===times[z.length])z.push(P.evaluate(c,0));if(n===times[3])break;c=P.step(p,c);if(!c)throw Error('early stop '+i)}
 if(!fam){let [q,l,r]=z[0];fam=kind==='s'?[q,P.form(l,single(l,z[1][1])),P.form(r,single(r,z[1][2]))]:[q,align(z.map(x=>x[1])),align(z.map(x=>x[2]))];}
 for(let n=0;n<4;n++)if(JSON.stringify(P.evaluate(fam,n))!==JSON.stringify(z[n]))throw Error('family mismatch '+i+' '+n);
 let ops=solveTimed(p,fam,A,B);if(!ops)throw Error('no timed proof '+i);let groups=[];for(let op of ops){if(op===1){if(typeof groups.at(-1)==='number')groups[groups.length-1]++;else groups.push(1)}else groups.push(op)}return [i,t,e,fam,A,B,groups]
}
// The overlay is keyed by exact canonical ID *and* literal, never by ID alone.
// The Lean cut still independently checks each table expression and theorem.
function mergeSourceOverlay(external, registry, hard, hash, sourceRoot=base){
 if(registry.canonical_hard_sha256!==hash)throw Error('source registry roster mismatch');
 const ids=new Set(external.map(row=>row[0]));
 for(const row of registry.external){
  const [i,t,mod,table,never]=row;
  if(!Number.isInteger(i)||i<0||i>=hard.length||hard[i][0]!==t)throw Error('source registry literal mismatch '+i);
  if(ids.has(i))throw Error('duplicate external witness '+i);
  if(!mod||!table||!never)throw Error('incomplete source registry row '+i);
  const candidates=[sourceRoot,path.join(sourceRoot,'split-packed'),...['594','601','647'].map(n=>path.join(sourceRoot,'multi-packed-'+n)),path.join(sourceRoot,'../agent38-raw43-pair'),path.join(sourceRoot,'../agent35-raw44-b10lb')].map(root=>path.join(root,mod+'.lean'));
  if(!candidates.some(f=>fs.existsSync(f)))throw Error('missing source module '+mod);
  ids.add(i);external.push(row);
 }
}
// Source-backed finite bounds must not be represented as nonhalting proofs.
function mergeBoundedOverlay(bounded,registry,hard,hash,sourceRoot=base){
 if(registry.canonical_hard_sha256!==hash)throw Error('bounded registry roster mismatch');
 for(const row of registry.bounded){
  const [i,t,mod,table,B,safe]=row;
  if(!Number.isInteger(i)||i<0||i>=hard.length||hard[i][0]!==t)throw Error('bounded registry literal mismatch '+i);
  if(!mod||!table||!safe||!Number.isSafeInteger(B)||B<1)throw Error('invalid bounded witness '+i);
  if(!fs.existsSync(path.join(sourceRoot,mod+'.lean')))throw Error('missing bounded source module '+mod);
  bounded.push(row);
 }
}
function replay(tree,extra=[]){
 const {hard}=tree,hash=crypto.createHash('sha256').update(JSON.stringify(hard)).digest('hex');
 if(hash!=='c8db419a227c2d472a303998c440187d39b95d6a8585467956b7db19365aee41')throw Error('roster mismatch '+hash);
 const read=n=>fs.readFileSync(path.join(__dirname,n),'utf8'),unzip=s=>JSON.parse(zlib.gunzipSync(Buffer.from(s,'base64')));
 const old=unzip(fs.readFileSync(path.join(base,'b1-0LB-partial-pump-bank.json.gz.b64'),'utf8')),ext=JSON.parse(fs.readFileSync(path.join(base,'b1-0LB-frontier-witnesses.json'),'utf8'));
 const rows=JSON.parse(read('long-descriptors.json')).concat(JSON.parse(read('multi-descriptors.json')),JSON.parse(read('large-descriptors.json')).filter(r=>[610,616,622].includes(r[0])),extra);
 const pump=[...old.pump,...unzip(read('pump-new.json.gz.b64')),...rows.map(([i,e,a,b,k,f])=>rebuild(i,hard[i][0],e,a,b,k,f))];
 const far=read('far-new.tsv').trim().split('\n').filter(l=>l&&!l.startsWith('#')).map(l=>{let [i,t,r,d]=l.split(/\s+/);return [+i,t,Boolean(+r),[...d].map(Number)]});
 far.push([248,hard[248][0],false,[0,1,2,1,0,3,4,1,5,3,0,3]],[641,hard[641][0],false,[0,1,2,3,4,4,5,6,7,4,8,4,4,0,7,4,4,9,4,4]]);
 const last=[],cycle=[];for(let line of read('late.tsv').trim().split('\n')){let [i,k,...v]=line.split(' ');i=+i;v=v.map(Number);if(k==='h')last.push([i,hard[i][0],...v]);else cycle.push([i,hard[i][0],v[0],v[1],Boolean(v[2]),v[3]])}
 const deep=[[126,10],[153,10],[154,10],[253,12],[268,12],[273,12],[291,10],[615,12],[696,12],[697,12]].map(([i,k])=>[i,hard[i][0],k]);
 const ns='BB6.Agent35.Raw44B10LB.Carry4', carry=[[275,'a'],[276,'b'],[300,'c'],[301,'d']].map(([i,v])=>[i,hard[i][0],'Carry4',`(${ns}.p .${v})`,`(${ns}.never .${v})`]);
 const external=ext.external.filter(r=>[6,7,78,80,196,173,199,200,97,113,197,198,201,202,174,77,79,179,180,181,209,127].includes(r[0])).concat(carry,[[556,hard[556][0],'Carry556','BB6Coverage.Agent35.Raw44Carry556.table','BB6Coverage.Agent35.Raw44Carry556.never'],[561,hard[561][0],'Carry561','BB6Coverage.Agent35.Raw44Carry561.table','BB6Coverage.Agent35.Raw44Carry561.never'],[571,hard[571][0],'Carry571','BB6Coverage.Agent35.Raw44Carry571.table','BB6Coverage.Agent35.Raw44Carry571.never'],[708,hard[708][0],'Pump708','BB6Coverage.Agent35.Raw44Pump708.table','BB6Coverage.Agent35.Raw44Pump708.never'],[462,hard[462][0],'Scan462463Cert','(BB6Coverage.Agent35.Scan462463.table false)','(BB6Coverage.Agent35.Scan462463.never false)'],[463,hard[463][0],'Scan462463Cert','(BB6Coverage.Agent35.Scan462463.table true)','(BB6Coverage.Agent35.Scan462463.never true)'],[608,hard[608][0],'AutoScan608','BB6Coverage.Agent35.AutoScan608.table','BB6Coverage.Agent35.AutoScan608.never'],[212,hard[212][0],'AutoScan212','BB6Coverage.Agent35.AutoScan212.table','BB6Coverage.Agent35.AutoScan212.never']]), W={pump,far,deep,counter:[],cycle,last,external,bounded:[],miss:[]},seen=new Set();
 const scannerRegistry=JSON.parse(fs.readFileSync(path.join(base,'b1-0LB-agent16-scanner-registry.json'),'utf8'));
 mergeSourceOverlay(external,scannerRegistry,hard,hash);
 const tokenRegistry=JSON.parse(fs.readFileSync(path.join(base,'b1-0LB-agent38-token-registry.json'),'utf8'));
 mergeSourceOverlay(external,tokenRegistry,hard,hash);
 const boundedRegistry=path.join(__dirname,'bounded-registry.json');
 if(fs.existsSync(boundedRegistry))mergeBoundedOverlay(W.bounded,JSON.parse(fs.readFileSync(boundedRegistry,'utf8')),hard,hash);
 for(let kind of ['pump','far','deep','cycle','last','external','bounded'])for(let r of W[kind]){if(r[1]!==hard[r[0]][0]||seen.has(r[0]))throw Error('witness mismatch '+kind+' '+r[0]);seen.add(r[0])}
 W.miss=hard.flatMap((r,i)=>seen.has(i)?[]:[[i,r[0],r[1],r[2],r[3]]]);
 return W;
}
if(require.main===module){let tree=JSON.parse(fs.readFileSync(process.argv[2])),W=replay(tree,process.argv[4]?JSON.parse(fs.readFileSync(process.argv[4])):[]);fs.writeFileSync(process.argv[3],JSON.stringify(W));console.log(Object.fromEntries(Object.entries(W).map(([k,v])=>[k,v.length])))}
module.exports={replay,rebuild,solveTimed,align,mergeSourceOverlay,P};
