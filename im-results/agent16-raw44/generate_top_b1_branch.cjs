#!/usr/bin/env node
'use strict';
// Search and, when no hard leaves remain, emit a full six-hole Cover for one
// Raw44 first-query B1 branch. Search is untrusted; Lean checks the emitted tree.
const fs=require('fs'),path=require('path');
const out=path.resolve(process.argv[2]||'/tmp/raw44-top-b1-branch');
const W=Number(process.argv[3]||128),short=120,long=1600;
const b1=process.argv[4]||'0LA',B=Number(process.argv[5]||6766859);
fs.mkdirSync(out,{recursive:true});
const base=['1RB',null,'1RC',b1,'0RD',null,'1LD','1LB',null,null,null,null];
const enc=s=>s===null||s==='---'?-1:(s.charCodeAt(2)-65)*4+(s[1]==='R'?2:0)+Number(s[0]);
const fmt=v=>v<0?'---':String(v&1)+(v&2?'R':'L')+String.fromCharCode(65+(v>>2));
const tab=p=>Array.from({length:6},(_,i)=>fmt(p[2*i])+fmt(p[2*i+1])).join('_');
const ps=base.map(enc);
const certFile=process.argv[6]||null;
const fixedForHard=certFile
  ? Object.fromEntries(fs.readFileSync(certFile,'utf8').trim().split(/\r?\n/).filter(Boolean).map(line=>{
      const row=JSON.parse(line),chunks=row[1].match(/.{6}/g);
      if(!chunks||chunks.length!==6)throw new Error('bad compact AutoPump table '+row[0]);
      const leaf='BB6.Agent16Raw44TopB1.Auto.Leaf'+row[0];
      return [chunks.join('_'),[leaf+'.table',leaf+'.never']];
    }))
  : {};
const mass={last:0,cycle:0,ngram:0,hard:0};
let nodes=0,queries=0,splits=0;
const hard=[],stats=[];
function run(p,T,W){
  let q=0,l=0n,r=0n,h=0,his=[];
  for(let t=0;t<=T;t++){
    let lo=h,hi=h;
    for(let i=his.length-1;i>=0&&i>=his.length-W;i--){
      const s=his[i];lo=Math.min(lo,s.h);hi=Math.max(hi,s.h);
      if(s.q!==q)continue;
      const d=h-s.h;
      if(d>=0&&r===s.r&&((l^s.l)&((1n<<BigInt(s.h-lo))-1n))===0n)
        return {kind:'cycle',entry:i,period:t-i,right:true,boundary:lo};
      if(d<=0&&l===s.l&&((r^s.r)&((1n<<BigInt(hi-s.h+1))-1n))===0n)
        return {kind:'cycle',entry:i,period:t-i,right:false,boundary:hi};
    }
    const j=q*2+Number(r&1n),m=p[j];
    if(m<0)return {kind:'hole',n:t,j};
    if(t===T)return {kind:'open'};
    his.push({q,l,r,h});const w=BigInt(m&1);
    if(m&2){l=(l<<1n)|w;r>>=1n;h++}
    else{r=((r>>1n)<<2n)|(w<<1n)|(l&1n);l>>=1n;h--}
    q=m>>2;
  }
}
function ngram(p,k,limit=200000){
  const K=2**k,M=K-1,H=K>>1;
  const edges=[new Uint8Array(K),new Uint8Array(K)];
  const waiting=[Array.from({length:K},()=>[]),Array.from({length:K},()=>[])];
  const seen=new Set(),todo=[];let fail=false,over=false;
  function add(s,l,r){let id=(s*K+l)*K+r;if(seen.has(id))return;seen.add(id);todo.push(id);if(p[s]<0)fail=true;if(todo.length>limit)over=true}
  function pop(id,e){let r=id%K,z=Math.floor(id/K),l=z%K,s=Math.floor(z/K),m=p[s],q=m>>2,w=m&1;
    if(m&2)add(2*q+(r&1),((l<<1)|w)&M,(r>>1)|(e*H));
    else add(2*q+(l&1),(l>>1)|(e*H),((r<<1)|w)&M)}
  function edge(d,x,e){if(edges[d][x]&(1<<e))return;edges[d][x]|=1<<e;
    for(const id of waiting[d][x]){pop(id,e);if(fail||over)break}}
  edges[0][0]=edges[1][0]=1;add(0,0,0);
  for(let i=0;i<todo.length&&!fail&&!over;i++){
    const id=todo[i],r=id%K,z=Math.floor(id/K),l=z%K,s=Math.floor(z/K),m=p[s],w=m&1;
    const R=Boolean(m&2),push=R?l:r,popx=R?r:l,d=R?1:0;
    edge(1-d,((push<<1)|w)&M,push>>(k-1));if(fail||over)break;
    waiting[d][popx].push(id);
    for(let e=0;e<2;e++)if(edges[d][popx]&(1<<e))pop(id,e);
  }
  return {ok:!fail&&!over,over,k,states:todo.length,edges,ids:todo};
}
function trie(xs){if(!xs.length)return '.empty';if(xs.length===1&&xs[0]===0)return '.leaf';
  return '(.branch '+trie(xs.filter(x=>!(x&1)).map(x=>x/2))+' '+trie(xs.filter(x=>x&1).map(x=>Math.floor(x/2)))+')'}
function natMask(edges){let n=0n;for(let i=0;i<edges.length;i++)n|=BigInt(edges[i])<<BigInt(2*i);return '0x'+n.toString(16)}
function tableDecl(name,p){return 'def '+name+' : PartialMachine := fun s => match s with\n'+
  p.map((m,j)=>'  | ('+(j>>1)+', '+Boolean(j&1)+') => '+(m<0?'none':'some (some ⟨'+Boolean(m&1)+','+Boolean(m&2)+','+(m>>2)+'⟩)')).join('\n')+
  '\n  | _ => none\n'}
function slot(j){return '('+(j>>1)+', '+Boolean(j&1)+')'}
function move(m){return '⟨'+Boolean(m&1)+','+Boolean(m&2)+','+(m>>2)+'⟩'}
const root=run(ps,short,64);
if(!root||root.kind!=='hole')throw new Error('No root hole: '+JSON.stringify(root));
const first=root.j;
const children=[],childTrees=[],kidStats=[],ngCasesByKid=[];
for(let ix=0;ix<24;ix++){
  const m=(ix%6)*4+((Math.floor(ix/6)%2)*2)+Math.floor(ix/12);
  ps[first]=m;
  const ngCases=[];let hardCount=0;
  function visit(holes){
    nodes++;
    let z=run(ps,short,64);
    if(!z||z.kind==='open')z=run(ps,long,W);
    if(z&&z.kind==='hole'){
      queries++;
      if(holes===1){mass.last++;return '.last '+z.n+' '+slot(z.j)}
      splits++;const kids=[];
      for(let j=0;j<24;j++){
        const a=(j%6)*4+((Math.floor(j/6)%2)*2)+Math.floor(j/12);
        ps[z.j]=a;kids.push(visit(holes-1));
      }
      ps[z.j]=-1;
      return '.split '+z.n+' '+slot(z.j)+' (byMove [\n'+kids.join(',\n')+'\n])';
    }
    if(z&&z.kind==='cycle'){mass.cycle++;return '.cycle '+z.entry+' '+z.period+' '+z.right+' ('+z.boundary+')'}
    for(let k=1;k<=8;k++){
      const ng=ngram(ps,k);
      if(ng.ok){const i=ngCases.length;ngCases.push({i,p:ps.slice(),ng});mass.ngram++;
        return '.proven BB6.Agent16Raw44TopB1Cut.NG'+String(ix).padStart(2,'0')+'.p'+i+
          ' BB6.Agent16Raw44TopB1Cut.NG'+String(ix).padStart(2,'0')+'.never'+i}
      if(ng.over)break;
    }
    const key=tab(ps),fixed=fixedForHard[key];
    if(fixed)return '.proven '+fixed[0]+' '+fixed[1];
    hard.push({first_action:m,table:key,holes_remaining:holes});
    mass.hard++;hardCount++;
    return '.empty';
  }
  const tree=visit(5);
  ps[first]=-1;
  childTrees.push(tree);ngCasesByKid.push(ngCases);children.push(String(ix).padStart(2,'0'));
  kidStats.push({ix,ng:ngCases.length,hard:hardCount});
  stats.push(...ngCases.map(x=>({ix,ng:x.i,k:x.ng.k,states:x.ng.states})));
  if(mass.hard===0){
    // Source modules are emitted only after the complete search has no open leaf.
  }
}
const summary={b1,bound:B,root,first_slot:first,nodes,queries,splits,mass,kidStats,ngramStats:stats,hard};
fs.writeFileSync(path.join(out,'Raw44TopB1Probe.json'),JSON.stringify(summary,null,2)+'\n');
if(hard.length){
  process.stdout.write(JSON.stringify({out,b1,root,first_slot:first,nodes,queries,splits,mass,kidStats,hard:hard.map(x=>({first_action:x.first_action,table:x.table,holes_remaining:x.holes_remaining})),lean_emitted:false})+'\n');
  process.exit(0);
}

// No residuals: emit a full original-source Lean Cover.
const firstName='Raw44TopB1Cut';
let baseLean='import Raw44Top\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace BB6.Agent16Raw44TopB1Cut\n';
baseLean+='open BB6Coverage BB6.Agent13BlankDelay BB6.Agent10ZipAudit BB6.Agent31ThreeHole BB6Coverage.Agent10ZipAudit\n';
baseLean+='def parent : PartialMachine := BB6.Agent16Raw44Top.child (some '+move(enc(b1))+')\n';
baseLean+='theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide\n';
baseLean+='theorem parent_nohalt : weightedTNFNoAssignedHalt parent := by\n  intro slot\n  rcases slot with ⟨q,b⟩\n  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega\n  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide\nend BB6.Agent16Raw44TopB1Cut\n';
fs.writeFileSync(path.join(out,firstName+'Base.lean'),baseLean);
for(let ix=0;ix<24;ix++){
  const tag=String(ix).padStart(2,'0'),localNg=ngCasesByKid[ix];
  const m=(ix%6)*4+((Math.floor(ix/6)%2)*2)+Math.floor(ix/12);
  let ngText='import NGramCertificate\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace BB6.Agent16Raw44TopB1Cut.NG'+tag+'\nopen BB6Coverage BB6.Agent1NGram\n';
  for(const {i,p,ng} of localNg){
    const K=2**ng.k,rows=Array.from({length:12},()=>[]);
    for(const id of ng.ids){const row=Math.floor(id/(K*K));rows[row].push(id%(K*K))}
    ngText+='\n'+tableDecl('p'+i,p)+'def c'+i+' : Cert := ⟨'+(ng.k-1)+', '+natMask(ng.edges[0])+', '+natMask(ng.edges[1])+', #[ '+rows.map(trie).join(',')+' ]⟩\n';
    ngText+='theorem ok'+i+' : check p'+i+' c'+i+' = true := by decide +kernel\n';
    ngText+='theorem never'+i+' (m : Machine) (hm : compatible p'+i+' m) : NeverHalts m := never p'+i+' c'+i+' ok'+i+' m hm\n';
  }
  ngText+='end BB6.Agent16Raw44TopB1Cut.NG'+tag+'\n';
  fs.writeFileSync(path.join(out,firstName+'NG'+tag+'.lean'),ngText);
  const autoImport=certFile?'import Raw44TopB1AutoPump\n':'';
  const kid='import Raw44TopB1CutBase\n'+autoImport+'import Raw44TopB1CutNG'+tag+'\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace BB6.Agent16Raw44TopB1Cut\nopen BB6Coverage BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent13BlankDelay\ndef kid'+tag+' : Audit :=\n'+childTrees[ix]+'\ntheorem kid'+tag+'_checked : zipCheck '+B+' (refine parent '+slot(first)+' (some '+move(m)+')) kid'+tag+' = true := by decide +kernel\n#print axioms kid'+tag+'_checked\nend BB6.Agent16Raw44TopB1Cut\n';
  fs.writeFileSync(path.join(out,firstName+'Kid'+tag+'.lean'),kid);
}
const proofOrder=Array.from({length:6},(_,q)=>[q,q+6,q+12,q+18]).flat().map(x=>String(x).padStart(2,'0'));
const assembled='import Raw44TopB1CutBase\n'+children.map(i=>'import Raw44TopB1CutKid'+i).join('\n')+'\n'+
'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace BB6.Agent16Raw44TopB1Cut\n'+
'open BB6Coverage BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent13BlankDelay\n'+
'def kids : Move → Audit := byMove ['+children.map(i=>'kid'+i).join(',')+']\n'+
'def tree : Audit := .split '+root.n+' '+slot(first)+' kids\n'+
'theorem kids_checked (mv : Move) : zipCheck '+B+' (refine parent '+slot(first)+' (some mv)) (kids mv) = true := by\n'+
'  rcases mv with ⟨w,r,q⟩\n  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega\n'+
'  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl\n  all_goals cases w <;> cases r\n'+
proofOrder.map(i=>'  · exact kid'+i+'_checked').join('\n')+'\n'+
'theorem checked : zipCheck '+B+' parent tree = true := by\n'+
'  change (zipQueryOK '+B+' parent '+root.n+' '+slot(first)+' && allMoves (fun mv => zipCheck '+B+' (refine parent '+slot(first)+' (some mv)) (kids mv))) = true\n'+
'  simp only [Bool.and_eq_true]\n  exact ⟨by decide, allMoves_of _ kids_checked⟩\n'+
'noncomputable def certified : WeightedTNFCertificate '+B+' parent 6 := certifiedZip '+B+' parent tree parent_root parent_nohalt checked\n'+
'theorem weighted_bound (m : Machine) (hm : compatible parent m) : WeightedBound '+B+' m := certified.sound m hm\n'+
'#print axioms checked\n#print axioms weighted_bound\nend BB6.Agent16Raw44TopB1Cut\n';
fs.writeFileSync(path.join(out,firstName+'Assembled.lean'),assembled);
process.stdout.write(JSON.stringify({out,b1,root,first_slot:first,nodes,queries,splits,mass,kidStats,hard:0,lean_emitted:true})+'\n');
