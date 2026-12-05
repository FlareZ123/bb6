'use strict';
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib'),crypto=require('node:crypto');
function generate(witness){
 const assert=(x,msg="assert")=>{if(!x)throw Error(msg)};
 const cat=e=>{let o=[];for(let [w,v] of e){if(!w)continue;if(!v&&o.length&&!o.at(-1)[1])o[o.length-1]=[o.at(-1)[0]+w,false];else o.push([w,v])}return o};
 const wf=s=>'w "'+s+'"';
 const fmt=e=>{e=cat(e);if(!e.length)return "([] : List Bool)";let terms=e.map(([w,v])=>v?"rep ("+wf(w)+") n":wf(w));return "("+terms.join(" ++ (")+")".repeat(terms.length)};
 const ctx=e=>{let terms=cat(e).map(([w,v])=>v?"rep ("+wf(w)+") n":wf(w));return terms.length?"("+[...terms,"z"].join(" ++ (")+")".repeat(terms.length+1):"z"};
 const extend=(e,n)=>cat([...e,["0".repeat(n),false]]);
 const lengths=e=>[e.reduce((a,[w,v])=>a+(!v?w.length:0),0),e.reduce((a,[w,v])=>a+(v?w.length:0),0)];
 const ex=(e,n)=>e.map(([w,v])=>v?w.repeat(n):w).join("");
 function prefixRemove(e,p){
  e=cat(e);
  for(const bit of p){
   if(!e.length){assert(bit==="0");continue}
   const [w,v]=e[0];
   if(!v){assert(w[0]===bit);e=cat([[w.slice(1),false],...e.slice(1)])}
   else{assert(w[0]===bit&&e.length>1&&!e[1][1]&&e[1][0][0]===bit);e=cat([[w.slice(1)+bit,true],[e[1][0].slice(1),false],...e.slice(2)])}
  }return e;
 }
 function norm(e){
  let cur=cat(e),steps=[];
  const nr=cur.filter(x=>x[1]).length;
  for(let rid=0;rid<nr;rid++){
   while(true){
    const idx=cur.map((x,i)=>x[1]?i:-1).filter(x=>x>=0)[rid];
    if(idx===0||cur[idx-1][1])break;
    const p=cur[idx-1][0],w=cur[idx][0];let k=0;
    for(let j=1;j<=Math.min(p.length,w.length);j++)if(p.slice(-j)===w.slice(-j))k=j;
    if(!k)break;
    const u=w.slice(-k),v=w.slice(0,w.length-k),pre=cat([...cur.slice(0,idx-1),[p.slice(0,p.length-k),false]]),tail=cur.slice(idx+1);
    const next=cat([...pre,[u+v,true],[u,false],...tail]);
    steps.push({cur,next,pre,u,v,tail});cur=next;
   }
  }return [cur,steps];
 }
 function normproof(e,name){
  let [ne,steps]=norm(e),lines=[],proof="rfl";
  for(let i=0;i<steps.length;i++){
   const {cur,next,pre,u,v,tail}=steps[i];
   const rot=tail.length?"rotLeft ("+wf(u)+") ("+wf(v)+") "+fmt(tail)+" n":"rotLeftNil ("+wf(u)+") ("+wf(v)+") n";
   lines.push("  have "+name+i+" : "+fmt(cur)+" = "+fmt(next)+" := by","    exact congrArg (fun z : List Bool => "+ctx(pre)+") ("+rot+")");
   proof=i===0?name+0:"("+proof+").trans "+name+i;
  }return [lines,ne,proof];
 }
 function eqproof(a,b){
  const la=lengths(a),lb=lengths(b);assert(la[1]===lb[1]);
  const da=Math.max(0,lb[0]-la[0]),db=Math.max(0,la[0]-lb[0]),aa=extend(a,da),bb=extend(b,db);
  const [l1,na,pa]=normproof(aa,"u"),[l2,nb,pb]=normproof(bb,"v");assert(JSON.stringify(na)===JSON.stringify(nb),"word mismatch");
  const simp="List.append_assoc, List.replicate_zero, List.append_nil, List.nil_append";
  if(!l1.length&&!l2.length)return ["  exact eqPad_of_eq "+da+" "+db+" (by simp only ["+simp+"] <;> rfl)"];
  const pr=!l1.length?"("+pb+").symm":!l2.length?pa:"("+pa+").trans ("+pb+").symm";
  return [...l1,...l2,"  have h : "+fmt(aa)+" = "+fmt(bb)+" := "+pr,"  exact eqPad_of_eq "+da+" "+db+" (by simpa only ["+simp+"] using h)"];
 }
 const stages=[],eqcases=[];
 for(const ph of witness.phases)for(let idx=0;idx<ph.variants["4"].length;idx++){
  const [repeat,seq,s]=ph.variants["4"][idx],[q,l,r,q1,lo,ro]=s,b=ph.boundary[idx],c=ph.boundary[idx+1];
  let mode="fixed",lt,rt,aa,bb,cc,dd,lp,rp,I,O;
  if(repeat&&l.startsWith(lo)&&ro.startsWith(r)){
   mode="left";lp=lo;rp=r;I=l.slice(lo.length);O=ro.slice(r.length);lt=prefixRemove(c[1],lp);rt=prefixRemove(b[2],rp);
   aa=[[lp,false],[I,true],...lt];bb=[[rp,false],...rt];cc=[[lp,false],...lt];dd=[[rp,false],[O,true],...rt];
  }else if(repeat){
   assert(lo.startsWith(l)&&r.startsWith(ro));mode="right";lp=l;rp=ro;I=r.slice(ro.length);O=lo.slice(l.length);lt=prefixRemove(b[1],lp);rt=prefixRemove(c[2],rp);
   aa=[[lp,false],...lt];bb=[[rp,false],[I,true],...rt];cc=[[lp,false],[O,true],...lt];dd=[[rp,false],...rt];
  }else{
   lt=prefixRemove(b[1],l);rt=prefixRemove(b[2],r);aa=[[l,false],...lt];bb=[[r,false],...rt];cc=[[lo,false],...lt];dd=[[ro,false],...rt];
  }
  const costs={};for(const i of Object.keys(witness.rows)){assert(JSON.stringify(ph.variants[i][idx][2])===JSON.stringify(s));costs[i]=ph.variants[i][idx][1].length;}
  stages.push({mode,b,c,q,l,r,q1,lo,ro,lt,rt,lp,rp,I,O,a:[q,aa,bb],d:[q1,cc,dd],costs});
  eqcases.push([b[1],aa],[b[2],bb],[cc,c[1]],[dd,c[2]]);
 }
 const files={},ns="BB6Coverage.Agent1Raw134RDPump";
 const pre=["import Raw134RDPumpCore","set_option maxHeartbeats 0","set_option maxRecDepth 100000","set_option linter.unusedVariables false","set_option linter.unnecessarySimpa false","set_option linter.unusedSimpArgs false","namespace "+ns,"open BB6Coverage.Agent31Pump"];
 for(let j=0;j<4;j++){
  const lines=[...pre];for(let i=j*40;i<(j+1)*40;i++){const [a,b]=eqcases[i];lines.push("theorem eq"+i+" (n : Nat) : EqPad "+fmt(a)+" "+fmt(b)+" := by",...eqproof(a,b))}
  files["Raw134RDPumpWords"+j+".lean"]=[...lines,"end "+ns,""].join("\n");
 }
 const cfg=([q,l,r])=>"⟨"+q+", "+fmt(l)+", "+fmt(r)+"⟩";
 const move=m=>"⟨"+(m[0]==="1") +","+(m[1]==="R")+","+(m.charCodeAt(2)-65)+"⟩";
 const out=[...Array.from({length:4},(_,j)=>"import Raw134RDPumpWords"+j),"set_option maxHeartbeats 0","set_option maxRecDepth 100000","namespace "+ns,"open BB6Coverage.Agent31Pump BB6Coverage.Agent1Raw134LdLate"];
 for(let j=0;j<stages.length;j++)out.push("def B"+j+" (n : Nat) : Z0 := "+cfg(stages[j].b));
 out.push("def B"+stages.length+" (n : Nat) : Z0 := "+cfg(stages.at(-1).c));
 for(let j=0;j<stages.length;j++){
  const s=stages[j],{q,l,r,q1,lo,ro,lt,rt,mode,lp,rp,I,O}=s;
  const h="∀ L R : List Bool, run0 p k ⟨"+q+", "+wf(l)+" ++ L, "+wf(r)+" ++ R⟩ = some ⟨"+q1+", "+wf(lo)+" ++ L, "+wf(ro)+" ++ R⟩";
  out.push("theorem step"+j+" (p : PartialMachine) (k n : Nat) (h : "+h+") : Reach p "+(mode==="fixed"?"k":"(k*n)")+" (B"+j+" n) (B"+(j+1)+" n) := by","  apply lift (b := "+cfg(s.a)+") (c := "+cfg(s.d)+")","  · exact ⟨rfl,eq"+(4*j)+" n,eq"+(4*j+1)+" n⟩");
  if(mode==="fixed")out.push("  · exact h "+fmt(lt)+" "+fmt(rt));
  else out.push("  · exact "+(mode==="left"?"sweepL":"sweepR")+" p "+q+" ("+wf(lp)+") ("+wf(rp)+") ("+wf(I)+") ("+wf(O)+") k h n "+fmt(lt)+" "+fmt(rt));
  out.push("  · exact ⟨rfl,eq"+(4*j+2)+" n,eq"+(4*j+3)+" n⟩");
 }
 for(const [i,rec] of Object.entries(witness.rows)){
  const tab=rec.table.match(/.../g),ms=[tab[1],tab[7],tab[9],tab[11]];
  out.push("namespace Row"+i,"def p : PartialMachine := table "+ms.map(move).join(" "));
  let q=0,l=[],r=[];
  for(let n=0;n<rec.root;n++){
   const t=tab[2*q+(l[0]||0)];assert(t!=="---");
   if(t[1]==="R"){l=[r[0]||0,Number(t[0]),...l.slice(1)];r=r.slice(1)}else{r=[Number(t[0]),...r];l=l.slice(1)}
   q=t.charCodeAt(2)-65;
  }
  const L=l.join(""),R=r.join("");
  out.push("theorem first : Reach p "+rec.root+" ⟨0,[],[]⟩ (B0 0) := by","  refine ⟨⟨"+q+","+wf(L)+","+wf(R)+"⟩,by decide,?_⟩","  refine ⟨rfl,?_,?_⟩");
  for(const [a,b] of [[L,ex(stages[0].b[1],0)],[R,ex(stages[0].b[2],0)]]){
   const da=Math.max(0,b.length-a.length),db=Math.max(0,a.length-b.length);assert(a+"0".repeat(da)===b+"0".repeat(db));
   out.push("  · exact eqPad_of_eq "+da+" "+db+" (by decide)");
  }
  const constant=stages.filter(s=>s.mode==="fixed").reduce((v,s)=>v+s.costs[i],0),slope=stages.filter(s=>s.mode!=="fixed").reduce((v,s)=>v+s.costs[i],0);
  out.push("def cost (n : Nat) := "+constant+"+"+slope+"*n","theorem growth (n : Nat) : Reach p (cost n) (B0 n) (B0 (n+1)) := by","  have h0 := step0 p "+stages[0].costs[i]+" n (by intro L R; rfl)");
  for(let j=1;j<stages.length;j++)out.push("  have h"+j+" := reach_join h"+(j-1)+" (step"+j+" p "+stages[j].costs[i]+" n (by intro L R; rfl))");
  const clock=stages.map(s=>s.costs[i]+(s.mode==="fixed"?"":" * n")).join(" + ");
  out.push("  have h : B"+stages.length+" n = B0 (n+1) := by rfl","  rw [h] at h"+(stages.length-1),"  rw [show cost n = "+clock+" by unfold cost; omega]","  exact h"+(stages.length-1),"#print axioms first","#print axioms growth","end Row"+i);
 }
 files["Raw134RDPumpStages.lean"]=[...out,"end "+ns,""].join("\n");
 return files;
}
const raw=zlib.inflateSync(Buffer.from(fs.readFileSync(path.join(__dirname,'raw134_ld_rd_pump.json.zlib.b64'),'utf8').trim(),'base64'));
if(crypto.createHash('sha256').update(raw).digest('hex')!=='501644c7eae512065553076ff069ef4b82f6eb4fc10b1049e12d0b4efb3779bb')throw Error('witness hash');
for(const [f,s] of Object.entries(generate(JSON.parse(raw.toString()))))fs.writeFileSync(path.join(__dirname,f),s);
