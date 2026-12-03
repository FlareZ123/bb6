// Emit original-source Lean proof from LD280Packet.js exact witness.
// node LD280Lean.js <witness.json> <output.lean>
const fs=require('fs');
const r=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const row=r.row,ns='BB6.Agent32Raw30ZeroRELD'+row;
const P='011',Q='001',K='110',U='011101',V='010111';
const w=s=>'['+[...s].map(c=>c==='1'?'true':'false').join(',')+']';
const word=a=>a.length===1?'(.lit '+w(a[0])+')':'(.periodic '+w(a[0])+' '+w(a[1])+' '+word(a.slice(2))+')';
const pz=z=>' (⟨'+z[0]+','+word(z[1])+','+word(z[2])+'⟩ : PZ)';
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const lines=['import Agent46AutoPump','set_option maxHeartbeats 0','set_option maxRecDepth 100000','namespace '+ns,'open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto','def table : PartialMachine := fun s => match s.1.val,s.2 with'];
const add=s=>lines.push(s);
for(let i=0;i<12;i++){let a=r.table.slice(i*3,i*3+3);if(a==='---')continue;add(' | '+(i>>1)+','+(i%2===1?'true':'false')+' => some (some ⟨'+(a[0]==='1'?'true':'false')+','+(a[1]==='R'?'true':'false')+','+(a.charCodeAt(2)-65)+'⟩)')}
add(' | _,_ => none');
add("def pWord : List Bool := "+w(P)+"\ndef qWord : List Bool := "+w(Q)+"\ndef kWord : List Bool := "+w(K)+"\ndef uWord : List Bool := "+w(U)+"\ndef vWord : List Bool := "+w(V));
add("def F (m : Nat) (R : List Bool) : Z0 := ⟨5,[],rep pWord m ++ R⟩\ndef A (n : Nat) (R : List Bool) : Z0 := ⟨0,[],"+w('0101101')+" ++ (rep uWord n ++ R)⟩");
add("def Reach (x y : Z0) : Prop := ∃ k, run0 table k x = some y\n"+
"def Positive (x y : Z0) : Prop := ∃ k, 0<k ∧ run0 table k x = some y\n"+
"theorem rr (x : Z0) : Reach x x := ⟨0,rfl⟩\n"+
"theorem rt {x y z : Z0} (h : Reach x y) (g : Reach y z) : Reach x z := by\n"+
"  obtain ⟨a,ha⟩ := h\n  obtain ⟨b,hb⟩ := g\n  exact ⟨a+b,join0 ha hb⟩\n"+
"theorem pr {x y z : Z0} (h : Positive x y) (g : Reach y z) : Positive x z := by\n"+
"  obtain ⟨a,ha,hr⟩ := h\n  obtain ⟨b,hb⟩ := g\n  exact ⟨a+b,by omega,join0 hr hb⟩\n"+
"theorem rp {x y : Z0} (h : Positive x y) : Reach x y := by\n  obtain ⟨a,_,ha⟩ := h; exact ⟨a,ha⟩\n"+
"theorem stepBlock (k : Nat) (z z' : PZ) (h : traceRun table (List.replicate k Action.step) z = some ⟨z',0,k⟩) (n : Nat) : run0 table k (z.eval n) = some (z'.eval n) := by\n"+
"  simpa only [Nat.zero_mul,Nat.zero_add] using traceRun_sound table (List.replicate k Action.step) h n\n"+
"theorem sweepBlock (op : Action) (k : Nat) (z z' : PZ) (h : action table op z = some ⟨z',k,0⟩) (n : Nat) : run0 table (k*n) (z.eval n) = some (z'.eval n) := by\n"+
"  simpa only [Nat.add_zero] using action_sound table op h n\n"+
"theorem reframe (z z' : PZ) (h : z.norm = z'.norm) (n : Nat) : run0 table 0 (z.eval n) = some (z'.eval n) := by\n"+
"  have e := congrArg (fun x : PZ => x.eval n) h\n  rw [PZ.norm_sound,PZ.norm_sound] at e\n  exact congrArg some e");
for(const x of r.closed){
  const {name,spec,path}=x, start=spec.start,goal=spec.goal;
  let chunks=[],prev=start;
  for(const a of path){
    if(!eq(prev,a.f))chunks.push({kind:'frame',f:prev,g:a.f});
    if(a.kind==='step'&&chunks.at(-1)?.kind==='steps'&&chunks.at(-1).k<80&&eq(chunks.at(-1).g,a.f)){chunks.at(-1).k++;chunks.at(-1).g=a.g;}
    else if(a.kind==='step')chunks.push({kind:'steps',f:a.f,g:a.g,k:1});
    else chunks.push(a);
    prev=a.g;
  }
  if(!eq(prev,goal))chunks.push({kind:'frame',f:prev,g:goal});
  let costs=[],hs=[];
  for(let i=0;i<chunks.length;i++){let x=chunks[i],f=pz(x.f),g=pz(x.g),h=name+'_h'+i;hs.push('('+h+' n)');
    if(x.kind==='steps'){costs.push(''+x.k);add('theorem '+h+' (n : Nat) : run0 table '+x.k+' ('+f+'.eval n) = some ('+g+'.eval n) :=\n  stepBlock '+x.k+f+g+' (by decide) n');}
    else if(x.kind==='frame'){costs.push('0');add('theorem '+h+' (n : Nat) : run0 table 0 ('+f+'.eval n) = some ('+g+'.eval n) :=\n  reframe'+f+g+' (by decide) n');}
    else {let op=x.side===1?'(.left '+w(x.p)+' '+w(x.op)+' '+w(x.I)+' '+w(x.O)+' '+word(x.tail)+' '+word(x.ot)+' '+x.k+')':'(.right '+w(x.op)+' '+w(x.p)+' '+w(x.I)+' '+w(x.O)+' '+word(x.ot)+' '+word(x.tail)+' '+x.k+')';costs.push(x.k+'*n');add('theorem '+h+' (n : Nat) : run0 table ('+x.k+'*n) ('+f+'.eval n) = some ('+g+'.eval n) :=\n  sweepBlock '+op+' '+x.k+f+g+' (by decide) n');}
  }
  add('theorem raw_'+name+' (n : Nat) : run0 table ('+spec.A+'*n+'+spec.B+') ('+pz(start)+'.eval n) = some ('+pz(goal)+'.eval n) := by\n  rw [show '+spec.A+'*n+'+spec.B+'='+costs.join('+')+' by omega]\n  exact '+hs.reduce((a,b)=>'(join0 '+a+' '+b+')'));
}
add("theorem doubleRep (n : Nat) : rep (pWord++pWord) n = rep pWord (2*n) := by\n  induction n with\n  | zero => rfl\n  | succ n ih =>\n    rw [rep,ih,show 2*(n+1)=2+2*n by omega,← rep_add]\n    rfl");
for(const [name,m,suffix,typ,target,tail,B] of [['odd',1,'','F',1,'01',54],['odd0',1,'0','F',1,'01',54],['odd001',1,'001','F',1,'0111',62],['even',2,'','A',0,'',59],['even001',2,'001','A',0,'11',67]]){
  const l='rep pWord '+m+' ++ (rep (pWord++pWord) n ++ '+w(suffix)+')';
  const rr=typ==='F'?'pWord ++ (vWord ++ (rep vWord n ++ '+w(tail)+'))':w('0101101')+' ++ (uWord ++ (rep uWord n ++ '+w(tail)+'))';
  const goal=typ==='F'?'F 1 (rep vWord (n+1) ++ '+w(tail)+')':'A (n+1) '+w(tail);
  add('theorem '+name+' (n : Nat) : Positive (F (2*n+'+m+') '+w(suffix)+') ('+goal+') := by\n  refine ⟨34*n+'+B+',by omega,?_⟩\n  have h := raw_'+name+' n\n  change run0 table (34*n+'+B+') ⟨5,[],'+l+'⟩ = some ⟨'+(typ==='F'?5:0)+',[],'+rr+'⟩ at h\n  rw [doubleRep] at h\n  exact h');
}
for(const [name,p,y,d,B,A] of [['last1','001'+U,'',11,288,36],['last11','001'+U+'11','',11,290,36],['finish01','01','',3,19,6],['finish0111','0111','0',3,21,6]]){
  add('theorem '+name+' (n : Nat) : Reach (F (n+1) '+w(p)+') (F (n+'+d+') '+w(y)+') := by\n  refine ⟨'+A+'*n+'+B+',?_⟩\n  have h := raw_'+name+' n\n  change run0 table ('+A+'*n+'+B+') ⟨5,[],pWord++(rep pWord n++'+w(p)+')⟩ = some ⟨5,[],rep pWord '+d+'++(rep pWord n++'+w(y)+')⟩ at h\n  rw [← List.append_assoc (rep pWord '+d+') (rep pWord n),rep_add,show '+d+'+n=n+'+d+' by omega] at h\n  exact h');
}
add("theorem rotate2 (n : Nat) : [true,true] ++ rep pWord n = rep kWord n ++ [true,true] := by\n"+
"  induction n with\n  | zero => rfl\n  | succ n ih =>\n    change [true,true,false,true,true] ++ rep pWord n = kWord ++ (rep kWord n ++ [true,true])\n    change kWord ++ ([true,true] ++ rep pWord n) = _\n    rw [ih]");
add("theorem rule (n i d e : Nat) (p y : List Bool)\n"+
"    (mid : ∀ L R : List Bool, run0 table i ⟨1,[false,false,false,true]++L,[true,true]++(p++R)⟩ = some ⟨5,rep qWord d++L,rep pWord e++(y++R)⟩)\n"+
"    (R : List Bool) : Reach (F (n+1) (p++R)) (F (d+n+e) (y++R)) := by\n"+
"  have h0 : run0 table 5 (F (n+1) (p++R)) = some ⟨1,[false,false,false,true],[true,true]++(rep pWord n++(p++R))⟩ := by rfl\n"+
"  have rot := congrArg (fun x : List Bool => x++(p++R)) (rotate2 n)\n"+
"  simp only [List.append_assoc] at rot\n  rw [rot] at h0\n"+
"  have h1 := sweepR table 1 [false,false,false,true] [] kWord qWord 3 (by intro L R; rfl) n [] ([true,true]++(p++R))\n"+
"  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1\n"+
"  have h2 := mid (rep qWord n) R\n  rw [rep_add] at h2\n"+
"  have h3 := sweepL table 5 [] [] qWord pWord 3 (by intro L R; rfl) (d+n) [] (rep pWord e++(y++R))\n"+
"  simp only [List.nil_append,List.append_nil] at h3\n"+
"  rw [← List.append_assoc (rep pWord (d+n)) (rep pWord e),rep_add] at h3\n"+
"  exact ⟨5+3*n+i+3*(d+n),join0 (join0 (join0 h0 h1) h2) h3⟩");
for(const [name,p,y,i,d,e] of r.rules){
  add('theorem '+name+' (n : Nat) (R : List Bool) : Reach (F (n+1) ('+w(p)+'++R)) (F (n+'+(d+e)+') ('+w(y)+'++R)) := by\n  have h := rule n '+i+' '+d+' '+e+' '+w(p)+' '+w(y)+' (by intro L R; rfl) R\n  rw [show '+d+'+n+'+e+'=n+'+(d+e)+' by omega] at h\n  exact h');
}
let seq=r.rules.slice(1,7).map(a=>a[0]).concat('r101');
function chain(name,start,out,ruleNames){
 add('theorem '+name+' (n : Nat) (R : List Bool) : Reach (F (n+1) ('+start+')) (F (n+'+(name==='pair'?12:5)+') ('+out+')) := by');
 let inc=0,hs=[];
 for(let i=0;i<ruleNames.length;i++){const rule=r.rules.find(a=>a[0]===ruleNames[i]);let h='h'+i;add('  have '+h+' := '+rule[0]+' (n+'+inc+') R');inc+=rule[4]+rule[5]-1;hs.push(h);}
 add('  exact '+hs.reduce((a,b)=>'(rt '+a+' '+b+')'));
}
chain('pair',w('001'+U+U)+'++R',w('001')+'++R',seq);
chain('packet',w(V)+'++R','R',['rV0','rV1']);
add("theorem pairRep (k n : Nat) (R : List Bool) : Reach\n"+
"    (F (n+1) ([false,false,true]++(rep (uWord++uWord) k++R)))\n"+
"    (F (n+11*k+1) ([false,false,true]++R)) := by\n"+
"  induction k generalizing n with\n"+
"  | zero => exact rr _\n"+
"  | succ k ih =>\n"+
"    have h := pair n (rep (uWord++uWord) k++R)\n"+
"    have g := ih (n+11)\n"+
"    rw [show n+11+11*k+1=n+11*(k+1)+1 by omega] at g\n"+
"    exact rt h g");
add("theorem packetRep (k n : Nat) (R : List Bool) : Reach\n"+
"    (F (n+1) (rep vWord k++R)) (F (n+4*k+1) R) := by\n"+
"  induction k generalizing n with\n"+
"  | zero => exact rr _\n"+
"  | succ k ih =>\n"+
"    have h := packet n (rep vWord k++R)\n"+
"    have g := ih (n+4)\n"+
"    rw [show n+4+4*k+1=n+4*(k+1)+1 by omega] at g\n"+
"    exact rt h g");
add("theorem enter (n : Nat) (R : List Bool) : Reach (A n R) (F 3 ([false,false,true]++(rep uWord n++R))) := by\n"+
"  have h : run0 table 16 (A n R) = some (F 2 ([true,false,true]++(rep uWord n++R))) := by rfl\n"+
"  exact rt ⟨16,h⟩ (r101 1 (rep uWord n++R))");
add("theorem seed : Reach ⟨0,[],[]⟩ (A 2 []) := ⟨146,by decide⟩\n"+
"theorem initial : Reach ⟨0,[],[]⟩ (F 4163 []) := by\n"+
"  have h0 := rt seed (enter 2 [])\n"+
"  have h1 := rt h0 (pairRep 1 2 [])\n"+
"  have h2 := rt h1 (rp (even001 6))\n"+
"  have h3 := rt h2 (enter 7 [true,true])\n"+
"  have h4 := rt h3 (pairRep 3 2 (uWord++[true,true]))\n"+
"  have h5 := rt h4 (last11 35)\n"+
"  have h6 := rt h5 (rp (even 22))\n"+
"  have h7 := rt h6 (enter 23 [])\n"+
"  have h8 := rt h7 (pairRep 11 2 uWord)\n"+
"  have h9 := rt h8 (last1 123)\n"+
"  have h10 := rt h9 (rp (even 66))\n"+
"  have h11 := rt h10 (enter 67 [])\n"+
"  have h12 := rt h11 (pairRep 33 2 uWord)\n"+
"  have h13 := rt h12 (last1 365)\n"+
"  have h14 := rt h13 (rp (even 187))\n"+
"  have h15 := rt h14 (enter 188 [])\n"+
"  have h16 := rt h15 (pairRep 94 2 [])\n"+
"  have h17 := rt h16 (rp (odd001 518))\n"+
"  have h18 := rt h17 (packetRep 519 0 [false,true,true,true])\n"+
"  have h19 := rt h18 (finish0111 2076)\n"+
"  have h20 := rt h19 (rp (odd0 1039))\n"+
"  have h21 := rt h20 (packetRep 1040 0 [false,true])\n"+
"  exact rt h21 (finish01 4160)");
add("theorem oddGrowth (n : Nat) : Positive (F (2*n+1) []) (F (4*n+7) []) := by\n"+
"  have h := odd n\n"+
"  have g := packetRep (n+1) 0 [false,true]\n"+
"  rw [show 0+4*(n+1)+1=4*n+5 by omega] at g\n"+
"  have j := finish01 (4*n+4)\n"+
"  rw [show 4*n+4+1=4*n+5 by omega,show 4*n+4+3=4*n+7 by omega] at j\n"+
"  exact pr (pr h g) j\n"+
"theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by\n"+
"  have live : ∀ k, ∃ t n, k≤t ∧ run0 table t ⟨0,[],[]⟩ = some (F (2*n+1) []) := by\n"+
"    intro k\n    induction k with\n"+
"    | zero =>\n      obtain ⟨t,h⟩ := initial\n      exact ⟨t,2081,by omega,h⟩\n"+
"    | succ k ih =>\n      obtain ⟨t,n,ht,hr⟩ := ih\n"+
"      obtain ⟨u,hu,he⟩ := oddGrowth n\n"+
"      rw [show 4*n+7=2*(2*n+3)+1 by omega] at he\n"+
"      exact ⟨t+u,2*n+3,by omega,join0 hr he⟩\n"+
"  intro k\n  obtain ⟨t,n,ht,hr⟩ := live k\n"+
"  have hz : (Agent50Zipper.zrun table t start).map project = some (F (2*n+1) []) := (run_project table t start).trans hr\n"+
"  cases h : Agent50Zipper.zrun table t start with\n"+
"  | none => simp [h] at hz\n"+
"  | some z =>\n    have e := Agent50Zipper.zrun_sound table m hm t start z h\n"+
"    rw [start_embed] at e\n    rw [show t=k+(t-k) by omega,run_append] at e\n"+
"    cases he : run m k blank with\n"+
"    | none => change run m k (emptyAt 0) = none at he; simp [he] at e\n"+
"    | some c => rfl\n"+
"#print axioms never\nend "+ns);
fs.writeFileSync(process.argv[3],lines.join('\n')+'\n');
