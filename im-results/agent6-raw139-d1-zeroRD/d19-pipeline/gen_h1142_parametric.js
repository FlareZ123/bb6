// Discover literal crossing chains and repeated row segments for six fixed scripts.
// Run with node gen_h1142_parametric.js > H1142ParametricScripts.lean.
// The generated Lean checks each row and proves universal pumping; simulator is untrusted.
const T=[[1,1,1],[0,1,5],[1,1,2],[0,-1,4],[1,-1,3],[0,-1,2],[1,1,4],[0,1,3],[1,-1,1],[0,1,0],[1,1,2],null];
const B='DEBCEBDBCCEB',P='BEACACDEDCACDEDCACDEBCEBDBCCEB',U='BEACACDEDCACDE',V='EBCCDCACDE',Q='BCBCEBEDDBCCBDDBCCEBECBCEBCCDE',C='BCBCEBEDDBCCBDDBCCEB';
const OPS=[['blankBase',B,'000',[]],['blankGrow',P,'101000000',[['a','101010',0]]],['blankEven',U,'101000',[['a','101010',0]]],['blankDefect',V,'010101000',[['a','101010',3]]],['blankGrowDefect',Q,'010010101010101000000',[['a','010101',0],['b','010101',9]]],['blankFinishDefect',C,'010010101000',[['a','010101',0],['b','101010',6]]]];
function rowseq(w,s){
 let a=Array.from(s,Number),cs=Array.from({length:a.length+1},()=>[]),n=0;
 for(let i=0;i<w.length;i+=2){let q=w.charCodeAt(i)-65,z=w.charCodeAt(i+1)-65,h=0;cs[0].push(q);
  for(;;){if(h>=a.length||++n>20000000)throw Error('stock or fuel');let t=T[2*q+a[h]];if(!t)throw Error('fatal');a[h]=t[0];q=t[2];if(h===0&&t[1]===-1){if(q!==z)throw Error('wrong return');cs[0].push(q);break;}cs[h+(t[1]===1?1:0)].push(q);h+=t[1];}
 }
 const words=cs.map(x=>String.fromCharCode(...x.map(c=>c+65)));
 return Array.from(s,(b,j)=>[b,String(a[j]),words[j],words[j+1]]);
}
const word=s=>'decodePairs "'+s+'".toList',bitstr=s=>'bits "'+s+'"';
const rowlit=r=>'  row '+(r[0]==='1')+' '+(r[1]==='1')+' "'+r[2]+'"';
function gen(){
 let out=[HEADER];
 for(const [name,w,base,ps] of OPS){
  const rows=rowseq(w,base),segs=[];let last=0;
  for(const [v,pat,idx] of ps){
   if(idx>last)segs.push([null,rows.slice(last,idx)]);
   const ext=rowseq(w,base.slice(0,idx)+pat+base.slice(idx)),pump=ext.slice(idx,idx+pat.length);
   if(JSON.stringify(ext.slice(0,idx).concat(ext.slice(idx+pat.length)))!==JSON.stringify(rows)||pump[0][2]!==pump.at(-1)[3])throw Error(name+' '+v);
   segs.push([v,pump]);last=idx;
  }
  if(last<rows.length)segs.push([null,rows.slice(last)]);
  out.push('def '+name+'Word : List Pair := '+word(w)+'\n');
  segs.forEach(([v,rs],i)=>{let nm=name+'Rows'+i;out.push('def '+nm+' : List Row := [\n'+rs.slice().reverse().map(rowlit).join(',\n')+']\n');out.push('theorem '+nm+'_checked : rightChainCheck 200 ('+word(rs.at(-1)[3])+') '+nm+' ('+word(rs[0][2])+') = true := by decide +kernel\n');});
  const side=j=>segs.map(([v,rs])=>{let lit=bitstr(rs.map(r=>r[j]).join(''));return v?'rep ('+lit+') '+v:lit}).concat('tail').join(' ++ ');
  out.push('theorem '+name+' '+(ps.length?ps.map(([v])=>'('+v+' : Nat)').join(' ')+' ':'')+'(tail : List Bool) :\n    RScript '+name+'Word ('+side(0)+') ('+side(1)+') := by\n');
  out.push('  have h0 := RScript.nil tail\n');
  for(let j=0;j<segs.length;j++){
   let i=segs.length-j-1,[v,rs]=segs[i],nm=name+'Rows'+i;
   if(v)out.push('  have h'+(j+1)+' := rightChain_repeat 200 '+nm+' ('+word(rs[0][2])+') '+nm+'_checked '+v+' h'+j+'\n');
   else {out.push('  have h'+(j+1)+' := rightChain_sound 200 '+nm+' ('+word(rs.at(-1)[3])+') ('+word(rs[0][2])+') '+nm+'_checked h'+j+'\n');out.push('  rw [beforeRows_tail '+nm+',afterRows_tail '+nm+'] at h'+(j+1)+'\n');}
   const inp=bitstr(rs.map(r=>r[0]).join('')),oup=bitstr(rs.map(r=>r[1]).join(''));
   out.push('  rw [show beforeRows '+nm+' [] = '+inp+' by rfl,show afterRows '+nm+' [] = '+oup+' by rfl] at h'+(j+1)+'\n');
  }
  out.push('  simpa only ['+name+'Word,List.append_assoc] using h'+segs.length+'\n\n#print axioms '+name+'\n\n');
 }
 out.push('end BB6.Agent6H1142.Interaction\n');return out.join('');
}
const HEADER="import H1142CoreRound\nimport H1142Phase2\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nnamespace BB6.Agent6H1142.Interaction\nopen BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142\n\ntheorem beforeRows_tail (rs : List Row) (u : List Bool) :\n    beforeRows rs u = beforeRows rs [] ++ u := by\n  induction rs generalizing u with\n  | nil => rfl\n  | cons r rs ih =>\n    change beforeRows rs (r.before::u) = beforeRows rs [r.before] ++ u\n    rw [ih (r.before::u), ih [r.before]]\n    simp\n\ntheorem afterRows_tail (rs : List Row) (u : List Bool) :\n    afterRows rs u = afterRows rs [] ++ u := by\n  induction rs generalizing u with\n  | nil => rfl\n  | cons r rs ih =>\n    change afterRows rs (r.after::u) = afterRows rs [r.after] ++ u\n    rw [ih (r.after::u), ih [r.after]]\n    simp\n\ntheorem rightChain_repeat (fuel : Nat) (rs : List Row) (w : List Pair)\n    (hc : rightChainCheck fuel w rs w = true) (n : Nat) {u v : List Bool}\n    (h : RScript w u v) : RScript w (rep (beforeRows rs []) n ++ u) (rep (afterRows rs []) n ++ v) := by\n  induction n with\n  | zero => exact h\n  | succ n ih =>\n    have he := rightChain_sound fuel rs w w hc ih\n    rw [beforeRows_tail,afterRows_tail] at he\n    simpa only [rep,List.append_assoc] using he\n\ntheorem RScript.append {w x : List Pair} {u v t : List Bool}\n    (h : RScript w u v) (g : RScript x v t) : RScript (w++x) u t := by\n  induction h with\n  | nil => exact g\n  | cons he _ ih => exact RScript.cons he (ih g)\n\ndef scriptRep (w : List Pair) : Nat → List Pair\n  | 0 => []\n  | n+1 => w ++ scriptRep w n\n\n";
process.stdout.write(gen());
