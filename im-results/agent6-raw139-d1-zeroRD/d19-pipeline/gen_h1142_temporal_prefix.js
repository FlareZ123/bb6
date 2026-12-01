// Untrusted generator for the finite temporal seed-prefix certificate.
// node gen_h1142_temporal_prefix.js OUTDIR
// Compile H1142TemporalGroup{0,4,...,164}.lean then H1142TemporalJoined.lean
// using Lean 4.36.0-rc2 with H1142TemporalRows.olean in LEAN_PATH.
const T=[[1,1,1],[0,1,5],[1,1,2],[0,-1,4],[1,-1,3],[0,-1,2],[1,1,4],[0,1,3],[1,-1,1],[0,1,0],[1,1,2],null];
const S='CDEDCACDEBCEBDBCCEBBEACACDEDCACDEADEDDBCCCDDDEDDBCCEBCCCDDDEDDBCCACDECDDCDEBCBCEBEDDBCCBDDBCCEBECBCEBC';
const SEED='10010101010101010101010101010101010101010101001010101010101010101010101010110110101011010101101101010101010101011011010101010110100101010010101010101010101010101010101';
const HEADER=`import H1142TemporalRows

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

`;
const END='end BB6.Agent6H1142.Interaction\n';
const N=11,BATCH=4;
function histories(){
 let a=Array.from(SEED,Number),q=2;const hist=Array.from({length:SEED.length+1},()=>[]);let mid;
 for(let r=0;r<=N;r++){
  if(r===N)mid=a.slice(0,SEED.length);
  const w=Array.from({length:hist.length},()=>[]);w[0].push(q);
  for(let i=0;i<51;i++){
   let h=0,steps=0;
   for(;;){if(++steps>10000000)throw Error('fuel');if(h===a.length)a.push(0);const t=T[2*q+a[h]];if(!t)throw Error('fatal');a[h]=t[0];q=t[2];if(h===0&&t[1]===-1){if(q!==S.charCodeAt(2*i)-65)throw Error('wrong return');w[0].push(q);q=S.charCodeAt(2*i+1)-65;if(i!==50)w[0].push(q);break;}const edge=h+(t[1]===1?1:0);if(edge<w.length)w[edge].push(q);h+=t[1];}
  }
  for(let j=0;j<hist.length;j++)hist[j].push(w[j]);
 }
 if(a.slice(0,SEED.length).some((b,j)=>b!==mid[j]))throw Error('not periodic');
 return {pre:hist.map(ws=>ws.slice(0,N).flat()),loop:hist.map(ws=>ws[N]),mid};
}
function word(w){let r=[];for(let i=0;i<w.length;i+=2)r.push(`(${w[i]},${w[i+1]})`);return '['+r.join(',')+']';}
function generate(){
 const {pre,loop,mid}=histories(),files={},rows=[];
 for(let j=0;j<SEED.length;j+=BATCH){
  const e=Math.min(j+BATCH,SEED.length);rows.push(j);let s=HEADER;
  for(const [name,x] of [[`${j}`,j],[`End${j}`,e]])s+=`def tempPre${name} : List Pair := ${word(pre[x])}\ndef tempLoop${name} : List Pair := ${word(loop[x])}\n`;
  s+=`def tempRows${j} : List TemporalRow := [\n`;
  for(let x=j;x<e;x++)s+=`  ⟨${SEED[x]==='1'}, ${mid[x]===1}, ${word(pre[x+1])}, ${word(loop[x+1])}⟩${x<e-1?',':''}\n`;
  s+=`]\ntheorem tempRows${j}_ok : temporalCheck 4096 tempRows${j} tempPre${j} tempLoop${j} tempPreEnd${j} tempLoopEnd${j} = true := by decide +kernel\n`;
  s+=`theorem tempRows${j}_plan (n : Nat) : PrefixPlans (temporalBits tempRows${j}) (tempPre${j}++scriptRep tempLoop${j} n) (tempPreEnd${j}++scriptRep tempLoopEnd${j} n) := temporalCheck_sound 4096 _ _ _ _ _ tempRows${j}_ok n\n\n`;
  files[`H1142TemporalGroup${j}.lean`]=s+END;
 }
 let s=rows.map(j=>`import H1142TemporalGroup${j}\n`).join('')+'\n'+HEADER.slice(HEADER.indexOf('\n')+1);
 const last=rows.at(-1);
 s+=`def temporalSeedBits : List Bool := bits "${SEED}"\ndef blankPre : List Pair := tempPreEnd${last}\ndef blankLoop : List Pair := tempLoopEnd${last}\n`;
 s+=`theorem seed_temporal_prefix (n : Nat) : PrefixPlans temporalSeedBits (rightFuture (51*(11+n)) 0 2) (blankPre++scriptRep blankLoop n) := by\n  rw [rightFuture_rep,scriptRep_add]\n  have hp : scriptRep (rightFuture 51 0 2) 11 = tempPre0 := by decide +kernel\n  have hl : rightFuture 51 0 2 = tempLoop0 := by decide +kernel\n  rw [hp,hl]\n`;
 for(const j of rows)s+=`  have h${j} := tempRows${j}_plan n\n`;
 let cur='h0',expr='(temporalBits tempRows0)';for(const j of rows.slice(1)){s+=`  have c${j} := PrefixPlans.append ${cur} h${j}\n`;cur=`c${j}`;expr=`(${expr} ++ temporalBits tempRows${j})`;}
 s+=`  have hb : ${expr} = temporalSeedBits := by decide +kernel\n  rw [hb] at ${cur}\n  exact ${cur}\n#print axioms seed_temporal_prefix\n`;
 files['H1142TemporalJoined.lean']=s+END;return files;
}
if(require.main===module){const fs=require('fs'),path=require('path'),out=process.argv[2]||'.';fs.mkdirSync(out,{recursive:true});for(const [f,s] of Object.entries(generate()))fs.writeFileSync(path.join(out,f),s);}
module.exports={generate};
