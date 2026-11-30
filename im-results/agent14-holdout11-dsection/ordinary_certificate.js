/* Universal finite-horizon certificate and sharp prepared obstruction.
 * Run node ordinary_certificate.js from this directory.
 * This is an exact finite graph calculation, not an orbit sample.
 */
"use strict";
function ordinary(){
 // (1^(4k)00)*1^(4k), k>=1 independently in each run.
 return {start:0,delta:[[7,1],[7,2],[7,3],[7,4],[5,1],[6,7],[7,1],[7,7]],accept:[false,false,false,false,true,false,false,false]};
}
function inverseWitness(t,d,w,A,limit=2000000){
 const N=d.delta.length,L=w.length+1,st=[],ids=new Map(),prev=[],reads=[];
 const add=(u,v,p,i,r)=>{const k=(u*N+v)*L+p;if(ids.has(k))return;if(st.length>=limit)throw Error("inverse search limit");ids.set(k,st.length);st.push([u,v,p]);prev.push(i);reads.push(r)};
 add(0,d.start,0,-1,"");
 for(let i=0;i<st.length;i++){
   const [u,v,p]=st[i];
   if(t.accept[u]&&d.accept[v]&&p===w.length){let r="";for(let j=i;j>=0;j=prev[j])r=reads[j]+r;return r}
   for(const e of t.edges[u])if(w.startsWith(e.out,p))add(e.v,A.run({...d,start:v},e.read),p+e.out.length,i,e.read);
 }
 return null;
}
function primitive(s,max=1000000){
 const table=[[1,1,1],[0,0,1],[1,1,2],[0,0,0],[1,1,3],null,[0,1,4],[1,0,3],[1,0,5],[0,1,5],[1,0,0],[1,1,1]];
 let l=0n,r=2n*(128n*s+31n),q=3,marks=[],head=0,minHead=0,maxHead=0,maxEmptyLeftD=-Infinity;
 for(let n=0;n<max;n++){
   if(q===3&&l===0n)maxEmptyLeftD=Math.max(maxEmptyLeftD,head);
   if(q===3&&l===0n&&r%256n===62n)marks.push([n,((r/2n-31n)/128n).toString()]);
   const a=table[2*q+Number(r%2n)];
   if(!a)return {haltQuery:n+1,successfulSteps:n,state:q,l:l.toString(),r:r.toString(),marks,minHead,maxHead,maxEmptyLeftD};
   let [w,d,q2]=a;
   if(d){l=BigInt(w)+2n*l;r/=2n;head++}else{r=l%2n+2n*BigInt(w)+4n*(r/2n);l/=2n;head--}
   minHead=Math.min(minHead,head);maxHead=Math.max(maxHead,head);q=q2;
 }
 throw Error("primitive simulation cutoff");
}
function certify(A,W,B){
 const t=A.transducer(),te=A.expand(t),domain=A.preimage(te,A.all,100000).dfa,langs=[A.minimize(ordinary())];
 for(let i=0;i<20;i++){
   const ce=A.counterexample(langs[i],domain);
   if(ce!==null)throw Error("unexpected coverage failure at "+i+": "+ce);
   langs.push(W.forward(t,langs[i],A,100000));
 }
 const bad=A.counterexample(langs[20],domain);
 if(bad===null)throw Error("expected obstruction not found");
 let words=[bad];
 for(let i=19;i>=0;i--){
   const w=inverseWitness(t,langs[i],words[0],A);
   if(w===null)throw Error("no inverse at "+i);
   words.unshift(w);
 }
 const data=A.val(words[0]),p=primitive(data);
 if(data!==17582000165471911935n||p.haltQuery!==11097||p.marks.length!==21)throw Error("unexpected primitive obstruction");
 if(p.minHead!==-43||p.maxHead!==73||7+words[0].length+2!==p.maxHead||p.maxEmptyLeftD+7>p.maxHead)throw Error("suffix-locality head certificate failed");
 if(!A.accepts(ordinary(),words[0]))throw Error("witness outside ordinary language");
 for(let i=0;i<words.length;i++)if(p.marks[i][1]!==A.val(words[i]).toString())throw Error("primitive/transducer discrepancy at "+i);
 return {returnHorizon:20,images:langs.map(d=>d.delta.length),domainStates:domain.delta.length,witness:data.toString(),witnessRuns:B.rle(data),lastRuns:B.rle(A.val(bad)),primitive:p};
}
module.exports={ordinary,inverseWitness,primitive,certify};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(certify(require("./word_transducer"),require("./word_forward"),require("./word_invariant_search")),null,2));
