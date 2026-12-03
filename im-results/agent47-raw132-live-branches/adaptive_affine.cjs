// Adaptive exact residue partition: parity splits, zero-slice peeling,
// and certified vacuity on degenerate balanced-cone cells.
const {affineCoverage}=require("./affine_return.cjs");
function balanced(n,m){return n>0&&m>0&&m%3===0&&n+m>=100&&m<=3*n+9&&3*n<=13*m+9}
function emptyCell([n,ns,m,ms]){
 return ns===0&&3*n+9<m||ms===0&&13*m+9<3*n||ns===0&&ms===0&&!balanced(n,m)
}
function adaptive(depthLimit=16,opLimit=600,peelLimit=512){
 let leaves=[],nodes=0,counts={},weights={},maxPeels=0,maxOps=0;
 function leaf(cell,kind,depth,peels,weight,result){
  const i=leaves.length;leaves.push({cell,kind,depth,peels,weight,result});
  counts[kind]=(counts[kind]||0)+1;weights[kind]=(weights[kind]||0)+weight;
  return {kind,index:i};
 }
 function rec(cell,depth,peels,weight){
  nodes++;maxPeels=Math.max(maxPeels,peels);
  if(emptyCell(cell))return leaf(cell,"dead",depth,peels,weight);
  const q=affineCoverage(0,opLimit,cell);maxOps=Math.max(maxOps,q.op);
  if(q.kind==="return")return leaf(cell,"return",depth,peels,weight,{R:q.R,op:q.op});
  if(q.kind==="split"&&depth<depthLimit){
   let axis=q.data,lo=cell.slice(),hi=cell.slice(),j=2*axis;
   hi[j]+=hi[j+1];lo[j+1]*=2;hi[j+1]*=2;
   return {kind:axis===0?"splitN":"splitM",lo:rec(lo,depth+1,peels,weight/2),hi:rec(hi,depth+1,peels,weight/2)};
  }
  // With a fixed coordinate the balanced cone bounds the other.
  // Peel one exact point at a time; the final tail is provably empty.
  if(peels<peelLimit){
   let axis=-1;
   if(cell[1]===0&&cell[3]>0)axis=1;
   else if(cell[3]===0&&cell[1]>0)axis=0;
   else if(q.kind==="boundary"){
    const [a,b]=q.data.map(Number);
    if(a>0&&b===0&&cell[1]>0)axis=0;
    else if(b>0&&a===0&&cell[3]>0)axis=1;
   }
   if(axis>=0){
    let j=2*axis,lo=cell.slice(),hi=cell.slice();lo[j+1]=0;hi[j]+=hi[j+1];
    // Zero slices have dyadic density zero; track the finite leaves
    // separately, not by pretending they carry the parent's weight.
    return {kind:axis===0?"peelN":"peelM",lo:rec(lo,depth,peels+1,0),hi:rec(hi,depth,peels+1,weight)};
   }
  }
  return leaf(cell,"open",depth,peels,weight,{kind:q.kind,data:q.data,op:q.op});
 }
 const tree=rec([23,1,21,3],0,0,1);
 return {tree,leaves,nodes,counts,weights,maxPeels,maxOps,depthLimit,opLimit,peelLimit}
}
module.exports={adaptive,emptyCell,balanced};
if(require.main===module){
 let d=Number(process.argv[2]||16),v=adaptive(d);
 if(process.argv.includes("--full"))console.log(JSON.stringify(v));
 else console.log(JSON.stringify({...v,tree:undefined,leaves:undefined,open:v.leaves.filter(l=>l.kind==="open").length},null,2));
}
