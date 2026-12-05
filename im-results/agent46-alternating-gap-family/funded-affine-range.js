// Exact intersection of all depth 4--6 funded LA5 predecessor families with R_d.
// No truncation of the shared parameter K. Each accepted set is ultimately periodic.
const ex = require("./inverse-exact-range.js");
function families(){
  const F=[];
  function add(d,m,head,a,base=225){
    F.push({d,m,head,a,k0:Math.max(36,Math.ceil((base-a)/9))});
  }
  add(4,1,[],1);
  for(let q=0;q<125;q++){
    add(4,9*q+4,[],-8-27*q);
    add(4,9*q+7,[],-17-27*q);
  }
  const p=625;
  for(let q=1;q<=p-3;q++)add(5,9*q+1,[1125],225+152-24*q-6*p);
  for(let q=0;q<=p-3;q++)add(5,9*q+5,[1126],225+138-24*q-6*p);
  for(const [m,s,a] of [[9*p-4,1,162],[9*p-13,1,186],[9*p-8,0,176],[9*p-17,0,200]])
    add(5,m,[1125+s],225+a-30*p);
  add(6,9*3125-4,[5625,1125],225+161-30*3125);
  return F;
}
function makeJump(D){
  const jump=[Int32Array.from(D.tr,r=>r[3])];
  return (q,n)=>{
    if(!Number.isSafeInteger(n)||n<0)throw Error("unsafe exponent");
    let i=0;
    while(n>0){
      if(!jump[i])jump[i]=Int32Array.from(jump[i-1],s=>jump[i-1][s]);
      if(n%2)q=jump[i][q];
      n=Math.floor(n/2);i++;
    }
    return q;
  };
}
function classifier(D){
  const jump=makeJump(D),n=D.tr.length;
  const tail=Array.from({length:n},(_,q)=>D.acc[D.tr[jump(D.tr[jump(D.tr[q][4],14)][4],1)][2]]);
  return z=>{
    let q=D.tr[jump(D.tr[D.tr[0][2]][0],z.m)][4];
    for(const x of z.head)q=D.tr[jump(q,x)][4];
    q=jump(q,z.a+9*z.k0);
    const seen=new Map(),seq=[];
    while(!seen.has(q)){seen.set(q,seq.length);seq.push(q);q=jump(q,9)}
    const start=seen.get(q),per=seq.length-start,finite=[],rays=[];
    for(let j=0;j<seq.length;j++){
      let r=jump(D.tr[seq[j]][4],75+2*(z.k0+j));
      if(j<start){if(tail[r])finite.push(z.k0+j);continue}
      const vis=new Map(),arr=[];
      while(!vis.has(r)){vis.set(r,arr.length);arr.push(r);r=jump(r,2*per)}
      const s=vis.get(r),p2=arr.length-s;
      for(let k=0;k<arr.length;k++)if(tail[arr[k]]){
        let a=z.k0+j+k*per;
        if(!Number.isSafeInteger(a)||!Number.isSafeInteger(per*p2))throw Error("unsafe period");
        if(k<s)finite.push(a);else rays.push([a,per*p2]);
      }
    }
    return {finite,rays};
  };
}
function classify(D,F){
  const one=classifier(D),by={},emptyFamilies=[];
  for(const z of F){
    let b=by[z.d]??={total:0,empty:0,finite:0,infinite:0,maxK:0,finiteParams:0};b.total++;
    let v=one(z);
    if(v.rays.length)b.infinite++;
    else if(v.finite.length){b.finite++;b.finiteParams+=v.finite.length;b.maxK=Math.max(b.maxK,...v.finite)}
    else {b.empty++;emptyFamilies.push(z)}
  }
  return {counts:by,emptyFamilies};
}
function run(max=150){
  const A=ex.build("1LA"),F=families();
  let R=ex.union(ex.prefix([2,0]),ex.prefix([3])),root=ex.prefix([2,0,2]);
  root.tr[3]=Array(5).fill(4);
  for(let i=0;i<=max;i++){
    if(i)R=ex.inter(R,ex.union(root,ex.image(A,R,500000)));
    if([0,10,20,40,60,80,100,120,150,max].includes(i)){
      const r=classify(R,F);
      console.log(JSON.stringify({i,states:R.tr.length,counts:r.counts,...(i===max?{emptyFamilies:r.emptyFamilies}:{})}));
    }
  }
}
if(require.main===module)run(Number(process.argv[2]??150));
module.exports={families,classifier,classify,run};
