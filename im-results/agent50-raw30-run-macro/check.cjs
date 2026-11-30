"use strict";
/* Independent exact run/gap macro certificate.
   Literal partial machine 1RB0LE1RC0RF0RD0LD1LB1RE1LA0LC0RA---.
   No search depth is used in the safety proof. The finite abstract graph
   is closed under all count-class possibilities. */
const tm=[[1,1,1],[0,-1,4],[1,1,2],[0,1,5],[0,1,3],[0,-1,3],
          [1,-1,1],[1,1,4],[1,-1,0],[0,-1,2],[0,1,0],null];
const assert=(p,msg)=>{if(!p)throw Error(msg);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);

// Exact finite symbolic tape identities. L and R are outward prefixes;
// tails are arbitrary, disjoint variables. A read of an unknown tail fails.
// Compare the whole explicitly known interval, preserving both unknown
// tail boundaries (so the identity holds for every extension).
function identity(name,q,scan,L,R,cost,q2,scan2,L2,R2,delta){
  let a=new Map([[0,+scan]]);
  for(let i=0;i<L.length;i++)a.set(-i-1,+L[i]);
  for(let i=0;i<R.length;i++)a.set(i+1,+R[i]);
  const low=-L.length,high=R.length;
  let h=0;
  for(let t=0;t<cost;t++){
    assert(a.has(h),name+": unknown-tail read at "+t);
    let z=tm[2*q+a.get(h)];assert(z,name+": undefined transition");
    a.set(h,z[0]);h+=z[1];q=z[2];
  }
  assert(h===delta&&q===q2&&a.get(h)===+scan2,name+": endpoint");
  assert(h-L2.length===low&&h+R2.length===high,name+": tail alignment");
  for(let i=0;i<L2.length;i++)assert(a.get(h-1-i)===+L2[i],name+": left "+i);
  for(let i=0;i<R2.length;i++)assert(a.get(h+1+i)===+R2[i],name+": right "+i);
}
function primitives(){
  // F0 right motion.
  identity("F0-gap0",5,0,"0","1",5,5,0,"01","",1);
  identity("F0-gap1",5,0,"","010",3,5,0,"010","",3);
  // F0 sweep entry; gap3 requires the zero after the first 1.
  identity("F0-gap2",5,0,"01","001",16,0,1,"","10101",-2);
  identity("F0-gap3",5,0,"01","00010",18,0,1,"","1010101",-2);
  identity("F0-blank",5,0,"0","0000",17,0,1,"","10001",-1);
  // S = A1 in an effective left run; R is unchanged tail.
  identity("S-long",0,1,"111","",5,0,1,"","100",-3);
  identity("S-one",0,1,"00","",4,5,0,"01","",0);
  identity("S-two-next",0,1,"1001","",10,0,1,"","1010",-4);
  identity("S-two-end",0,1,"1000","",12,5,0,"01","10",-2);
  identity("S-three",0,1,"1100","",8,0,1,"","1000",-4);
  // S-three-end follows S-three by S-one on the blank left tail.
  // Independently check the blank-start entry.
  let a=new Map(),h=0,q=0;
  for(let t=0;t<20;t++){
    let z=tm[2*q+(a.get(h)||0)];assert(z,"seed hole");
    a.set(h,z[0]);h+=z[1];q=z[2];
  }
  assert(q===5&&!(a.get(h)||0),"seed state");
  let ones=[...a].filter(([i,b])=>b).map(([i])=>i-h).sort((a,b)=>a-b);
  assert(eq(ones,[-2,1,5]),"seed tape "+ones);
}

// Abstract stack encoding: pairs (symbol,countClass), top first.
// 1 = one, 2 = two, 3 = odd >=3, 4 = even >=4.
// For left, a,b,c,d,e denote runs of 1,2,3,4,5 ones.
// For right, 0,1,2,3 are gaps after a 1; x is the final 1.
// Empty right iff control E. A/B/C/D mean leading gap 0/1/2/3.
// S denotes A1 left-sweep phase, with right word beginning at a 1.
const inc=[0,2,3,4,3];
const dec=[[],[0],[1],[2,4],[3]];
function pop(s){
  assert(s.length>=2,"pop empty");
  let v=s[0],n=+s[1],rest=s.slice(2);
  assert(n>=1&&n<=4,"bad count");
  return dec[n].map(d=>[v,d?v+d+rest:rest]);
}
function push(s,v){
  if(s[0]!==v)return v+"1"+s;
  return v+inc[+s[1]]+s.slice(2);
}
function prepend(s,w){for(let i=w.length-1;i>=0;i--)s=push(s,w[i]);return s;}
function up(a){return String.fromCharCode(a.charCodeAt(0)+1);}
function validStack(s,alphabet){
  if(s.length%2)return false;
  for(let i=0;i<s.length;i+=2){
    if(!alphabet.includes(s[i])||!"1234".includes(s[i+1])||s[i]===s[i-2])return false;
  }return true;
}
function valid([l,r,M]){
  if(!l||!validStack(l,"abcde")||!validStack(r,"0123x"))return false;
  if(!"ABCDES".includes(M)||M.length!==1)return false;
  if(M==="E")return !r;
  return r.endsWith("x1")&&r.indexOf("x")===r.length-2;
}
function successors([l,r,M]){
  assert(valid([l,r,M]),"malformed state "+[l,r,M]);
  let a=l[0],j=r[0],out=[];
  let add=(l,r,m)=>out.push([l,r,m]);
  if(M==="A"){
    for(let [_,ll] of pop(l))for(let [j,rr] of pop(r))
      add(push(ll,up(a)),rr,"ABCDE"["0123x".indexOf(j)]);
  }else if(M==="B"){
    assert(j!=="0","unsafe F0 gap1 then adjacent pair");
    for(let [j,rr] of pop(r))add(push(l,"a"),rr,"ABCDE"[j==="x"?4:+j-1]);
  }else if(M==="C"){add(l,prepend(r,"11"),"S");
  }else if(M==="D"){
    assert(j!=="0","unsafe F0 gap3 then adjacent pair");
    for(let [j,rr] of pop(r))add(l,prepend(rr,"111"+(j==="x"?"x":+j-1)),"S");
  }else if(M==="E"){
    for(let [_,ll] of pop(l))add(push(ll,up(a)),"31x1","S");
  }else if(M==="S"){
    for(let [_,ll] of pop(l)){
      if(a>="d")add(push(ll,String.fromCharCode(a.charCodeAt(0)-3)),push(r,"2"),"S");
      else if(a==="a"){
        if(!ll)add("a1",r,"A");
        else for(let [b,lll] of pop(ll))add(push(lll,up(b)),r,"A");
      }else if(a==="b"){
        if(!ll)add("a1",push(r,"1"),"A");
        else add(ll,prepend(r,"11"),"S");
      }else if(a==="c"){
        if(!ll)add("a1",push(r,"3"),"A");
        else for(let [b,lll] of pop(ll))add(push(lll,up(b)),push(r,"3"),"S");
      }
    }
  }
  assert(out.length>0,"dead macro");
  for(let z of out)assert(valid(z),"escaped alphabet/grammar "+z+" from "+[l,r,M]);
  return out;
}
const seed=["a1","31x1","A"];
const key=z=>z.join("|");
function build(){
  let rows=[seed],seen=new Set([key(seed)]);
  for(let i=0;i<rows.length;i++){
    for(let z of successors(rows[i]))if(!seen.has(key(z))){seen.add(key(z));rows.push(z);}
    assert(rows.length<10000,"certificate did not close");
  }
  return rows;
}
function verify(rows){
  primitives();
  let set=new Set(rows.map(key));
  assert(set.size===rows.length&&set.has(key(seed)),"bad roster");
  let edges=0,groups=0,mode={},maxL=0,maxR=0;
  for(let z of rows){
    let dest=successors(z);
    for(let d of dest)assert(set.has(key(d)),"unclosed edge "+z+" => "+d);
    edges+=dest.length;groups=Math.max(groups,(z[0].length+z[1].length)/2);
    maxL=Math.max(maxL,z[0].length/2);maxR=Math.max(maxR,z[1].length/2);
    mode[z[2]]=(mode[z[2]]||0)+1;
  }
  return {states:rows.length,edges,maxCombinedGroups:groups,maxL,maxR,mode};
}
if(require.main===module){
  const fs=require("fs"),rows=process.argv[2]==="--verify"?
    JSON.parse(fs.readFileSync(process.argv[3],"utf8")):build();
  let result=verify(rows);console.log(JSON.stringify(result));
  if(process.argv[2]==="--write")fs.writeFileSync(process.argv[3],JSON.stringify(rows)+"\n");
}
module.exports={build,verify,primitives,successors};
