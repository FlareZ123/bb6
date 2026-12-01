// Exact independent zipper checks for the recursive run-language proof.
const table="1RB0LC1RC0RE0RD1LC1LB1LA---1RF1RA1LF".match(/.../g);
const O=n=>"1".repeat(n);
const W=xs=>xs.map(O).join("0");
const S=xs=>xs.length?"0"+W(xs):"";
const F=(L,R)=>[5,"0"+L,R];
function run(z,n){
  let [q,L,R]=z;
  for(let i=0;i<n;i++){
    const a=L[0]||"0";
    if(a!=="0"&&a!=="1")throw Error("read opaque tail");
    const m=table[2*q+Number(a)];
    if(m==="---")throw Error("hole "+i);
    if(m[1]==="R"){
      const b=R[0]||"0";
      if(b!=="0"&&b!=="1")throw Error("read opaque tail");
      L=b+m[0]+L.slice(1); R=R.slice(1);
    }else{L=L.slice(1);R=m[0]+R}
    q=m.charCodeAt(2)-65;
  }
  return [q,L,R];
}
function eq(got,want,label){
  if(JSON.stringify(got)!==JSON.stringify(want))
    throw Error(label+": "+JSON.stringify({got,want}));
}
function chk(L,R,n,A,B,label){eq(run(F(L,R),n),F(A,B),label)}
chk("1","1Y",9,"101","Y","first");
chk("10X","1Y",9,"101X","Y","transfer");
chk("10X","0110Y",4,"101110X","Y","skip");
chk("10X","",19,"1X",O(5),"blank");
for(let p=2;p<=100;p++){
  chk(O(p)+"0X","1Y",p+10,"1X",O(p)+"0Y","collapse");
  chk(O(p),"1Y",p+10,"1",O(p)+"0Y","collapse end");
}
for(let c=4;c<=100;c++){
  chk("10X","0"+O(c)+"Y",6,"1110X",O(c-1)+"Y","turn");
  chk("10X","0"+O(c)+"Y",19,"1X",O(3)+"0"+O(c-2)+"Y","turn + collapse");
}
function T(xs){
  if(!xs.length)return {xs:[4],extra:0};
  const [c,d,...rest]=xs;
  if(c>=4)return {xs:[2,c-2,...xs.slice(1)],extra:0};
  if(c!==2||d<2||d===undefined)throw Error("bad grammar");
  const t=T(rest);
  return {xs:[d+3,...t.xs],extra:10*d+18+t.extra}
}
let a=3,xs=[],z=run([0,"",""],16),t=16;
eq(z,F("1",W([a,...xs])),"entry");
for(let k=0;k<200;k++){
  const y=T(xs),cost=10*a+30+y.extra;
  z=run(z,cost);t+=cost;a++;xs=y.xs;
  eq(z,F("1",W([a,...xs])),"root "+k);
}
console.log(JSON.stringify({macroChecks:4+2*99+2*97,rootReturns:200,ordinarySteps:t,a,xs}));
