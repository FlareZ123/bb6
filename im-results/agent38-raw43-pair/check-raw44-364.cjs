// Independent finite-rule and recurrence-instance checks; node this file.
function check() {
  const literal="1RB1LE_1RC0RA_0RD1RC_1LD1LB_0LA0LF_---0RA";
  const table=literal.split("_").flatMap(x=>[x.slice(0,3),x.slice(3)]);
  function run(t,q,l,r) {
    for(let i=0;i<t;i++){
      const b=l[0]||"0";
      if(b!=="0"&&b!=="1") throw Error("read opaque left tail");
      const op=table[2*q+Number(b)];
      if(op==="---") throw Error(`F0 at step ${i}`);
      const w=op[0],dir=op[1];q=op.charCodeAt(2)-65;
      if(dir==="L"){ l=l.slice(1); r=w+r; }
      else{
        if(r[0]==="R") throw Error("read opaque right tail");
        l=(r[0]||"0")+w+l.slice(1); r=r.slice(1);
      }
    }
    return [q,l,r];
  }
  function eq(t,q,l,r,Q,L,R){
    const got=run(t,q,l,r);
    if(JSON.stringify(got)!==JSON.stringify([Q,L,R])) throw Error(JSON.stringify({t,q,l,r,got,expected:[Q,L,R]}));
  }
  eq(2,4,"0","R",1,"01","R");
  eq(4,1,"0L","101R",1,"011L","1R");
  eq(8,1,"0L","1",4,"0L","111");
  eq(9,1,"0L","11",4,"01L","111");
  eq(4,4,"0111L","R",0,"00L","10R");
  eq(2,0,"0L","10R",0,"001L","R");
  eq(3,0,"0L","11R",4,"01L","1R");
  eq(10,0,"0L","1",4,"001L","111");
  eq(2,4,"010L","R",4,"0L","10R");
  eq(12,4,"001L","111",4,"01111L","111");
  function stage(n,b){return [4,"0","1"+"01".repeat(n-1)+"1".repeat(b)]}
  eq(33,0,"","",...stage(3,1));
  for(let k=0;k<=30;k++){
    for(const b of [0,1]){
      const n=3*k+2+b;
      const t=b?24*k*k+94*k+53:24*k*k+70*k+27;
      eq(t,...stage(n,b),...stage(2*n-1,1-b));
    }
  }
  return {literal,arbitraryTailRules:10,blankEntry:33,returnInstances:62,returnMap:"(n,b) -> (2*n-1,1-b)"};
}
console.log(JSON.stringify(check(),null,2));
