// Exact finite rules and bounded regression checks for the 520 recursion.
function check() {
  const literal="1RB1LE_1RC0RA_0RD0RC_1LD1LB_1RF0LA_---1RE";
  const table=literal.split("_").flatMap(x=>[x.slice(0,3),x.slice(3)]);
  function run(t,q,l,r){
    for(let i=0;i<t;i++){
      const b=l[0]||"0";
      if(b!=="0"&&b!=="1")throw Error("read opaque L");
      const a=table[2*q+Number(b)];
      if(a==="---")throw Error("F0 at "+i);
      q=a.charCodeAt(2)-65;
      if(a[1]==="L"){l=l.slice(1);r=a[0]+r;}
      else{if(r[0]==="R")throw Error("read opaque R");l=(r[0]||"0")+a[0]+l.slice(1);r=r.slice(1);}
    }
    return [q,l,r];
  }
  function eq(t,q,l,r,Q,L,R){
    const got=run(t,q,l,r);if(JSON.stringify(got)!==JSON.stringify([Q,L,R]))throw Error(JSON.stringify({t,q,l,r,got,expected:[Q,L,R]}));
  }
  eq(2,4,"","10R",4,"011","R");
  eq(2,4,"","11R",4,"111","R");
  eq(2,4,"0L","10R",4,"011L","R");
  eq(2,4,"0L","11R",4,"111L","R");
  eq(2,4,"11L","R",4,"L","10R");
  eq(2,4,"10L","R",1,"01L","R");
  eq(2,4,"1","R",1,"01","R");
  eq(4,1,"0L","101R",1,"001L","1R");
  eq(1,1,"0L","1R",2,"11L","R");
  eq(1,2,"1L","1R",2,"10L","R");
  eq(2,2,"1L","",3,"000L","");
  eq(1,3,"0L","R",3,"L","1R");
  eq(1,3,"1L","R",1,"L","1R");
  eq(2,1,"1L","1R",4,"0L","1R");
  let macroTests=0;
  for(let j=1;j<=7;j++)for(let p=1;p<=8;p++){
    const r="10".repeat(j)+"1".repeat(p), R="1".repeat(p+4), l="11"+"10".repeat(j-1)+"11";
    eq(4*j+4*p+22,4,"10L",r,4,l+"L",R);
    eq(4*j+4*p+22,4,"1",r,4,l,R);
    macroTests+=2;
  }
  function firstReturn(q,l,r,Q,L,R,limit=10000000){
    for(let t=1;t<=limit;t++){
      [q,l,r]=run(1,q,l,r);
      if(q===Q&&l===L&&r===R)return t;
    }
    throw Error("no expected return");
  }
  function stage(j,p){return [4,"","10".repeat(j)+"1".repeat(p+3)]}
  eq(46,0,"","",...stage(2,2));
  let walkTests=0, growthTests=0;const clocks=[];
  for(let j=0;j<=5;j++)for(let p=0;p<=3;p++){
    const endp=p+4*(2**j-1), initial=[4,"10".repeat(j)+"L","10"+"1".repeat(p+1)], final=[4,"L","10".repeat(j+1)+"1".repeat(endp+1)];
    if(j===0){eq(0,...initial,...final);}else{firstReturn(...initial,...final);}
    walkTests++;
    const goalp=p+2+4*(2**j-1);
    const clock=firstReturn(...stage(j,p),...stage(j+2,goalp));
    clocks.push([j,p,clock]);growthTests++;
  }
  return {literal,finiteRules:14,macroTests,walkTests,growthTests,entry:46,clocks};
}
console.log(JSON.stringify(check(),null,2));
