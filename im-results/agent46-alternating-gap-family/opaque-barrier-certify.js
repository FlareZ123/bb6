"use strict";
// Regular languages of terminal collision words, ending at an opaque cut.
const R=require("./inverse-exact-range.js"),T=require("./lifted-halt-ancestry.js"),
 I=require("./inverse-even.js"),L=require("./terminal-lc.js"),S=require("./terminal-safety.js"),
 E=require("./odd-rank-extended.js"),B=require("./opaque-barrier.js");
const FIVE=["0RA","1RA","0RE","1LB","0RB"],V=[...FIVE,"1LA","0LE","0LC","1LC"];
function lang(p,v,h,tail="any"){
 if(tail==="zero"&&h>0)return null;h=Math.max(h,tail==="plus"?1:0);
 const N=L.nfa(),s=N.state();let a=N.state();N.edge(s,p,a);
 if(v===true){let b=N.state();N.edge(a,"3",b);N.edge(b,"3",b);a=b}
 else if(v===null)N.edge(a,"3",a);
 for(let i=0;i<h;i++){let b=N.state();N.edge(a,"200",b);N.edge(b,"3",b);a=b}
 if(tail!=="zero"){let b=N.state();N.edge(a,"200",b);N.edge(b,"3",b);N.edge(b,"",a)}
 let b=N.state(),c=N.state(true);N.edge(a,"2",b);N.edge(b,"3",c);N.edge(c,"3",c);
 return L.det(N)
}
function copyStates(A){return A.T.map((row,t)=>row.every((e,g)=>e.length===1&&e[0][0]===t&&e[0][1].length===1&&e[0][1][0]===g)&&A.E[t].length===1&&A.E[t][0].length===0)}
function flags(D,f){
 const co=L.live(D),t0=E.variants.includes(f)?["A",1]:"A",Q=[[0,t0,""]],seen=new Set([JSON.stringify([0,t0])]);
 let halt=null,expose=null;
 for(let i=0;i<Q.length;i++){
  let [a,t,w]=Q[i];if(D.acc[a]&&!B.copying(t)&&expose===null)expose={w,t};
  if(B.copying(t))continue;
  for(let g=0;g<6;g++){let b=D.tr[a][g];if(!co[b])continue;
   for(let x=g;x<=(g===5?13:g);x++){let u=B.scanOne(f,t,x);if(u===null){if(halt===null)halt=w+g;continue}
    let k=JSON.stringify([b,u]);if(!seen.has(k)){seen.add(k);Q.push([b,u,w+g])}
   }
  }
 }
 return {halt,expose}
}
function targetEnd(max=8){
 const N=L.nfa(),s=N.state(),p=N.state(),a=N.state();let b=N.state();
 N.edge(s,"20",p);for(let g=0;g<6;g++)N.edge(p,String(g),p);N.edge(p,"20",a);N.edge(a,"3",a);N.edge(a,"20",b);
 for(let i=0;i<=max;i++){N.acc[b]=true;const c=N.state();N.edge(b,"3",c);b=c}
 return L.det(N)
}
function classify(f,D){
 let A=I.build(f),copy=copyStates(A),C={...A,E:A.E.map((e,t)=>copy[t]?[[]]:[])};
 let h=false,e=false,x=false,logs=[];
 for(let r=0;r<80&&!R.empty(D);r++){
  let z=flags(D,f),J=T.imageP(C,D,false);
  if(!R.empty(R.inter(J,T.target()))||!R.empty(R.inter(J,targetEnd())))throw Error("bad factor "+f+" "+r);
  h||=z.halt!==null;e||=!R.empty(J);x||=z.expose!==null;
  logs.push({n:D.tr.length,...z,even:!R.empty(J)});D=T.strip(T.imageP(C,D,true))
 }
 if(!R.empty(D))throw Error("limit");return {h,e,x,rounds:logs.length,logs}
}
function standard(f,d,precise=true){
 const F=S.families.filter(([p,t])=>!(precise&&FIVE.includes(f)&&p==="20201"&&t==="R"));
 return F.map(([p,t])=>lang(p+(t==="W1"?"201":""),t==="T"?false:null,Math.max(0,t==="T"?d-1:d-2))).reduce(R.union)
}
function lcCases(f,d){
 const cases=[],add=(label,p,v,h,expected)=>cases.push({label,p,v,h,expected,...classify(f,lang(p,v,h))});
 add("shortage","20",false,d-1,"even");
 for(const [b,p] of [[2,"20203"],[3,"203203"],[4,"20202"],[6,"20201"],[7,"203201"],[8,"20200"]])add("b"+b,p,false,d-1,"even");
 for(let y=0;y<=5;y++)add("direct-r0-"+y,"1"+"3".repeat(y),false,d-1,(f==="1LC"?y===0:y===0||y===2)?"halt":"even");
 for(let y=2;y<=4;y++)add("enclosed-r0-"+y,"2001"+"3".repeat(y),false,d-1,"even");
 for(let r=1;r<=2;r++)for(let s=0;s<4;s++)for(let v of [false,true])add("direct-r"+r+"-s"+s,"1"+"3".repeat(2*r+s)+(r===1?"201":"202"),v,d-2,(f==="1LC"?s===0&&!v:r===1&&s===0)?"halt":"even");
 if(f==="1LC")for(const [s,p]of ["203202","20201","203201","20200"].entries())for(let v of [false,true])add("secondary-s"+s,p,v,d-2,s===0&&!v?"halt":"even");
 return cases
}
function run(){
 const out={standard:[],lc:[],broad:[]};
 for(const f of V.slice(0,7)){
  let d=FIVE.includes(f)?2:3,z=classify(f,standard(f,d));
  if(z.h||z.x||!z.e)throw Error("shield "+f);out.standard.push({f,d,...z});
  let broad=classify(f,standard(f,2,false));out.broad.push({f,...broad})
 }
 for(const [f,d] of [["0LC",2],["0LC",3],["1LC",3],["1LC",4]]){
  let cases=lcCases(f,d),exceptions=[];
  for(const z of cases){
   const allowed=f==="0LC"&&d===2&&z.label==="direct-r0-1"||f==="1LC"&&d===3&&z.v===true&&["direct-r1-s0","direct-r2-s0","secondary-s0"].includes(z.label);
   if(allowed){if(z.h||!z.x)throw Error("exception "+f+" "+z.label);exceptions.push(z.label)}
   else if(z.x||z.h!==(z.expected==="halt")||z.e!==(z.expected==="even"))throw Error("LC "+f+" "+d+" "+z.label)
  }
  out.lc.push({f,d,cases:cases.length,exceptions,rounds:Math.max(...cases.map(z=>z.rounds))})
 }
 for(const f of ["0LC","1LC"]){
  const D=T.families().map(([p,v,t])=>lang(p,v,0,t)).reduce(R.union),z=classify(f,D);out.broad.push({f,...z})
 }
 return out
}
if(require.main===module)console.log(JSON.stringify(run(),null,2));
module.exports={lang,copyStates,flags,targetEnd,classify,standard,lcCases,run};
