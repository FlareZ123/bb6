"use strict";
// Closed six-state prefix grammars for the six standard marker-birth maps.
// The proof is exhaustive equivalence of two finite automata.
const S=require("./odd-rank.js"),M=require("./marker-birth.js");
const gate1={"0RA":2,"1RA":3,"0RE":3,"1LB":3,"0RB":1,"1LA":4};
function small(f,j,q,g){
 if(q===4||q===5)return 5;
 if(q===0){
  if(g===3)return 0;if(g===2)return 1;if(g===1)return 3;
  return (j===1&&g===6||j===2&&g===4)?4:5;
 }
 if(q===1){
  if(g===1)return 1;if(g===2)return 0;if(g===0)return 2;
  return (j===1&&g===5||j===2&&g===3)?4:5;
 }
 if(q===2){
  if(g===0)return 0;
  return (j===1&&g===3||j===3&&g===4)?4:5;
 }
 if(q===3){
  if(f==="1LA"&&g===1)return 0;
  return (j===1&&gate1[f]===g||j===2&&f==="1LA"&&g===2||j===3&&f==="1RA"&&g===4)?4:5;
 }
 throw Error("state");
}
function check(){
 let rows=[];
 for(let f of S.variants){
  let {languages}=M.build(f);
  for(let j=1;j<=3;j++){
   let D=languages[j-1],Q=[[0,0,[]]],seen=new Set(["0,0"]);
   for(let i=0;i<Q.length;i++){
    let [q,s,w]=Q[i];
    if(D.acc[q]!==(s===4))throw Error(JSON.stringify({f,j,w}));
    for(let g=0;g<13;g++){
     let a=D.tr[q][g],b=small(f,j,s,g),k=[a,b].join();
     if(!seen.has(k)){seen.add(k);Q.push([a,b,w.concat(g)])}
    }
   }
   rows.push({variant:f,j,states:Q.length});
  }
 }
 return rows;
}
if(require.main===module)console.log(JSON.stringify(check(),null,2));
module.exports={small,check};
