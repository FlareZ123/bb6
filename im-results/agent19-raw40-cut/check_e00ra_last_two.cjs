#!/usr/bin/env node
'use strict';
// Exact finite local premises; undefined reads of unknown suffixes are rejected.
function check(){
 const eq=(a,b,msg)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(msg+" "+JSON.stringify({a,b}))};
 const t2482="1RB0LE_1RC1RF_0RD---_1LD1LA_0RA1LE_1RA0LA",t1928="1RB0LE_1RC1RB_0RD0RF_1LD1LA_0RA1LE_---0LD";
 function verify(table,{word,left="",q=0,h=0,steps,out,oq,oh,blankL=false,blankR=false}){
  const p=table.replaceAll("_","").match(/.../g).map(x=>x==="---"?null:[+x[0],x[1]==="R"?1:-1,x.charCodeAt(2)-65]);
  const tape=new Map([...word].map((x,i)=>[i,+x]));[...left].forEach((x,i)=>tape.set(i-left.length,+x));
  const get=i=>tape.has(i)?tape.get(i):i< -left.length&&blankL||i>=word.length&&blankR?0:undefined;
  let min=Infinity,max=-Infinity;
  for(let i=0;i<steps;i++){const b=get(h);if(b===undefined)throw Error("read unknown suffix "+JSON.stringify({word,left,i,h,q}));const m=p[q*2+b];if(!m)throw Error("undefined transition "+JSON.stringify({word,i,h,q}));min=Math.min(min,h);max=Math.max(max,h);tape.set(h,m[0]);h+=m[1];q=m[2]}
  eq([q,h],[oq,oh],"endpoint state/head");
  for(let i=-left.length;i<Math.max(word.length,out.length-left.length);i++)eq(get(i),+(out[i+left.length]??"0"),"endpoint tape "+word+" at "+i);
  for(const [i,b] of tape)if(i< -left.length||i>=out.length-left.length)eq(b,0,"outside endpoint nonzero");
  return {steps,min,max};
 }
 const P="0001",O="11111",D=["1111","0111","1011","0011","1100","0100","1000","0000"].flatMap(x=>[x+"0",x+"1"]);
 const common={oq:0,oh:0,blankL:true};
 verify(t2482,{...common,word:"000000000",steps:16,out:P,blankR:true});
 verify(t2482,{word:P+"00001",steps:7,out:O+P,oq:0,oh:5});
 verify(t2482,{...common,word:"1111",steps:10,out:P});
 const rows=[];
 for(const d of D.filter(x=>x!=="00001")){
  let W,b,h,S,c;
  switch(d.slice(0,4)){
   case "1111":W="11100"+d.slice(1);b=8;h=2;S="0111"+d[4];c=38;break;
   case "0111":W="111110"+d.slice(2);b=8;h=4;S="1011"+d[4];c=24;break;
   case "1011":W="11100"+d.slice(1);b=8;h=2;S="0011"+d[4];c=38;break;
   case "0011":W="11111100"+d[4];b=11;h=5;S="1100"+d[4];c=28;break;
   case "1100":W="11100"+d.slice(1);b=8;h=2;S="0100"+d[4];c=38;break;
   case "0100":W="111110"+d.slice(2);b=8;h=4;S="1000"+d[4];c=24;break;
   case "1000":W="11100"+d.slice(1);b=8;h=2;S="0000"+d[4];c=38;break;
   case "0000":W="111110111";b=14;h=4;S="10111";c=30;break;
  }
  verify(t2482,{word:P+d,steps:b,out:W,oq:4,oh:h});
  eq(W.slice(0,h+1),"1".repeat(h+1),"E scan");
  verify(t2482,{...common,word:P+d,steps:c,out:P+S});
  const pair=("1"+W).match(/.{5}/g);
  eq(pair.length,2,"carried pair");eq(pair.every(x=>D.includes(x)),true,"digit alphabet closure");eq(D.includes(S),true,"direct digit alphabet closure");
  rows.push({d,b,h,W,c,S,pair});
 }
 verify(t2482,{...common,word:P+"00000",steps:30,out:P+"10111",blankR:true});
 verify(t2482,{word:P+"00000",steps:14,out:"111110111",oq:4,oh:4,blankR:true});
 verify(t1928,{...common,word:"0".repeat(7),steps:58,out:"0110001",blankR:true});
 verify(t1928,{word:"011001",steps:6,out:"111101",oq:0,oh:4});
 verify(t1928,{word:"01001",steps:5,out:"11101",oq:0,oh:3});
 verify(t1928,{word:"01000",steps:8,out:"10111",oq:4,oh:0});
 verify(t1928,{word:"011000",steps:9,out:"110111",oq:4,oh:1});
 verify(t1928,{word:"11",left:"11",q:2,h:0,steps:4,out:"1110",oq:0,oh:-2});
 verify(t1928,{word:"11",left:"11",q:2,h:0,steps:5,out:"0110",oq:4,oh:-3});
 for(const table of [t1928,t2482]){
  verify(table,{word:"1",q:4,steps:1,out:"1",oq:4,oh:-1});
  verify(table,{word:"0",q:4,steps:1,out:"0",oq:0,oh:1});
  verify(table,{word:"1",left:"0",steps:2,out:"00",oq:0,oh:0});
 }
 verify(t1928,{word:"0",steps:1,out:"1",oq:1,oh:1});
 verify(t1928,{word:"1",q:1,steps:1,out:"1",oq:1,oh:1});
 verify(t1928,{word:"0",q:1,steps:1,out:"1",oq:2,oh:1});
 return {t2482,t1928,rows,allFinitePremisesPassed:true};
}
console.log(JSON.stringify(check(),null,2));
