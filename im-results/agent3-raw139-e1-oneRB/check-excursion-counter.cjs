#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
const tables=[
[7,12,11,14,14,5,0,16,20,7,24,13],
[7,12,11,14,14,5,0,16,20,7,24,7],
[7,12,11,14,14,5,0,16,22,7,24,15]];
// entry side, entry state, blocks, exit side, exit state, blocks
const rows=[
['R',3,[3],'R',2,[3]],['R',3,[2,2],'R',1,[2,1]],['R',3,[3,2],'R',1,[3,1]],
['R',3,[1],'L',3,[0]],['R',0,[2],'L',0,[0]],['R',0,[3],'L',4,[0]],
['R',4,[1],'R',2,[3]],['R',4,[2],'R',1,[2]],['R',4,[3],'R',1,[3]],
['L',1,[0],'L',4,[2]],['L',1,[1],'L',3,[1]],['L',1,[2],'R',1,[1]],['L',1,[3],'L',3,[3]],
['L',2,[0],'L',3,[1]],['L',2,[1],'R',2,[2]],['L',2,[2],'L',3,[3]],['L',2,[3],'L',0,[2]],
['R',0,[1,3],'R',2,[3,2]],['R',0,[2,3],'R',1,[2,1]],['R',0,[3,3],'R',1,[3,1]]];
function excursion(t,side,q,bs){
 const a=bs.flatMap(x=>[x&1,x>>1]);
 let h=side==='R'?a.length-1:0,n=0;
 while(h>=0&&h<a.length){
  assert(n<1000,'finite local trace limit'); const v=t[2*q+a[h]];
  assert(v!==24,'undefined query');
  a[h]=(v>>1)&1; h+=(v&1)?1:-1; q=v>>2; n++;
 }
 return {exit:[h<0?'L':'R',q,a.filter((_,i)=>!(i&1)).map((x,i)=>x+2*a[2*i+1])],n};
}
for(const t of tables){
 const costs=[];
 for(const [side,q,bs,es,eq,eb] of rows){
  const r=excursion(t,side,q,bs);
  assert.deepEqual(r.exit,[es,eq,eb]); costs.push(r.n);
 }
 assert.deepEqual([t[0],t[2],t[3],t[4],t[5]],[7,11,14,14,5]);
 console.log(JSON.stringify({table:t,localRules:rows.length,costs}));
}
