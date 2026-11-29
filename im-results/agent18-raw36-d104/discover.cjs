#!/usr/bin/env node
// Reproduce corrected D104 candidate partition, using current corrected search.
// Run from any directory: node discover.cjs 0 1 ... 23
// Source/kernel checks are required before using the results as Covers.
const fs=require('fs'), path=require('path');
const {makeSearch}=require('../agent29-raw36/search.cjs');
const e=makeSearch(['000'],{short:80,period:60,long:2000,longPeriod:256,maxNodes:1200000});
const parent=e.parse('1RB---_1RC---_0RD---_0LD0LE_------_------');
const q=e.short(parent);if(JSON.stringify(q)!=='["hole",6,9]')throw Error(JSON.stringify(q));
const indices=process.argv.slice(2).map(Number);
for(const i of indices){
 if(!Number.isInteger(i)||i<0||i>=24)throw Error('move index must be 0..23');
 const p=parent.slice();p[9]=i;
 const a=e.run(p,true);
 fs.writeFileSync(path.join(__dirname,`kid${String(i).padStart(2,'0')}.json`),JSON.stringify(a));
 console.log(i,e.decode(i),JSON.stringify(a.stats),a.opens.length);
}
