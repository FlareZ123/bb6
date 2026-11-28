'use strict';
const fs=require('node:fs'),path=require('node:path'),{execFileSync}=require('node:child_process');
const {solve}=require('../agent5-weighted-tnf-queue/q0-open-automata.cjs');
const cases={
 8:{table:'1RB1LA1RC0RC0LA0LD1LE0RB---0LF1LC1RD',k:2,kind:'blk5',mirror:true,cap:1,depth:3,rows:2164,minRows:1838},
 9:{table:'1RB1LA1RC0RC0LA0RD0RB0LE0LD0LF---1LB',k:8,kind:'lag6',mirror:false,cap:2,depth:3,rows:75273,minRows:22614},
 54:{table:'1RB1LB1RC0RB0LA1LD---1LE0LF1RF1LC1RB',k:2,kind:'blk6',mirror:true,cap:1,depth:3,rows:4251,minRows:3449}
};
const id=Number(process.argv[2]),out=process.argv[3],e=cases[id];
if(!e||!out)throw Error('usage: node replay_packed_far.cjs parent-id output-dir');
const c=solve(e.table,e.k,e.kind,e.mirror,100000,e.cap,e.depth);
if(!c||c.rows.length!==e.rows)throw Error('frozen FAR witness mismatch');
fs.mkdirSync(out,{recursive:true});
const moduleName='Agent44Extra'+id+'Packed',raw=path.join(out,moduleName+'.raw.json'),min=path.join(out,moduleName+'.min.json');
fs.writeFileSync(raw,JSON.stringify(c));
execFileSync('python',[path.join(__dirname,'minimize_stack_certificate.py'),raw,min],{stdio:'inherit'});
const m=JSON.parse(fs.readFileSync(min,'utf8'));
if(m.table!==e.table||m.rows.length!==e.minRows)throw Error('quotient witness mismatch');
execFileSync('python',[path.join(__dirname,'emit_packed.py'),min,moduleName,out],{stdio:'inherit'});
