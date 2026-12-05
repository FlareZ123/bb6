// Node 18+, no dependencies. Unknown-tail sentinel must never be scanned.
const assert=require('node:assert/strict');
const table='1RB1LA1RC0RF0RD1RE1LB1RC0LA---0RF0LE'.match(/.../g);
function step(z, pad=false) {
 let [q,l,r]=z; let a=l[0]??(pad?'0':'?');
 assert(a==='0'||a==='1','opaque tail read');
 let t=table[2*(q.charCodeAt(0)-65)+Number(a)];
 assert(t!=='---','hole read');
 if(t[1]==='L') return [t[2],l.slice(1),t[0]+r];
 let b=r[0]??(pad?'0':'?');
 // Move onto opaque sentinel is allowed; it may not be read by a later transition.
 return [t[2],b+t[0]+l.slice(1),r.slice(1)];
}
function run(z,n,pad=false){while(n--)z=step(z,pad);return z;}
function eq(a,b){assert.deepEqual(a,b)}
const kernels=[
 [['F','0X','01Y'],6,['C','011X','Y']],
 [['C','0X','10Y'],2,['C','010X','Y']],
 [['C','0X','00Y'],5,['A','11X','0Y']],
 [['A','1X','Y'],1,['A','X','1Y']],
 [['A','110X','Y'],6,['A','1X','00Y']],
 [['A','1110X','Y'],7,['A','1X','001Y']],
 [['A','10X','0Y'],3,['F','001X','Y']],
 [['F','0X','0Y'],1,['F','00X','Y']]
];
for(const [a,n,b] of kernels) eq(run(a,n),b);
function trim(z){return [z[0],z[1].replace(/0+$/,''),z[2].replace(/0+$/,'')]}
eq(trim(run(['A','',''],18,true)),['F','001','011']);
for(let k=0;k<200;k++) {
 const U='1011001X',V='01101Y';
 eq(run(['F','0'+'01'.repeat(k)+'00'+U,'01'+'10'.repeat(k)+'00'+V],22+16*k),
 ['F','0'+'00'.repeat(k)+'01'+U,'01'+'00'.repeat(k)+'10'+V]);
}
console.log('8 opaque-tail kernels, exact blank seed, 200 independent-tail return instances passed.');
