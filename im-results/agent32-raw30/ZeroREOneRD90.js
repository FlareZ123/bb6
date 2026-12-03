// Literal local identities, with opaque markers for untouched suffixes.
const assert=require("node:assert/strict");
const T="1RB---1RC1LF0RD0RE1LB0LD1RD0RC0LC0LA".match(/.../g);
function run(q,l,r,n){for(let i=0;i<n;i++){const b=r[0]??"0";assert.match(b,/^[01]$/);const s=T[2*"ABCDEF".indexOf(q)+Number(b)];assert.notEqual(s,"---");const w=s[0];if(s[1]==="R"){l=w+l;r=r.slice(1)}else{r=(l[0]??"0")+w+r.slice(1);l=l.slice(1)}q=s[2]}return [q,l,r]}
function ck(q,l,r,n,Q,L,R){assert.deepEqual(run(q,l,r,n),[Q,L,R])}
ck("C","L","11T",2,"C","00L","T");
ck("C","L","00T",3,"C","1L","1T");
ck("C","L","",6,"B","01L","11");
for(const b of ["0","1"]){ck("B","01"+b+"L","1T",7,"B","L",b+"100T");ck("B",b+"L","0100T",11,"B","L",b+"1001T")}
ck("B","00L","1T",4,"B","L","011T");
ck("B","L","0T",1,"C","1L","T");
ck("C","L","1T",1,"E","0L","T");
ck("E","L","00T",2,"B","L","11T");
ck("B","1","11T",2,"A","","0011T");
ck("A","","0011T",2,"C","11","11T");
ck("A","","",17,"A","","0011001");
console.log("All local identities and blank entry checked.");
