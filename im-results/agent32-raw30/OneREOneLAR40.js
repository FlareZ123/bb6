// Exact finite certificate and arbitrary-tail macro regression for frozen 1LA row 40.
const assert=require('node:assert/strict');
const t='1RB0LD1RC0LD0RD1RE1LB1LF1LA---1RF0RA';
const d=[[0,1],[2,3],[4,1],[5,3],[6,1],[7,8],[9,8],[10,11],[12,11],[1,11],[13,11],[11,11],[14,3],[3,11],[15,1],[16,8],[8,11]];
const S=new Set([0,2,4,5,6,14,15]), M=new Set([2,4,14]);
function D(w,s=0){for(let i=w.length-1;i>=0;i--)s=d[s][Number(w[i])];return s}
assert.equal(D('0'),0);
for(let s=0;s<17;s++){
  for(const p of ['1','0011','00001'])assert(!S.has(D(p,s)));
  for(const [p,q] of [['01','0'],['0001',''],['00000',''],['0010','01']])if(S.has(D(p,s)))assert(S.has(D(q,s)));
  if(S.has(s)){assert(M.has(D('001',s)));assert(S.has(D('0101',s)))}
  if(M.has(s)){assert(S.has(s));assert(M.has(D('01',s)));assert(S.has(D('011',s)))}
  if(M.has(D('0',s)))assert(S.has(D('01',s)));
  assert(!M.has(D('1',s)));
}
assert(!M.has(0));
function run(q,l,r,n){let L=[...l],R=[...r];for(let i=0;i<n;i++){
 let x=L[0]??'0';const tr=t.slice(6*q+3*Number(x),6*q+3*Number(x)+3);assert.notEqual(tr,'---');
 let [b,dir,s]=tr;q=s.charCodeAt(0)-65;L.shift();if(dir==='R')L.unshift(R.shift()??'0',b);else R.unshift(b);
}return [q,L.join(''),R.join('')]}
function A(l,r){return [0,(r[0]??'0')+l,r.slice(1)]}
function canon(c){return [c[0],c[1].replace(/0+$/,''),c[2].replace(/0+$/,'')]}
function test(a,n,b){assert.deepEqual(canon(run(...a,n)),canon(b))}
function enc(ns){return ns.map(n=>'0'+'1'.repeat(n)).join('')}
test([0,'',''],10,A('01','101'));
const words=['','0','1','10','01','101','000','0011','1110100'];
for(const l of words)for(const r of words){
 test(A('0'+l,'01'+r),5,A('01'+l,'0'+r));
 test(A(l,'0001'+r),6,A('0111'+l,r));
 test(A(l,'00000'+r),10,A('01'+l,'101'+r));
 test(A('011'+l,'0010'+r),15,A('01'+l,'10101'+r));
 test(A('001'+l,'101'+r),8,A('0'+l,'10101'+r));
 test([3,'01'+l,r],2,[3,l,'01'+r]);
 test([3,'0111'+l,r],4,A('0'+l,'101'+r));
 test([3,'0110'+l,r],5,A('01'+l,'01'+r));
 test([3,'000','0'+r],8,A('01','01'+r));
 test(A('000','101'+r),9,A('01','0101'+r));
}
console.log('17-state universal finite checks, exact seed, and 810 macro regressions pass');
