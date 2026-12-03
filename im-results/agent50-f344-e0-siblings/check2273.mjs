import assert from 'node:assert/strict';
const table='1RB0RC0LA---1LD1RD1LE1RA0RD0LF1RC0LF'.match(/.../g);
function run(q,l,r,n) {
  l=[...l].map(Number); r=[...r].map(Number);
  for(let i=0;i<n;i++) {
    const a=table[2*q+(l[0]||0)];
    assert.notEqual(a,'---','undefined transition');
    const w=Number(a[0]);
    if(a[1]==='R') { l=[r[0]||0,w,...l.slice(1)]; r=r.slice(1); }
    else { l=l.slice(1); r=[w,...r]; }
    q=a.charCodeAt(2)-65;
  }
  return [q,l.join(''),r.join('')];
}
const cfg=(s,z)=>[5,s.map(a=>'0'+'1'.repeat(a)).join(''),'0'+z];
let checks=0;
function ck(s,z,c,ss,zz) {
  assert.deepEqual(run(...cfg(s,z),c),cfg(ss,zz));
  checks++;
}
assert.deepEqual(run(0,'','',77),cfg([],'111101111'));
for(const a of [0,1,2,5]) for(const s of [[],[1],[2,1]]) for(const R of ['','0','1','110101']) {
  ck([a,...s],'10'+R,7,[a+1,...s],'1'+R);
  ck([a,...s],'11111110'+R,13,[2,2,a+1,...s],'1'+R);
  ck([a,...s],'1110'+R,11,[a+1,...s],'011'+R);
  ck([a,...s],'11111',16,[2,a+1,...s],'011');
  ck([a,...s],'111111111',17,[2,2,a+1,...s],'011');
  ck([a,...s],'0'+R,7+a,s,'0'.repeat(a)+'11'+R);
  ck([],'11110'+R,10,[2,1],'1'+R);
  ck([],'0'+R,7,[],'11'+R);
}
console.log('Exact blank entry and '+checks+' fixed macro instances passed.');
