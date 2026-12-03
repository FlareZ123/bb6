// Exact finite kernels for the row-45 all-time argument.
// Run: node im-results/agent32-raw30/ZeroREOneRD45.js
// Unspecified tails are opaque: the simulator refuses to read them.
const assert = require('node:assert/strict');
const table = '1RB---1RC0LD0RD0RE1LB1LF1RD1RA1RC0LB'.match(/.../g);
const P = n => '10' + '1'.repeat(n);
function run(q,L,R,n,leftBlank=false,rightBlank=false) {
  const tape = new Map([...L].map((x,i)=>[-i-1,+x]));
  [...R].forEach((x,i)=>tape.set(i,+x));
  let h=0, s='ABCDEF'.indexOf(q), lo=-L.length, hi=R.length-1;
  for(let i=0;i<n;i++) {
    let b=tape.get(h);
    if(b===undefined) {
      assert((h < -L.length && leftBlank) || (h >= R.length && rightBlank),
             'opaque tail read at step '+i);
      b=0;
    }
    const x=table[2*s+b];
    assert.notEqual(x,'---','hole at step '+i);
    tape.set(h,+x[0]); lo=Math.min(lo,h); hi=Math.max(hi,h);
    h+=x[1]==='R'?1:-1; s=x.charCodeAt(2)-65;
  }
  let l='',r='';
  for(let k=h-1;k>=lo;k--) l+=tape.get(k)??'?';
  for(let k=h;k<=hi;k++) r+=tape.get(k)??'?';
  if(leftBlank) l=l.replace(/0+$/,'');
  if(rightBlank) r=r.replace(/0+$/,'');
  return ['ABCDEF'[s],l,r];
}
const rows = [
  ['A',P(1),'001001',32,false,false,'A',P(7),''],
  ['A','','00101011',20,false,false,'A',P(6),''],
  ['A','','0010',4,false,false,'D',P(2),''],
  ['A','','010',2,false,false,'D','','100'],
  ['D','10','10',8,false,false,'D','1011',''],
  ['D','10','11',8,false,false,'A','1011',''],
  ['D',P(2),'0',4,false,false,'D','','10101'],
  ['F',P(2),'11',4,false,false,'D','','101001'],
  ['D','111','1',3,false,false,'D','','1001'],
  ['D','1','1',1,false,false,'F','','11'],
  ['D','11','1',2,false,false,'B','','101'],
  ['B','','101',29,true,false,'A',P(5),''],
  ['D','','1001',28,true,false,'A',P(5),''],
  ['A','','',12,false,true,'F','','110101'],
  ['A','','',74,true,true,'A',P(5),'0101'],
];
for(const [q,L,R,n,lb,rb,...expected] of rows)
  assert.deepEqual(run(q,L,R,n,lb,rb),expected,JSON.stringify([q,L,R,n]));
console.log('All '+rows.length+' literal kernels checked without opaque-tail reads.');
