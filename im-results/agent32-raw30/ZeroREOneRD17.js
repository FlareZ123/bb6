// Exact ordinary-zipper kernels for the parity/gap invariant.
const assert=require('node:assert/strict');
const table='1RB0LF1RC1LA0RD0RE1LB0RF1RD---1LD0LA'.match(/.../g);
function run(L,R,n,leftBlank=false,rightBlank=false){
 const t=new Map([...L].map((x,i)=>[-i-1,+x]));
 [...R].forEach((x,i)=>t.set(i,+x));
 let h=0,s=0,lo=-L.length,hi=R.length-1;
 for(let i=0;i<n;i++){
   let x=t.get(h);
   if(x===undefined){assert((h< -L.length&&leftBlank)||(h>=R.length&&rightBlank),'opaque tail read');x=0}
   const e=table[2*s+x];assert.notEqual(e,'---','hole');
   t.set(h,+e[0]);lo=Math.min(lo,h);hi=Math.max(hi,h);
   h+=e[1]==='R'?1:-1;s=e.charCodeAt(2)-65;
 }
 let l='',r='';
 for(let k=h-1;k>=lo;k--)l+=t.get(k)??'?';
 for(let k=h;k<=hi;k++)r+=t.get(k)??((leftBlank&&k< -L.length)?0:'?');
 if(leftBlank)l=l.replace(/0+$/,'');if(rightBlank)r=r.replace(/0+$/,'');
 // At the left boundary the scanned implicit blank is included in R.

 return ['ABCDEF'[s],l,r];
}
const rows=[
 ['','011',2,false,false,'','111'],
 ['','00011',5,false,false,'011','00'],
 ['','0000011',9,false,false,'10111','00'],
 ['','000000',9,false,false,'111','011'],
 ['11','1',2,false,false,'','00'],
 ['10','1',2,false,false,'','00'],
 ['1','1',2,true,false,'','000'],
 ['01','1',4,false,false,'','000'],
 ['','',9,true,true,'111','011']
];
// The 11/10 rows have the same generic two-step tail motion but the
// output includes the second known left symbol as the new scanned square.
rows[4][6]='100';rows[5][6]='000';
for(const [L,R,n,lb,rb,l,r] of rows)
 assert.deepEqual(run(L,R,n,lb,rb),['A',l,r],JSON.stringify([L,R,n]));
console.log('All '+rows.length+' exact row-17 kernels checked.');
