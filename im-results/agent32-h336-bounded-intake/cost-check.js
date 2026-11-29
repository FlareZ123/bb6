// Independent finite debugging check; not an all-parameter proof.
const rows="1RB---0RC0RD1LD1RB0LE0LC1RA0LF1LD1LE".match(/.{3}/g);
function section(a,b,c) {
  const t=new Set(); for(let i=0;i<b;i++) t.add(-2*i-2);
  for(let i=0;i<a;i++) t.add(-2*b-i-1);
  for(let i=0;i<c;i++) t.add(i);
  return {q:2,h:0,t};
}
function step(s) {
  const x=rows[2*s.q+Number(s.t.has(s.h))];
  if(x==="---") return false;
  if(x[0]==="1") s.t.add(s.h); else s.t.delete(s.h);
  s.h+=x[1]==="R"?1:-1; s.q=x.charCodeAt(2)-65; return true;
}
function same(s,t) {
  return s.q===t.q&&s.t.size===t.t.size&&[...t.t].every(x=>s.t.has(x+s.h-t.h));
}
let tests=0;
for(let a=0;a<12;a++) for(let b=1;b<=2;b++) for(let c=0;c<40;c++) {
  if(b===1&&c===0&&a!==0) continue;
  let k=Math.min(a,Math.floor(c/3)), B=b+2*k, A=a-k;
  let n=4*k*(b+k)+5*k, dst;
  if(c<3*a+3) {const r=c%3; n+=A*(4*B+1+4*r)+6*B+[6,14,24][r]; dst=section(4*k+2*b+2*r+1,1,a-k+1);}
  else if(c<3*a+5) n+=8*B+(c===3*a+3?27:33);
  else {n+=6*B+25;dst=section(4*a+2*b+4,2,c-3*a-5);}
  let s=section(a,b,c);
  for(let i=0;i<n;i++) if(!step(s)) throw Error("premature halt "+[a,b,c,i,n]);
  if(dst?!same(s,dst):step(s)) throw Error("bad final "+[a,b,c,n]);
  if(n>32*(a+2*b+c+1)**2) throw Error("bound");
  tests++;
}
let start={q:0,h:0,t:new Set()}; step(start);step(start);
if(!same(start,section(0,1,0))) throw Error("start");
console.log(tests+" exact macro checks passed");
