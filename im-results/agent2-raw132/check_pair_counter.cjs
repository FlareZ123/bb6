// Node.js, no dependencies. Paper proof in PairCounter.md is unbounded.
const assert=require("node:assert/strict");
const tabs=["1RB1LC1RC1RA0RD0LF0RE0LE1LC---0RB1LF","1RB1LC1RC1RA0RD0LF0RE1LE1LC---0RB1LF"];
const enc={a:"00",b:"01",c:"10",d:"11"};
const bits=w=>[...w].map(x=>enc[x]).join("");
const good=w=>[...w].every((x,i)=>!"ac".includes(x)||/^a*$/.test(w.slice(i+1))||"cd".includes(w[i+1]));
function rewrite(w,v){
  w=w.replace(/a+$/,"");
  const k=w.match(/^b*/)[0].length,s=w.slice(k),p="d".repeat(k);
  if(!s)return [p+(v?"cdc":"cc"),4*k+16];
  if("cd".includes(s[0]))return k?[p.slice(1)+"c"+s,4*k+4]:[(s[0]==="c"?"a":"b")+s.slice(1),8];
  assert(s[0]==="a"&&"cd".includes(s[1]));
  return [p+"d"+(s[1]==="c"?"a":"b")+s.slice(2),4*k+8];
}
function sim(t,w,n,blank=false,sentinel=false){
  const tr=t.match(/.../g),tape=new Map();let q=0,h=0;
  if(!blank)tape.set(-1,"1");
  for(let i=0;i<w.length;i++)tape.set(i,w[i]);
  if(sentinel)tape.set(w.length,"x");
  for(let i=0;i<n;i++){
    const b=tape.get(h)||"0";assert.notEqual(b,"x","read opaque tail");
    const a=tr[2*q+Number(b)];assert.notEqual(a,"---","read hole");
    tape.set(h,a[0]);h+=a[1]==="R"?1:-1;q=a.charCodeAt(2)-65;
  }
  return {q,h,tape};
}
function right(t,h,len){return Array.from({length:len},(_,i)=>t.get(h+i)||"0").join("")}
let count=0,grammar=0;
for(let v=0;v<2;v++){
  const t=tabs[v],entry=sim(t,"",15,true);
  assert.equal(entry.q,0);assert.equal(entry.h,1);
  assert.equal(entry.tape.get(0),"1");assert.equal(right(entry.tape,1,6),v?"011100":"010000");
  for(let k=0;k<=32;k++){
    const p="b".repeat(k),d="d".repeat(k);
    for(const x of ["c","d","ac","ad"]){
      const inw=p+x, [out,cost]=rewrite(inw,v),res=sim(t,bits(inw),cost,false,true);
      assert.equal(res.q,0);assert.equal(res.h,0);assert.equal(res.tape.get(-1),"1");
      assert.equal(res.tape.get(bits(inw).length),"x");
      assert.equal(right(res.tape,0,bits(inw).length),bits(out).padEnd(bits(inw).length,"0"));
      count++;
    }
    const [out,cost]=rewrite(p,v),res=sim(t,bits(p),cost);
    assert.equal(res.q,0);assert.equal(res.h,0);assert.equal(res.tape.get(-1),"1");
    assert.equal(right(res.tape,0,bits(out).length+6),bits(out)+"000000");
    count++;
  }
  function visit(w,k){if(good(w)){const [z]=rewrite(w,v);assert(good(z),w+" -> "+z);grammar++}if(k)for(const x of "abcd")visit(w+x,k-1)}
  visit("",8);
}
console.log({literal_macro_checks:count,small_good_word_checks:grammar});
