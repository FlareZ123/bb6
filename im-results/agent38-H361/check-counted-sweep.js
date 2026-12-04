// H361 canonical partial machine; H009 and H241 use the conjugacies in README.
const assert = require("node:assert/strict");
const T = ["1RB","0LE","1LC","0RA","1LD","0RC","1LE","1LF","1LA","0LC","0LA","---"];
const W = a => a.map(n => "1"+"01".repeat(n)).join("");
const P = a => "01".repeat(a-3)+"001100101";
const Q = a => "01".repeat(a-2)+"00110";
function step([q,a,l,r]) {
  const i=T[2*q+Number(a)];
  assert(i && i!=="---","undefined or halt");
  const [b,d,s]=i, p=s.charCodeAt(0)-65;
  return d==="R" ? [p,r[0]||"0",b+l,r.slice(1)] :
                   [p,l[0]||"0",l.slice(1),b+r];
}
function run(c,n) { for(let i=0;i<n;i++) c=step(c); return c; }
function clean([q,a,l,r]) { return [q,a,l.replace(/0+$/,""),r.replace(/0+$/,"")]; }
function expect(c,n,d) { assert.deepEqual(run(c,n),d); }
// x is an opaque frame marker. step cannot read it (no transition exists).
// It may be the scanned symbol only at the final configuration.
expect([1,"0","1010101x",""],16,[4,"x","","001100101"]);
expect([4,"1","0101x","y"],5,[4,"x","","00110y"]);
expect([4,"0","1x","y"],2,[4,"x","","01y"]);
expect([4,"1","01x","y"],3,[5,"x","","110y"]);
expect([4,"1","x","y"],1,[2,"x","","0y"]);
expect([4,"0","","0x"],3,[0,"0","01","x"]);
expect([0,"0","y","1x"],2,[0,"x","01y",""]);
expect([0,"0","y","0110x"],6,[2,"0","0000y","x"]);
expect([2,"0","000001y","0x"],15,[0,"0","0101011y","x"]);
expect([5,"0","","1100x"],22,[0,"0","010101","x"]);
function recurrence(v) {
  const [a,...b]=v;
  assert(a>=3 && b.slice(0,-1).every(n=>n>=2));
  if(!b.length) return [[5,a-3],33+4*a];
  const z=b.pop(), s=b.reduce((t,n)=>t+18+4*n,0);
  if(z>=2) return [[5,a-1,...b,z-2],33+4*a+s+18+4*z];
  if(z===1) return [[5,a-1,...b],55+4*a+s];
  throw Error("terminal-zero branch unresolved");
}
let checked=0;
function rec(v,depth) {
  const last=v.at(-1);
  if(v.length===1 || last>=1) {
    const [w,t]=recurrence(v);
    assert.deepEqual(clean(run([1,"0",W(v),""],t)),[1,"0",W(w),""]);
    checked++;
  }
  if(depth===0)return;
  if(v.length>1&&last<2)return;
  for(let n=1;n<=9;n++)rec([...v,n],depth-1);
}
for(let a=3;a<=11;a++)rec([a],3);
console.log("checked finite local frames and",checked,"word instances");
// Canonical starting states A, B and D, with reflection/state rename for latter two.
const seeds=[[0,23,2,"00010101",""],[1,36,2,"0001010101",""],[3,25,2,"1","00101"]];
for(const [q,n,p,l,r] of seeds) assert.deepEqual(clean(run([q,"0","",""],n)),[p,"0",l,r]);
console.log("three exact blank-origin seeds checked");
