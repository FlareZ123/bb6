// Replay exact residuals and finite macro premises with arbitrary-tail sentinels.
const assert=require("assert");
const T="1RB0RC0LA---1LD1RA1LE0RF0RF0LE1LC1RF".match(/.../g);
function step(z,t=T){let [q,l,r]=z,a=t[2*q+(l[0]??0)];if(a==="---")return null;let n=a.charCodeAt(2)-65,w=+a[0];return a[1]==="R"?[n,[r[0]??0,w,...l.slice(1)],r.slice(1)]:[n,l.slice(1),[w,...r]]}
function run(z,n,t=T){for(let i=0;i<n;i++){z=step(z,t);assert(z)}return z}
const P=[0,0,1,1,0,0,0],Q=[0,0,1,1,0,1,1],L=[0,0,0],K=[0,1,0,0],R=[2,3,4];
assert.deepStrictEqual(run([0,[],[]],109),[4,L,[...P,1,1]]);
assert.deepStrictEqual(run([4,L,[...P,...R]],46),[4,[0,1,0],[...Q,...R]]);
assert.deepStrictEqual(run([4,[0,1,0],[...Q,...R]],23),[5,[1,1,1,1,1,1,...K],R]);
assert.deepStrictEqual(run([5,[1,1,...R],[1,...R]],1),[5,[1,1,1,...R],R]);
assert.deepStrictEqual(run([5,[1,1,...R],[0,0,...R]],6),[4,[1,1,...R],[1,1,...R]]);
assert.deepStrictEqual(run([5,[1,1,...R],[]],6),[4,[1,1,...R],[1,1]]);
assert.deepStrictEqual(run([4,[1,...R],R],1),[4,R,[0,...R]]);
assert.deepStrictEqual(run([4,K,[0,0,0,0,0,0,...R]],13),[4,L,[...P,...R]]);
const H="1RB0RC0LA---1LD0LE1LE1LA0RF1LD1RA1RF".match(/.../g);
let z=run([0,[],[]],21053,H);assert(z[0]===1&&z[1][0]===1);assert.strictEqual(step(z,H),null);
console.log("21053 primitive steps to B1; all symbolic sweep premises checked");
