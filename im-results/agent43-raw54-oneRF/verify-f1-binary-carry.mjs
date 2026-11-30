// Exact arbitrary-tail finite-window checks for the Raw54 F1 binary carry proof.
// Run with: node verify-f1-binary-carry.mjs
function verify(){
const table="1RB0LD1RC1LA0RD0RE1LD0LE1RA1RF0RA---".match(/.../g);
const G=g=>"1"+g.map(x=>"0".repeat(x)+"1").join("");
const B=[[2,2,2],[3,1,2],[11],[2,4],[3,1,4],[8,1],[2,1,1],[2],[3,1,1],[9,2]];
const O=[[3,1,2],[11],[3,2,4],[3,1,4],[8,1],[3,2,1,1],[3,2],[3,1,1],[9,2],[3,2,2,2]];
const costs=[33,79,43,71,59,43,31,51,85,43],pads=[0,3,0,3,0,0,0,5,5,0];
const results=[];
function assert(b,m){if(!b)throw Error(m)}
function rule(name,L,R,k,l,r){
const tape=new Map([[0,0]]);[...L].forEach((c,i)=>tape.set(-i-1,+c));[...R].forEach((c,i)=>tape.set(i+1,+c));let h=0,q=0;
for(let t=0;t<k;t++){assert(tape.has(h),`${name}: read beyond supplied window at ${t}`);let x=table[q*2+tape.get(h)];assert(x!=="---",`${name}: F1 at ${t}`);tape.set(h,+x[0]);h+=x[1]==="R"?1:-1;q=x.charCodeAt(2)-65;}
assert(q===0&&tape.get(h)===0,`${name}: not A0`);
assert(h- l.length===-L.length&&h+r.length===R.length,`${name}: window mismatch`);
let outL="",outR="";for(let i=h-1;i>=-L.length;i--)outL+=tape.get(i);for(let i=h+1;i<=R.length;i++)outR+=tape.get(i);
assert(outL===l&&outR===r,`${name}: output ${outL}|${outR} expected ${l}|${r}`);
results.push({name,L,R,k,l,r});
}
rule("seed","0".repeat(15),"0".repeat(15),700,"1",G([3,3,3,6,2,2,2]));
rule("setup","10","1",5,"1","01");
rule("scan3","1","0"+G([3]),4,"10111","01");
rule("pop3","11110","1",22,"1",G([3]));
rule("turn6","1","0"+G([6]),21,"1111",G([2,1]));
rule("turn8","1","0"+G([8]),21,"1111",G([2,3]));
rule("turn21","10","0"+G([2,1])+"00",63,"1",G([8]));
rule("turn23","1","0"+G([2,3]),13,"10111111","01");
rule("pop6","11111110","1",37,"1",G([6]));
rule("carry0","10","0"+G([1])+"00",39,"1",G([5]));
for(let i=0;i<B.length;i++){let h=B[i].slice();h[0]-=2;rule(`base${i}`,"10","0"+G(h)+"0".repeat(pads[i]),costs[i],"1",G(O[i]));
let expected=(i===2||i===5||i===6||i===9)?[3,...B[(i+1)%B.length]]:B[(i+1)%B.length];assert(JSON.stringify(O[i])===JSON.stringify(expected),"base grammar mismatch");}
return results;
}
const rows=verify();
console.log(JSON.stringify(rows,null,2));
console.log(`${rows.length} exact window identities passed`);
