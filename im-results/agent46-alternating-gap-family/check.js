// Exact finite checks for the local identities; '?' tails are never read.
const assert=require("node:assert/strict");
const family=["1RA","0LC","0RB","1LA","0RE","1LC","0LE","1LB","0RA"];
function run(f,L,R,k,q="A",opaqueL=true,opaqueR=true) {
 const tm=("1RB0LC0RC0RB1LD0RE0LE0LF1LA0LB"+f+"---").match(/.../g);
 let p=0,m=new Map(); [...L].forEach((b,i)=>m.set(-1-i,b)); [...R].forEach((b,i)=>m.set(i,b));
 for(let i=0;i<k;i++){let b=m.get(p);if(b===undefined){assert(!(p<0?opaqueL:opaqueR),"read opaque tail");b="0";}
 const t=tm[2*(q.charCodeAt(0)-65)+Number(b)];if(t==="---")return {halt:i};m.set(p,t[0]);p+=t[1]==="R"?1:-1;q=t[2];}
 let lo=Math.min(-L.length,...m.keys()),hi=Math.max(R.length-1,...m.keys()),l="",r="";
 for(let i=p-1;i>=lo;i--)l+=m.get(i)||"0";for(let i=p;i<=hi;i++)r+=m.get(i)||"0";
 if(!opaqueR)r=r.replace(/0+$/,"");if(!opaqueL)l=l.replace(/0+$/,"");
 return {q,p,l,r};
}
for(const f of family){
 const checks=[
 ["","011010",6,{q:"A",p:4,l:"0001",r:"01"}],
 ["0001","1",4,{q:"A",p:-4,l:"",r:"11010"}],
 ["","010101",5,{q:"A",p:3,l:"001",r:"011"}],
 ["1","11",3,{q:"A",p:-1,l:"",r:"011"}],
 ["0000","11",4,{q:"A",p:-4,l:"",r:"010101"}],
 ["011","11",4,{halt:3}]
 ];
 for(const [l,r,k,w] of checks)assert.deepEqual(run(f,l,r,k),w);
 assert.deepEqual(run(f,"","01",6,"A",true,false),{q:"A",p:0,l:"",r:"1101"});
 assert.deepEqual(run(f,"","011",18,"A",true,false),{q:"A",p:4,l:"0011",r:"1101"});
 assert.deepEqual(run(f,"","0",32,"A",false,false),{q:"A",p:4,l:"0011001",r:"1101"});
}
assert.deepEqual(run("1RA","010","11",4),{q:"A",p:-2,l:"1",r:"0101"});
for(let n=1;n<80;n+=2){
 const r="11"+"01".repeat(n);
 assert.deepEqual(run("1RA","1",r,5*n+14,"A",true,false),{q:"A",p:-1,l:"",r:"11"+"01".repeat(n+2)});
 assert.deepEqual(run("1RA","0000",r,5*n+20,"A",true,false),{q:"A",p:-1,l:"001",r:"11"+"01".repeat(n+2)});
 assert.deepEqual(run("1RA","010",r,3*n+24,"A",true,false),{q:"A",p:2*n+3,l:"0011"+"0001".repeat((n-1)/2)+"0011",r:"1101"});
}
console.log("All local identities and 120 derived finite instances passed.");
