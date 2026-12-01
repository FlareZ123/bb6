// Exact physical-tape reduction of Raw55 LF1LB leaf 156.
// Each cap protects both uninspected tails; finite sample of parametric caps
// is diagnostic. The general derivation is in Raw55LF1LB156Macro.md.
const assert=require("node:assert/strict");
const table="1RB0RF_1RC0LB_0RD1RA_1LD0RE_---1LF_1LB1RA";
const tm=table.replaceAll("_","").match(/.../g);
function cap(q,L,R,n,side,outQ,outL,outR){
  const t=new Map();
  for(let i=0;i<L.length;i++)t.set(-i-1,+L[i]);
  for(let i=0;i<R.length;i++)t.set(i,+R[i]);
  let h=0;
  for(let i=0;i<n;i++){
    assert(t.has(h),"read protected tail");
    const z=tm[(q.charCodeAt(0)-65)*2+t.get(h)];
    assert.notEqual(z,"---");
    t.set(h,+z[0]);h+=z[1]==="R"?1:-1;q=z[2];
  }
  let l="",r="";
  const edge=h+(side==="B"?1:0);
  for(let i=edge-1;t.has(i);i--)l+=t.get(i);
  for(let i=edge;t.has(i);i++)r+=t.get(i);
  assert.deepEqual([q,l,r],[outQ,outL,outR]);
}
function check(){
  cap("A","","11",2,"A","A","10","");
  cap("A","","10",4,"A","A","11","");
  cap("A","","001",3,"A","A","111","");
  cap("A","","00011",8,"A","A","1111","1");
  cap("A","","0000",8,"B","B","1","111");
  cap("B","","0111",4,"A","A","1011","");
  cap("B","0","1111",10,"A","A","10111","");
  for(let k=0;k<256;k++){
    cap("A","1".repeat(k)+"0","01",k+10,"B","B","","111"+"0".repeat(k));
    if(k>=2)cap("B","1".repeat(k-1)+"0","1111",k+7,"B","B","","111"+"0".repeat(k-2)+"111");
  }
  console.log("protected-tail caps passed");
}
function run(n){
  let L=[],R=[],s=0,steps=0,maxL=0,maxG=0,maxM=0,roots=0;
  const inc=k=>{if(L.length)L[L.length-1]+=k;else L.push(k);maxL=Math.max(maxL,L.at(-1));};
  const add=(g,m)=>{R.push([g,m]);maxG=Math.max(maxG,g);maxM=Math.max(maxM,m)};
  const gap=k=>{if(R.length){let [g,m]=R.pop();add(g+k,m)}};
  for(let i=0;i<n;i++){
    if(s===0){
      let [g,m]=R.at(-1)||[Infinity,0];
      if(g===0){R.pop();if(m>=2){if(m>2)add(0,m-2);L.push(1);steps+=2}else{gap(-1);inc(2);steps+=4}}
      else if(g===1){R.pop();let k=L.pop()||0;if(m>1)add(k,m-1);else gap(k);s=1;steps+=k+10}
      else if(g===2||g===3){if(g===3&&m===1)return {haltQuery:steps+4,i};R.pop();if(m>1)add(0,m-1);inc(g+1);steps+=g===2?3:8}
      else {if(R.length){R.pop();add(g-4,m)}inc(1);s=1;steps+=8}
    }else{
      if(!L.length){L.push(2,1);s=0;roots++;steps+=4}
      else {let r=L.pop();if(r===1){inc(3);L.push(1);s=0;steps+=10}
        else {if(R.length&&R.at(-1)[0]===0){let [,m]=R.pop();add(r-2,m+3)}else add(r-2,3);steps+=r+7}}
    }
  }
  return {macros:n,steps,maxL,maxG,maxM,roots,L:L.length,R:R.length,phase:s};
}
if(require.main===module){check();console.log(run(+(process.argv[2]||10000000)))}
module.exports={table,check,run};
