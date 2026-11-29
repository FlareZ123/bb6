// Untrusted witness generation. Every emitted edge is checked in Lean.
import {writeFileSync,mkdirSync} from "node:fs";
function min(a,b){return a<b?a:b}

function mod4(a){return (a%4n+4n)%4n}

function step(a,b){
 if(b===a+3n)return null;
 if(b>a+3n)return [2n*a+6n,b-a-3n,"D"];
 if(b===1n)return mod4(a)===2n?[6n,a+7n,"A"]:[22n,a-2n,"B"];
 if(b===3n)return mod4(a)===2n?[6n,a+13n,"C"]:[a+8n,2n,"E"];
 if(b%2n===1n){
  if(b===a+1n)return [6n,a+b+2n,"F"];
  return mod4(a-b+5n)===2n?[a-b+11n,2n*b-4n,"U"]:[a-b+19n,2n*b-8n,"V"];
 }
 return mod4(a-b)===2n?[6n,a+b+7n,"W"]:[22n,a+b-2n,"X"];
}

function sweep(a,b){
 let w="";
 while(true){
  const r=step(a,b);if(!r)return [a,b,w,true];
  a=r[0];b=r[1];w+=r[2];
  if(a===6n||a===22n)return [a,b,w,false];
  if(w.length>1000000)throw Error("sweep cap");
 }
}

function affineLimit(a,b,w,da,db){
 let cap=10n**50n;
 function le(x,dx,y,dy){
  if(x>y)throw Error("bad affine guard");
  if(dx>dy)cap=min(cap,(y-x)/(dx-dy));
 }
 for(const l of w){
  switch(l){
   case "D":le(a+4n,da,b,db);[a,b,da,db]=[2n*a+6n,b-a-3n,2n*da,db-da];break;
   case "A":case "B":le(6n,0n,a,da);le(b,db,1n,0n);le(1n,0n,b,db);[a,b,da,db]=l==="A"?[6n,a+7n,0n,da]:[22n,a-2n,0n,da];break;
   case "C":case "E":le(6n,0n,a,da);le(b,db,3n,0n);le(3n,0n,b,db);[a,b,da,db]=l==="C"?[6n,a+13n,0n,da]:[a+8n,2n,da,0n];break;
   case "F":le(5n,0n,b,db);le(b,db,a+1n,da);le(a+1n,da,b,db);[a,b,da,db]=[6n,a+b+2n,0n,da+db];break;
   case "U":case "V":le(5n,0n,b,db);le(b+1n,db,a,da);[a,b,da,db]=l==="U"?[a-b+11n,2n*b-4n,da-db,2n*db]:[a-b+19n,2n*b-8n,da-db,2n*db];break;
   case "W":case "X":le(b,db,a+2n,da);[a,b,da,db]=l==="W"?[6n,a+b+7n,0n,da+db]:[22n,a+b-2n,0n,da+db];break;
   default:throw Error("unknown letter");
  }
 }
 return [cap+1n,a,b,da,db];
}

function generate(start,end,maxBlocks=1000000){
 let [a,b]=start;let blocks=[],macro=0n;
 const rank=end[0]+end[1];
 while(a!==end[0]||b!==end[1]){
  if(blocks.length>=maxBlocks)throw Error("block cap");
  const [a1,b1,w,h]=sweep(a,b);
  if(h||(a1===end[0]&&b1===end[1])){
   blocks.push([w,1n,0n]);macro+=BigInt(w.length);a=a1;b=b1;
   if(a!==end[0]||b!==end[1])throw Error("unexpected halt");
   break;
  }
  let [aa,bb,ww]=[a1,b1,w];
  let best=[1n,aa,bb,ww,0n];
  for(let j=0;j<12;j++){
   const d=bb-b;
   if(aa===a&&d>0n&&d%4n===0n){
    let [k,ca,cb,cda,cdb]=affineLimit(a,b,ww,0n,d);
    if(ca!==aa||cb!==bb||cda!==0n||cdb!==d)k=1n;
    k=min(k,(rank-a-b)/d);
    if(k>1n&&k*d>best[2]-b)best=[k,aa,b+k*d,ww,d];
    if(k>=100n)break;
   }
   const r=sweep(aa,bb);
   [aa,bb]=r;ww+=r[2];
   if(r[3]||aa+bb>rank)break;
  }
  const [k,c,e,word,d]=best;
  if(c+e>rank)throw Error("overshoot");
  blocks.push([word,k,d]);macro+=k*BigInt(word.length);a=c;b=e;
 }
 return {start,end,blocks,macro};
}

function state(s){return `(${s[0]}, ${s[1]})`}

function rle(w){
 const a=[];
 for(let i=0;i<w.length;){let j=i+1;while(j<w.length&&w[j]===w[i])j++;a.push(`(.${w[i]},${j-i})`);i=j}
 return "["+a.join(",")+"]";
}

function balanced(nodes){
 while(nodes.length>1){const next=[];for(let i=0;i<nodes.length;i+=2)next.push(i+1<nodes.length?`(rch_trans ${nodes[i]} ${nodes[i+1]})`:nodes[i]);nodes=next}
 return nodes[0];
}

function emit(x,prefix,batch=20,part=200,checker="H272FlatRLE"){
 let [a,b]=x.start,names=[],files={};const blocks=x.blocks;
 for(let u=0;u<blocks.length;u+=part){
  const name=prefix+Math.floor(u/part);names.push(name);
  const out=["import "+checker,`namespace ${name}`,"open "+checker+" H272Affine","set_option maxHeartbeats 0","set_option maxRecDepth 100000"];
  const q0=[a,b],nodes=[];
  for(let i=u;i<Math.min(u+part,blocks.length);i+=batch){
   const q=[a,b];out.push(`def blocks${i} : List Block := [`);
   const group=blocks.slice(i,Math.min(i+batch,u+part));
   for(let j=0;j<group.length;j++){
    const [w,k,d]=group[j];
    out.push(`  ⟨${k},${d/4n},${rle(w)}⟩`+(j+1<group.length?",":"]"));
    if(k>1n){if(d%4n!==0n)throw Error("bad stride");b+=k*d}
    else for(const l of w){const z=step(a,b);if(!z||z[2]!==l)throw Error("bad word");[a,b]=z}
   }
   nodes.push(`proof${i}`);
   out.push(`theorem proof${i} : Rch ${state(q)} ${state([a,b])} :=\n  check_sound (bs := blocks${i}) (by decide +kernel)`);
  }
  out.push(`theorem checkedPath : Rch ${state(q0)} ${state([a,b])} :=\n  ${balanced(nodes)}`);
  out.push(`#print axioms checkedPath\nend ${name}`);
  files[name+".lean"]=out.join("\n")+"\n";
 }
 if(a!==x.end[0]||b!==x.end[1])throw Error("bad endpoint");
 const out=names.map(n=>`import ${n}`).concat([`namespace ${prefix}`,"open H272Affine",`theorem checkedPath : Rch ${state(x.start)} ${state(x.end)} :=\n  ${balanced(names.map(n=>n+".checkedPath"))}`,`#print axioms checkedPath\nend ${prefix}`]);
 files[prefix+".lean"]=out.join("\n")+"\n";return files;
}

const [a,b,c,d,prefix="H272FinalStretch",outdir=".",batch="20",part="200",checker="H272FlatRLE"]=process.argv.slice(2);
const A=1083197534374707740536733690n;
const x=generate(a!==undefined?[BigInt(a),BigInt(b)]:[22n,2166395068749415480946728222n],a!==undefined?[BigInt(c),BigInt(d)]:[A,A+3n]);
mkdirSync(outdir,{recursive:true});
for(const [name,content] of Object.entries(emit(x,prefix,Number(batch),Number(part),checker)))writeFileSync(outdir+"/"+name,content);
console.log({blocks:x.blocks.length,macro:x.macro.toString()});
