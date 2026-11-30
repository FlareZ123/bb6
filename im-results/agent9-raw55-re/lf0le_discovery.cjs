#!/usr/bin/env node
// Exact stack/translated-cycle partition and FAR/ngram candidate discovery.
// No new proof authority: final witnesses must be accepted by original-source Lean.
// The algorithm uses exact bit stacks (not hash-only equality).
function parse(s){return s.replaceAll("_","").match(/.../g).map(t=>t==="---"?-1:+t[0]*12+(t[1]==="R"?6:0)+t.charCodeAt(2)-65)}

function show(p){return p.map(m=>m<0?"---":`${m/12|0}${m%12>=6?"R":"L"}${String.fromCharCode(65+m%6)}`).join("")}

function classify(p,cap=1000,lookback=32){
 let L=0n,R=0n,q=0,h=0,ls=new Map(),rs=new Map(),tr=[];
 for(let t=0;t<=cap;t++){
   let a=Number(L&1n),s=2*q+a,m=p[s];if(m<0)return ["query",t,s];
   let kl=q+":"+L,kr=s+":"+R,pl=ls.get(kl)??-1,pr=rs.get(kr)??-1;
   for(let dir of [1,0]){
     let j=dir?pr:pl,ext=h,k=t-1;
     for(let tried=0;j>=0&&tried<lookback;tried++,j=dir?tr[j].pr:tr[j].pl){
       const old=tr[j],d=h-old.h;if(dir?d<0:d>0)continue;
       while(k>=j){ext=dir?Math.min(ext,tr[k].h):Math.max(ext,tr[k].h);k--}
       let width=dir?old.h-ext+1:ext-old.h,mask=(1n<<BigInt(width))-1n;
       if(dir?((old.L^L)&mask)===0n:((old.R^R)&mask)===0n)return ["cycle",j,t-j,dir,ext];
     }
   }
   tr.push({L,R,h,pl,pr});ls.set(kl,t);rs.set(kr,t);
   const w=BigInt(m/12|0);q=m%6;L=(L&~1n)|w;
   if(m%12>=6){L=(L<<1n)|(R&1n);R>>=1n;h++}else{R=(R<<1n)|(L&1n);L>>=1n;h--}
 }
 return ["open"];
}

function partition(parent,cap=1000,lookback=32){
 const p=parse(parent),stats={split:0,cycle:0,last:0,open:0,maxQuery:0,maxCycle:0,openMass:0,cycleMass:0,boundedMass:0},rows=[];
 function rec(){
   let c=classify(p,cap,lookback),holes=p.filter(x=>x<0).length;
   if(c[0]==="cycle"){stats.cycle++;stats.cycleMass+=25**holes;stats.maxCycle=Math.max(stats.maxCycle,c[1]+c[2]);return c}
   if(c[0]==="open"){stats.open++;stats.openMass+=25**holes;const t=show(p).match(/.{6}/g).join("_");rows.push(t);return ["open",t]}
   stats.maxQuery=Math.max(stats.maxQuery,c[1]);stats.boundedMass+=25**(holes-1);
   if(holes===1){stats.last++;stats.boundedMass+=24;return ["last",c[1],c[2]]}
   stats.split++;let s=c[2],children=[];
   for(let m=0;m<24;m++){p[s]=m;children.push(rec())}p[s]=-1;
   return ["split",c[1],s,children]
 }
 const tree=rec(),total=stats.openMass+stats.cycleMass+stats.boundedMass;
 if(total!==25**p.filter(x=>x<0).length)throw Error("mass mismatch");
 return {stats,rows,tree};
}

function checkFAR(p,code){
 const rev=+code[0],D=[...code.slice(1)].map(Number),n=D.length/2,N=6*n+1,H=N-1,small=N<=31;
 if(!Number.isInteger(n)||n<1||n>10||D[0]!==0||D.some(x=>x<0||x>=n))return false;
 let rules=[];
 if(small){
   const halt=1<<H,T=new Uint32Array(2*N);T[H]=T[N+H]=halt;
   for(let l=0;l<n;l++)for(let q=0;q<6;q++)for(let a=0;a<2;a++){
     let m=p[2*q+a],dst=a*N+6*l+q;
     if(m<0){T[dst]=halt;continue}
     let w=m/12|0,r=m%12>=6?1:0,nxt=m%6;
     if(r!==rev)T[dst]=1<<(6*D[2*l+w]+nxt);
     else for(let j=0;j<n;j++)for(let b=0;b<2;b++)if(D[2*j+b]===l)rules.push([dst,b*N+6*j+nxt,w*N]);
   }
   while(true){
     let z=halt;while(true){let old=z;for(let j=0;j<N;j++)if(T[j]&z)z|=1<<j;if(z&1)return false;if(old===z)break}
     let changed=false;
     for(let [dst,src,off] of rules){let v=T[dst],bits=T[src];while(bits){let j=31-Math.clz32(bits&-bits);v|=T[off+j];bits&=bits-1}if(v!==T[dst]){T[dst]=v;changed=true}}
     if(!changed)return true;
   }
 }
 const halt=1n<<BigInt(H),T=Array(2*N).fill(0n);T[H]=T[N+H]=halt;
 for(let l=0;l<n;l++)for(let q=0;q<6;q++)for(let a=0;a<2;a++){
   let m=p[2*q+a],dst=a*N+6*l+q;
   if(m<0){T[dst]=halt;continue}
   let w=m/12|0,r=m%12>=6?1:0,nxt=m%6;
   if(r!==rev)T[dst]=1n<<BigInt(6*D[2*l+w]+nxt);
   else for(let j=0;j<n;j++)for(let b=0;b<2;b++)if(D[2*j+b]===l)rules.push([dst,b*N+6*j+nxt,w*N]);
 }
 while(true){
   let z=halt;while(true){let old=z;for(let j=0;j<N;j++)if(T[j]&z)z|=1n<<BigInt(j);if(z&1n)return false;if(old===z)break}
   let changed=false;
   for(let [dst,src,off] of rules){let v=T[dst],bits=T[src];while(bits){let j=(bits&-bits).toString(2).length-1;v|=T[off+j];bits&=bits-1n}if(v!==T[dst]){T[dst]=v;changed=true}}
   if(!changed)return true;
 }
}

function checkNGram(p,k,cap=100000){
 const M=1<<k,mask=M-1,seen=new Set(),todo=[],edgeMasks=[new Uint8Array(M),new Uint8Array(M)],waiting=[Array(M),Array(M)];
 edgeMasks[0][0]=edgeMasks[1][0]=1;
 let fail=false,overflow=false;
 function add(q,a,l,r){let s=2*q+a,id=(s*M+l)*M+r;if(seen.has(id))return;seen.add(id);todo.push(id);if(p[s]<0)fail=true;if(todo.length>cap)overflow=true}
 function decode(id){let r=id&mask;id>>=k;let l=id&mask,s=id>>k;return [s,l,r]}
 function pop(id,e){const [s,l,r]=decode(id),m=p[s];if(m<0){fail=true;return}const q=m%6,w=m/12|0,dir=m%12>=6;if(dir)add(q,r&1,((l<<1)|w)&mask,(r>>1)|(e<<(k-1)));else add(q,l&1,(l>>1)|(e<<(k-1)),((r<<1)|w)&mask)}
 function edge(d,x,e){if(edgeMasks[d][x]&(1<<e))return;edgeMasks[d][x]|=1<<e;for(let id of waiting[d][x]??[])pop(id,e)}
 add(0,0,0,0);
 for(let i=0;i<todo.length&&!fail&&!overflow;i++){
   let id=todo[i],[s,l,r]=decode(id),m=p[s],w=m/12|0,dir=m%12>=6,push=dir?l:r,popx=dir?r:l;
   edge(dir?0:1,((push<<1)|w)&mask,push>>(k-1));
   let d=dir?1:0;(waiting[d][popx]??=[]).push(id);
   for(let e=0;e<2;e++)if(edgeMasks[d][popx]&(1<<e))pop(id,e);
 }
 return fail||overflow?null:todo.length;
}

function search(parent,seeds,maxk=9,cap=1000,lookback=32){
 let {stats,rows,tree}=partition(parent,cap,lookback),far={},ngrams={},missing=[],used=new Set();
 let sorted=[...new Set(seeds)].filter(c=>/^[01][0-9]+$/.test(c)&&c.length%2===1&&c.length<=21).sort((a,b)=>a.length-b.length||a.localeCompare(b));
 for(let i=0;i<rows.length;i++){
   let p=parse(rows[i]),code=sorted.find(c=>checkFAR(p,c));
   if(code){far[i]=code;used.add(code);continue}
   let hit=false;for(let k=1;k<=maxk;k++){let n=checkNGram(p,k);if(n!==null){ngrams[i]=[rows[i].replaceAll("_",""),k,n];hit=true;break}}
   if(!hit)missing.push([i,rows[i].replaceAll("_","")]);
 }
 return {stats,rows,tree,far,ngrams,missing,seeds:[...used].sort(),seedCount:sorted.length};
}
if(typeof module!=="undefined")module.exports={parse,show,classify,partition,checkFAR,checkNGram,search};
if(typeof require!=="undefined" && require.main===module){
 const fs=require("fs"),crypto=require("crypto"),path=require("path");
 const root=__dirname,other=path.resolve(root,"../agent25-raw55");
 let seeds=fs.readFileSync(path.join(root,"far_seeds.txt"),"utf8").trim().split(/\s+/);
 for(let p of [path.join(root,"lf_more_subparents.json"),path.join(root,"zero_rc_subparents.json"),path.join(root,"la1_subparents.json"),path.join(root,"siblings.json"),path.join(other,"olf_subparents.json")]){
  for(let v of Object.values(JSON.parse(fs.readFileSync(p,"utf8"))))seeds.push(...(v.seeds||[]));
 }
 const parent=process.argv[2]||"1RB---_1RC---_0RD---_1LD0RE_---1LF_0LE---";
 const result=search(parent,seeds,Number(process.argv[3]||9));
 const hash=s=>crypto.createHash("sha256").update(s).digest("hex");
 const {rows,tree,...data}=result;
 data.openSha=hash(rows.join("\n")+"\n");data.treeSha=hash(JSON.stringify(tree)+"\n");data.parent=parent;
 console.log(JSON.stringify(data,null,2));
}
