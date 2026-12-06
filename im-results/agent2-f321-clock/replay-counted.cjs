// Run: node replay-counted.cjs <pinned F321 Lean source>
// Only counts actual symbolic certificate transitions. Unsupported syntax fails closed.
function counted(source) {
 const assert=(p,...v)=>{if(!p)throw Error(JSON.stringify(v))}, eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const N=7, C=k=>[k,...Array(N-1).fill(0)], V=i=>C(0).map((x,j)=>+(j===i+1)), add=(a,b)=>a.map((x,i)=>x+b[i]), mul=(a,k)=>a.map(x=>x*k);
 const lin=([c,cs])=>[c,...Array.from({length:N-1},(_,i)=>cs[i]||0)];
 const subst=(v,s)=>v.slice(1).reduce((a,k,i)=>add(a,mul(s[i]||V(i),k)),C(v[0]));
 const seg=(b,e)=>[b,e], one=b=>seg(b,C(1)), singles=b=>b.map(x=>one([x]));
 const table="1RB---1RC1LE0RD0RF0RE0LA1LF0LB1LA1LD".match(/.../g);
 function parse(s) {
  const tokens=s.match(/⟨|⟩|\[|\]|,|\d+|true|false/g), i={n:0};
  function item(){let t=tokens[i.n++]; if(t==="⟨"||t==="["){let a=[],end=t==="⟨"?"⟩":"]";if(tokens[i.n]===end){i.n++;return a}while(true){a.push(item());let u=tokens[i.n++];if(u===end)return a;assert(u===",",u)}}if(t==="true"||t==="false")return t==="true";assert(/^\d+$/.test(t),t);return +t}
  const out=item();assert(i.n===tokens.length,tokens.slice(i.n));return out;
 }
 function obj(s,start){let i=s.indexOf("⟨",start), depth=0,j=i;for(;j<s.length;j++){if(s[j]==="⟨")depth++;if(s[j]==="⟩"&&--depth===0)return s.slice(i,j+1)}throw Error("object");}
 function bracket(s,start){let i=s.indexOf("[",start),depth=0,j=i;for(;j<s.length;j++){if(s[j]==="[")depth++;if(s[j]==="]"&&--depth===0)return s.slice(i,j+1)}throw Error("bracket");}
 const cfg=([q,dr,L,R])=>[q,dr,L.map(([b,e])=>seg(b,lin(e))),R.map(([b,e])=>seg(b,lin(e)))];
 const hubs=Array.from({length:4},(_,i)=>cfg(parse(obj(source,source.indexOf(`private def hub_${i+1} : Cert.SC :=`)))));
 const subcfg=([q,dr,L,R],s)=>[q,dr,...[L,R].map(A=>A.map(([b,e])=>seg(b,subst(e,s))))];
 const splitInstructions=s=>{let a=[],start=1,depth=0;for(let i=1;i<s.length-1;i++){let c=s[i];if("[(⟨".includes(c))depth++;if("])⟩".includes(c))depth--;if(c===","&&depth===0){a.push(s.slice(start,i).trim());start=i+1}}a.push(s.slice(start,-1).trim());return a};
 const getPf=name=>splitInstructions(bracket(source,source.indexOf(`private def ${name} : List Cert.Ins :=`)));
 const isC=(e,n)=>eq(e,C(n));
 function rw(A,p,cmd){const B=A.slice(p),[s,t]=B,match=cmd.match(/^\.([A-Za-z]+)(?:\s+(\d+))?/);assert(match,cmd);let op=match[1],k=+match[2],r;
  switch(op){
  case "splitF":case "splitB":assert(s&&s[1][0]>0,cmd,s);let rest=seg(s[0],add(s[1],C(-1)));r=[one(s[0]),rest];if(op==="splitB")r.reverse();r.push(...B.slice(1));break;
  case "merge":assert(s&&t&&eq(s[0],t[0]),cmd,s,t);r=[seg(s[0],add(s[1],t[1])),...B.slice(2)];break;
  case "unpack":assert(s&&isC(s[1],1),cmd,s);r=[...singles(s[0]),...B.slice(1)];break;
  case "pack":assert(B.length>=k&&B.slice(0,k).every(([b,e])=>b.length===1&&isC(e,1)),cmd,B.slice(0,k));r=[one(B.slice(0,k).map(s=>s[0][0])),...B.slice(k)];break;
  case "zdrop":assert(s&&isC(s[1],0),cmd,s);r=B.slice(1);break;
  case "group":assert(s&&s[1].every(x=>x%k===0),cmd,s);r=[seg(Array(k).fill(s[0]).flat(),s[1].map(x=>x/k)),...B.slice(1)];break;
  case "rot":assert(s&&t&&eq(s[0].slice(0,k),t[0])&&isC(t[1],1),cmd,s,t);r=[t,seg([...s[0].slice(k),...s[0].slice(0,k)],s[1]),...B.slice(2)];break;
  case "rotB":assert(s&&t&&isC(s[1],1)&&s[0].length===k&&eq(t[0].slice(-k),s[0]),cmd,s,t);r=[seg([...s[0],...t[0].slice(0,-k)],t[1]),s,...B.slice(2)];break;
  case "zins":r=[seg(parse(bracket(cmd,0)),C(0)),...B];break;
  default:throw Error(cmd);
  }return [...A.slice(0,p),...r];
 }
 function step(c,dflt){let [q,dr,L,R]=c;let A=dr?R:L;let x;if(!A.length){assert(dflt,"blank tail");x=0}else{assert(A[0][0].length===1&&isC(A[0][1],1),"step head",c);x=A[0][0][0];A=A.slice(1)}if(dr)R=A;else L=A;
  let m=table[2*q+x];assert(m!=="---","premature halt",c);let w=+m[0],d=m[1]==="R",p=m.charCodeAt(2)-65;if(d)L=[one([w]),...L];else R=[one([w]),...R];return [p,d,L,R];
 }
 function shift(c){let [q,dr,L,R]=c,A=dr?R:L;assert(A.length,"shift empty",c);let [b,e]=A[0],B=b.slice(),D=[],p=q,n=0;
  while(B.length){assert(n<512,"shift fuel");const m=table[2*p+B.shift()];assert(m!=="---","shift halt");p=m.charCodeAt(2)-65;let w=+m[0];if((m[1]==="R")===dr)D.unshift(w);else{assert(D.length,"shift escapes",q,dr,b);B.unshift(D.shift(),w)}n++}
  assert(p===q,"shift changes state",q,p);return [[q,dr,dr?[seg(D,e),...L]:L.slice(1),dr?R.slice(1):[seg(D,e),...R]],mul(e,n),{word:b.join(""),output:D.join(""),q,dr,n,e}];
 }
 let rr=[];
 function run(c,pf,dflt){let cost=C(0),trace=[];for(let i=0;i<pf.length;i++){let ins=pf[i];try{
   if(ins===".step"){c=step(c,dflt);cost=add(cost,C(1));}
   else if(ins===".shift"){let [a,b,t]=shift(c);c=a;cost=add(cost,b);trace.push(t)}
   else if(ins.startsWith(".rw ")){let m=ins.match(/^\.rw (true|false) (\d+) (.*)$/s);assert(m,ins);let cmd=m[3].trim();if(cmd.startsWith("("))cmd=cmd.slice(1,-1);let j=m[1]==="true"?2:3;c=c.slice();c[j]=rw(c[j],+m[2],cmd)}
   else if(ins.startsWith(".app ")){let m=ins.match(/^\.app (\d+) /);let r=rr[+m[1]],s=parse(bracket(ins,0)).map(lin);assert(r,"missing rule",ins);let l=subcfg(r.l,s),h=subcfg(r.r,s);assert(c[0]===l[0]&&c[1]===l[1],"app state");let newc=h.slice();for(let j of [2,3]){assert(eq(c[j].slice(0,l[j].length),l[j]),"app prefix",c,l,j);newc[j]=[...h[j],...c[j].slice(l[j].length)]}c=newc;let addcost=subst(r.cost,s);cost=add(cost,addcost);trace.push({app:+m[1],cost:addcost})}
   else if(ins===".done"){assert(i===pf.length-1,"done not last")}
   else throw Error("unsupported "+ins);
  }catch(e){throw Error(`instruction ${i}: ${ins}: ${e.message}`)}}return {c,cost,trace}}
 // The upstream .prove and .iter pairs are identical. Replay the first
 // .prove, validate its input/output and literal constant step count.
 let rd=source.slice(source.indexOf("private def rdefs"),source.indexOf("private def rule_1_pf"));
 let pr=rd.indexOf(".prove "), raw=parse(obj(rd,pr));
 let l=cfg(raw[0]),r=cfg(raw[1]), pf=splitInstructions(bracket(rd,rd.indexOf(obj(rd,pr),pr)+obj(rd,pr).length));
 let res=run(l,pf,false);assert(eq(res.c,r)&&eq(res.cost,C(4)),"base rule",res);
 // Verify iter's S, k, ds; build exact iteration result and validate base.
 let it=rd.indexOf(".iter "), S=cfg(parse(obj(rd,it)));assert(eq(subcfg(S,[V(0),add(V(1),C(1))]),l),"iter lhs");assert(eq(subcfg(S,[add(V(0),C(1)),V(1)]),r),"iter rhs");
 rr=[{l,r,cost:C(4)},{l:S,r:subcfg(S,[add(V(0),V(1)),C(0)]),cost:mul(V(1),4)}];
 const rows={};
 for(let k of [1,6,7,10,12,14,15,17,20,22,25,27,30,32]){
   let st=source.indexOf(`private theorem rule_${k}${k===6?"_halt":""} `);assert(st>=0,k);
   let i=source.indexOf("Cert.check",st),part=source.slice(i,source.indexOf(`rule_${k}_pf rfl`,i));
   let m=[...part.matchAll(/hub_(\d)\.substAll /g)];
   let l=subcfg(hubs[+m[0][1]-1],parse(bracket(part,m[0].index)).map(lin));
   let r=k===6?cfg(parse(obj(source,source.indexOf("private def rule_6_rhs")))):subcfg(hubs[+m[1][1]-1],parse(bracket(part,m[1].index)).map(lin));
   let pf=getPf(`rule_${k}_pf`),res=run(l,pf,true);assert(eq(res.c,r),"rule endpoint",k,res.c,r);
   if(k===6){let [q,dr,L,R]=r,A=dr?R:L;assert(A[0][0].length===1&&isC(A[0][1],1)&&table[2*q+A[0][0][0]]==="---","not actual halt");}
   rows[k]={cost:res.cost,steps:pf.filter(x=>x===".step").length,shifts:res.trace};
 }
 let ini=run([0,true,[],[]],getPf("init_pf"),true);assert(eq(ini.c,subcfg(hubs[1],[C(0),C(0),C(2)]))&&eq(ini.cost,C(12)),"init");
 return rows;
}
if(require.main===module) console.log(JSON.stringify(counted(require('fs').readFileSync(process.argv[2],'utf8')),null,2));
module.exports={counted};
