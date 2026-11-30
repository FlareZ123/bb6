// Source rule shapes: upstream G16 Tape.v, Fam1.v, Fam2.v at 8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b.
// Symbolic affine run checker, exact BigInt macro clock, independent primitive tests.
function main(){
 const raw=[
 ["1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF","F","C",1,0],
 ["1RB1RC_1LA0LE_1RD1RC_1LB0RA_---0LF_1RD1LF","F","C",1,0],
 ["1RB0LC_1LC0RE_0LA1LD_1LA1LD_---0RF_1LA1RF","F","D",1,1],
 ["1RB0LF_1LC0RD_1LA1LC_---0RE_1LA1RE_0LA1LC","E","C",1,1],
 ["1RB0LF_1LC0RD_1LA1LC_---0RE_1LA1RE_1LB1LC","E","C",1,1],
 ["1RB1RC_1RC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF","F","C",1,0],
 ["1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF","F","A",1,0],
 ["1RB---_0RC1RB_1LC1RD_1RA0LE_1RB0LF_0RD1LF","F","B",2,0],
 ["1RB0LE_1RC---_1RD1RC_1LA0RA_0RB0LF_1RD1LF","F","C",1,0],
 ["1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1LB---","E","B",2,0],
 ["1RB1LA_1LC0RC_1RE0LD_0RE0LA_1RF---_1RB1RF","A","F",1,0],
 ["1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1RB---","E","B",2,0],
 ["1RB0LE_0RC1RB_1LC1RD_0RF0LA_0RD1LE_1LA---","E","B",2,0],
 ["1RB---_0LC1LB_1RC1LD_1LA0RE_1LB0RF_0LD1RF","F","B",2,1],
 ["1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF","F","D",2,0],
 ["1RB0LB_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF","F","D",2,0]];
 const vars=["p","n","y","q","x","cur","e"],C=n=>[n,0,0,0,0,0,0,0];
 const add=(a,b)=>a.map((x,i)=>x+b[i]),minus=(a,b)=>a.map((x,i)=>x-b[i]);
 const eq=(a,b)=>a.every((x,i)=>x===b[i]),zero=a=>a.every(x=>!x),nonneg=a=>a.every(x=>x>=0);
 function canon(a){
   const o=[];
   for(const [s,n] of a){
     if(typeof s==="string"){if(s==="Z"&&o.length&&o[o.length-1][0]===0)o.pop();o.push([s,null]);continue}
     if(!nonneg(n))throw Error("negative or split-needed length "+JSON.stringify(n));
     if(zero(n))continue;
     if(o.length&&o[o.length-1][0]===s)o[o.length-1][1]=add(o[o.length-1][1],n);else o.push([s,n]);
   }
   return o;
 }
 function pop(a){
   const [s,n]=a[0];if(s==="Z")return [0,a];
   if(typeof s==="string")throw Error("read opaque "+s);
   if(n[0]<1)throw Error("unknown positivity "+JSON.stringify(n));
   return [s,canon([[s,minus(n,C(1))],...a.slice(1)])];
 }
 function push(a,s,n=C(1)){return canon([[s,n],...a]);}
 const sideEq=(a,b)=>a.length===b.length&&a.every(([s,n],i)=>s===b[i][0]&&(n===null?b[i][1]===null:eq(n,b[i][1])));
 const same=(a,b)=>a.q===b.q&&sideEq(a.l,b.l)&&sideEq(a.r,b.r);
 const tail=s=>[[s,null]];
 function cfg(f,l,p,r,y,rx){return {q:f,l:canon([[1,r],[0,C(1)],[1,p],...l]),r:canon([[1,C(1)],[0,C(2)],[1,y],...rx])}}
 function AP(a,cur,l,r){return {q:a,l:canon([[1,cur],...l]),r:canon(r)}}
 function LS(f,P,r){return {q:f,l:tail("Z"),r:canon([[0,C(1)],[1,P],[0,C(2)],[1,C(1)],...r])}}
 function RS(xs){return canon([...xs.flatMap(x=>[[0,C(1)],[1,C(x)]]),...tail("Z")])}
 function CC(a,fam,xs){return AP(a,C(fam),RS([4,6,...xs]),tail("Z"))}
 const specs={round:["p","n","y"],even:["q","p","y"],odd:["p","y"],cross:["cur","e"],tail:["x","q"],top:["p","y"],ls:["n"],ls1:[],ls2:[],ls3:[],start:[]};
 function setup(rule,f,a,fam,v){
   const L=tail("L"),R=tail("R"),Z=tail("Z"),A=(k,n=0)=>add(v[k],C(n));
   switch(rule){
     case "round":return [cfg(f,L,A("p"),A("n",2),A("y"),R),cfg(f,L,A("p",1),A("n"),A("y",1),R)];
     case "even":return [cfg(f,canon([[0,C(1)],[1,A("q")],...L]),A("p",fam===1?3:1),C(fam===1?1:0),A("y"),R),
       cfg(f,L,A("q",fam===1?1:0),A("p"),C(fam===1?2:1),canon([[0,C(1)],[1,A("y",fam===1?1:0)],...R]))];
     case "odd":return [cfg(f,L,A("p"),C(fam===1?2:1),A("y"),R),AP(a,A("y",3),canon([[0,C(1)],[1,A("p",fam===1?2:1)],...L]),R)];
     case "cross":return [AP(a,A("cur"),L,canon([[0,C(1)],[1,A("e",2)],...R])),
       AP(a,A("e",fam===1?1:2),canon([[0,C(1)],[1,A("cur",fam===1?1:0)],...L]),R)];
     case "tail":return [AP(a,C(fam),canon([[0,C(1)],[1,C(4)],[0,C(1)],[1,C(6)],[0,C(1)],[1,A("x",3)],[0,C(1)],[1,A("q")],...L]),Z),
       cfg(f,L,A("q",fam===1?1:0),A("x",fam===1?4:7),C(fam===1?2:1),RS([6,4,2]))];
     case "top":return [cfg(f,Z,A("p",1),C(fam===1?1:0),A("y"),R),LS(f,A("p",1),canon([[0,C(1)],[1,A("y",fam===1?1:0)],...R]))];
     case "ls":return [LS(f,A("n",4),R),cfg(f,Z,C(1),A("n",1),C(2),R)];
     case "ls1":return [LS(f,C(fam===1?1:2),R),AP(a,C(fam===1?3:4),RS([1]),R)];
     case "ls2":return [LS(f,C(fam===1?2:3),R),null];
     case "ls3":return [LS(f,C(3),R),AP(a,C(4),RS([2]),R)];
     case "start":return [{q:"A",l:Z,r:Z},CC(a,fam,[9,10])];
   }
 }
 function transition(table,mirror,q,sym){
   const tr=table[2*(q.charCodeAt(0)-65)+sym];
   if(tr==="---")return null;
   return [Number(tr[0]),mirror?(tr[1]==="L"?"R":"L"):tr[1],tr[2]];
 }
 function simulate(raw,f,a,fam,mirror,rule,v){
   const table=raw.replace(/_/g,"").match(/.../g);
   const [start,target]=setup(rule,f,a,fam,v);let s=start,cost=C(0);
   for(let i=0;i<2000;i++){
     if(i&&target&&same(s,target))return cost;
     const head=s.r[0][0];
     if(typeof head==="string"&&head!=="Z")throw Error("opaque head "+head+" at "+i+" "+JSON.stringify(s));
     const sym=head==="Z"?0:head,t=transition(table,mirror,s.q,sym);
     if(!t){if(!target)return cost;throw Error("unexpected halt "+i)}
     const [b,d,q]=t;
     if(sym===1&&b===1&&q===s.q){
       if(d==="R"){
         const n=s.r[0][1];if(n[0]<1)throw Error("uncertain sweep");
         cost=add(cost,n);s={q,l:push(s.l,1,n),r:s.r.slice(1)};continue;
       }
       const n=s.l[0][0]===1?s.l[0][1]:C(0);
       let l=zero(n)?s.l:s.l.slice(1);const [h,l2]=pop(l);const r=push(push(pop(s.r)[1],1,add(n,C(1))),h);
       cost=add(cost,add(n,C(1)));s={q,l:l2,r};continue;
     }
     const rt=pop(s.r)[1];cost=add(cost,C(1));
     if(d==="R")s={q,l:push(s.l,b),r:rt};
     else{const [h,l]=pop(s.l);s={q,l,r:push(push(rt,b),h)}}
   }
   throw Error("loop limit");
 }
 function cases(names,cb,env={},i=0){
   if(i===names.length){cb(env);return}
   const name=names[i],j=vars.indexOf(name)+1;
   for(let x=0;x<=5;x++){const val=C(x);if(x===5)val[j]=1;cases(names,cb,{...env,[name]:val},i+1)}
 }
 const rows=[];let regions=0;
 for(let k=0;k<raw.length;k++){
   const [t,f,a,fam,m]=raw[k];const row={machine:k+1,table:t,f,a,fam,mirror:!!m,counts:{}};
   for(const [rule,names] of Object.entries(specs)){
     if(rule==="ls3"&&fam===2)continue;
     let formula=null,results=[];
     cases(names,v=>{
       const c=simulate(t,f,a,fam,m,rule,v);regions++;results.push({v,c});
       if(names.every(n=>v[n][vars.indexOf(n)+1]===1)){
         formula=c.slice();for(const n of names)formula[0]-=5*c[vars.indexOf(n)+1];
       }
     });
     for(const {v,c} of results){
       let pred=C(formula[0]);for(const n of names){const j=vars.indexOf(n)+1;pred=add(pred,v[n].map(x=>x*formula[j]));}
       if(!eq(pred,c))throw Error("piecewise count: "+JSON.stringify({k,rule,formula,v,c,pred}));
     }
     row.counts[rule]=formula;
   }rows.push(row);
 }
 function rawCost(row,rule,v={}){
   const a=row.counts[rule];if(!a)throw Error("missing rule");
   return a.reduce((s,c,i)=>s+BigInt(c)*(i?BigInt(v[vars[i-1]]||0):1n),0n);
 }
 function macro(s,row){
   const family=row.fam,rc=(k,v)=>rawCost(row,k,v),zig=(k,b)=>k*(rc("round",{n:b}))+2n*k*(k-1n);
   const pass=rr=>rr.concat([6n,4n,2n]).reduce((v,e)=>v+rc("cross",{e:e-2n}),0n);
   if(s.length<2||s.some((x,i)=>x<(i===s.length-1?1n:3n)))throw Error("invalid section");
   let cost=rc("tail",{x:s[0]-3n}),r=s[0]+2n,rr=[];
   for(let i=1;i<s.length;i++){
     const x=s[i],last=i===s.length-1;
     if(r%2n){
       const m=(r-3n)/2n,k=family===1?m:m+2n,b=family===1?2n:1n;
       cost+=zig(k,b)+rc("odd",{y:b===2n?2n+k:1n+k})+pass(rr);
       return {halt:false,ordinary:cost,next:[...rr,(r+9n)/2n,x+(r+3n)/2n,...s.slice(i+1)]};
     }
     const m=r/2n-1n,k=family===1?m:m+2n,b=family===1?1n:0n;
     cost+=zig(k,b);
     if(!last){
       cost+=rc("even",{p:family===1?x+m-2n:x+m+1n});
       rr.push(r/2n+2n);r=x+r/2n-2n;continue;
     }
     cost+=rc("top",{p:family===1?x+m:x+m+1n});rr.push(r/2n+2n);
     let P=x+r/2n;
     for(;;){
       if(P===2n)return {halt:true,ordinary:cost+rc("ls2"),next:null};
       if(P%2n===0n){
         if(P<4n)throw Error("invalid top parameter");
         const h=P/2n-2n;
         if(family===1)cost+=rc("ls",{n:2n*h})+zig(h,1n)+rc("top",{p:h});
         else cost+=rc("ls",{n:2n*h+1n})+zig(h+1n,0n)+rc("top",{p:h+1n});
         rr.push(P/2n+1n);P=P/2n-1n;continue;
       }
       if(P===1n)cost+=rc("ls1");
       else if(family===1&&P===3n)cost+=rc("ls3");
       else if(family===1){const h=(P-5n)/2n;cost+=rc("ls",{n:2n*h+1n})+zig(h,2n)+rc("odd",{y:2n+h});}
       else{const h=(P-3n)/2n;cost+=rc("ls",{n:2n*h})+zig(h,1n)+rc("odd",{y:2n+h});}
       cost+=pass(rr);
       return {halt:false,ordinary:cost,next:[...rr,(P+1n)/2n+3n,(P+1n)/2n]};
     }
   }
   throw Error("unreachable");
 }
 function primitive(row,conf,n){
   const table=row.table.replace(/_/g,"").match(/.../g);
   let {q,h,ones}=conf;
   if(n>10000000n)throw Error("test limit");
   for(let i=0;i<Number(n);i++){
     const t=transition(table,row.mirror,q,ones.has(h)?1:0);
     if(!t)throw Error("premature halt "+i+" of "+n);
     const [b,d,next]=t;if(b)ones.add(h);else ones.delete(h);h+=d==="R"?1:-1;q=next;
   }
   return {q,h,ones};
 }
 function section(row,s,h=0){
   const ones=new Set();let j=h-1;
   for(const n of [BigInt(row.fam),4n,6n,...s]){
     for(let k=0;k<Number(n);k++)ones.add(j--);j--;
   }
   return {q:row.a,h,ones};
 }
 function checkConf(row,conf,s){
   const expected=section(row,s,conf.h);
   if(conf.q!==expected.q||conf.ones.size!==expected.ones.size||[...conf.ones].some(p=>!expected.ones.has(p)))
     throw Error("section mismatch machine "+row.machine+" stack "+s.join(",")+" state "+conf.q);
 }
 let primitiveMoves=0n,checkedMacros=0,checkedHits=0;const prefix=[];
 for(const row of rows){
   let s=[9n,10n],cost=rawCost(row,"start"),conf=primitive(row,{q:"A",h:0,ones:new Set()},cost);
   checkConf(row,conf,s);primitiveMoves+=cost;
   for(let i=0;i<64;i++){
     const m=macro(s,row);
     if(m.halt)throw Error("unexpected seed hit "+i);
     conf=primitive(row,conf,m.ordinary);checkConf(row,conf,m.next);
     primitiveMoves+=m.ordinary;cost+=m.ordinary;checkedMacros++;s=m.next;
   }
   prefix.push({machine:row.machine,ordinaryAfter64:cost.toString(),stack:s.map(String)});
   for(const P of [6n,14n,30n,62n]){
     const s=[4n,P-3n],m=macro(s,row);
     if(!m.halt)throw Error("expected prepared hit");
     const c=primitive(row,section(row,s),m.ordinary),table=row.table.replace(/_/g,"").match(/.../g);
     if(transition(table,row.mirror,c.q,c.ones.has(c.h)?1:0)!==null)throw Error("bad terminal clock");
     primitiveMoves+=m.ordinary;checkedHits++;
   }
 }
 return {vars,rows,regions,checkedMacros,checkedHits,primitiveMoves:primitiveMoves.toString(),prefix};
}
console.log(JSON.stringify(main(),null,2));
