// F421 principal transducer and finite-language abstract invariant search.
// This is an exact finite-graph check, not a Lean theorem.
function kernel(){
"use strict";
const repl={"10":"01","110":"011","010":"101"};
const tok=new Set(["00","011","111","10","110","010"]);
function ret(u){
 let s=u+"000",p=0,O=[],kind;
 for(;;){let x=s.slice(p,p+2);if(x==="00"){p+=2;kind="d";break}if(x==="10"){O.push("01");p+=2;continue}x=s.slice(p,p+3);if(x==="111")return {bad:true,p:p+2};if(x==="011"){p+=3;kind="e";break}if(x==="010"){O.push("101");p+=3}else if(x==="110"){O.push("011");p+=3}else throw Error(x)}
 let X="1"+O.join("")+(kind==="d"?"1":"10"),k=X.length%2,mid=[],b=0;
 for(let i=k;i<X.length;i+=2){let z=X.slice(i,i+2);if(z==="01")b++;if(i<X.length-2)mid.push(z==="11"?"00":z)}
 return {u:((k?"00":"10")+mid.join("")+(kind==="d"?"01":"10")+s.slice(p)).replace(/0+$/,""),p,kind,odd:k,cost:p+2*Math.floor(p/2)+4*b+2};
}
function principal(u){let r=ret(u);if(r.bad)return r;let z=ret(r.u);if(z.bad)throw Error("second bad");return {u:z.u,odd:r.odd,kind:r.kind,cost:r.cost+z.cost}}
function buildTrans(odd){
 const initial={p:"",b:odd?"":"1",last:"",rep:!!odd,err:false,copy:false};
 const states=[initial],idx=new Map([[JSON.stringify(initial),0]]),edges=[];
 for(let i=0;i<states.length;i++){
  const row=[];
  for(const bit of "01"){
   let s={...states[i]},out="",kind=0;
   const emit=x=>{if(s.err)return;if(!s.rep){if(x==="10"){out+=x;return}if(x==="00"){out+="1001";s.rep=true;return}s.err=true;return}out+=x};
   const feed=x=>{for(const z of x){if(!s.b)s.b=z;else{if(s.last)emit(s.last==="11"?"00":s.last);s.last=s.b+z;s.b=""}}};
   if(s.copy)out=bit;
   else {
    s.p+=bit;
    if(s.p==="111")kind=1;
    else if(repl[s.p]){feed(repl[s.p]);s.p=""}
    else if(s.p==="00"||s.p==="011"){
     const d=s.p==="00";feed(d?"1":"10");
     if(s.b||s.last!==(d?"11":"10"))kind=2;
     else{emit(d?"01":"10");if(!s.rep||s.err)kind=3;s={p:"",b:"",last:"",rep:true,err:false,copy:true}}
    }
   }
   if(kind)row.push({kind,out,to:-1});
   else{const key=JSON.stringify(s);let to=idx.get(key);if(to===undefined){to=states.length;states.push(s);idx.set(key,to)}row.push({kind,out,to})}
  }edges.push(row)
 }
 return {states,edges,init:odd?"1001":"10"}
}
const ts=[buildTrans(false),buildTrans(true)];
function transRun(u){
 let outputs=[];
 for(let T of ts){let x=0,out=T.init,valid=true;for(let b of u+"000"){let e=T.edges[x][+b];if(e.kind){valid=false;break}x=e.to;out+=e.out}if(valid&&T.states[x].copy)outputs.push(out.replace(/0+$/,""))}
 return outputs
}
function lead(l,b){switch(l){case 0:return b?1:-1;case 1:return b?-1:2;case 2:return b?1:3;case 3:return b?4:-1;default:return 4}}
function newGrammar(k,opt={}){
 const states=[],edges=[],idx=new Map();
 function intern(h,phase,par,first,last,count){
  const key=[h,opt.reset?phase:"",opt.parity?par:0,opt.first?first:"",opt.last?last:"",opt.count?count:0].join("|");
  let id=idx.get(key);if(id!==undefined)return id;id=states.length;
  states.push({h,phase:opt.reset||opt.first||opt.last||opt.count?phase:"",par:opt.parity||opt.first?par:0,first:opt.first?first:"",last:opt.last?last:"",count:opt.count?count:0});
  idx.set(key,id);edges.push([-1,-1]);return id
 }
 // If first-terminal tracking is enabled, the parse prefix must be
 // part of the state until the terminal; use reset phase unconditionally
 // with this option. Parity tags for first terminal use opt.parity.
 if(opt.first||opt.last||opt.count)opt={...opt,reset:true};
 let root=intern("#".repeat(k),"",0,"","","0");
 let nedge=0;
 function add(u){let x=root;
  for(const bit of u+"0".repeat(k+8)){
   const b=+bit;
   if(edges[x][b]!==-1){x=edges[x][b];continue}
   let {h,phase,par,first,last,count}=states[x];
   h=k?(h+bit).slice(-k):"";
   par=opt.parity?1-par:0;
   if(opt.reset){
    phase+=bit;
    if(tok.has(phase)){
     if(phase==="00"||phase==="011"||phase==="111"){
      const t=phase==="00"?"d":phase==="011"?"e":"F";
      if(opt.first&&!first)first=t+(opt.parity?par:"");
      if(opt.last)last=t;
      if(opt.count)count=Math.min(opt.count,Number(count)+1);
     }
     phase=""
    }
   }
   let y=intern(h,phase,par,first,last,count);edges[x][b]=y;x=y;nedge++;
  }
 }
 return {states,edges,root,add,nedge:()=>nedge,k,opt}
}
function liveGraph(G){
 let st=[],ed=[],idx=new Map(),rev=[],rev0=[];
 function intern(g,l){const key=g*5+l;if(idx.has(key))return idx.get(key);let i=st.length;idx.set(key,i);st.push({g,l});rev.push([]);rev0.push([]);return i}
 let root=intern(G.root,0);
 for(let i=0;i<st.length;i++){let {g,l}=st[i];let row=[];for(let b=0;b<2;b++){let g1=G.edges[g][b],l1=lead(l,b);let j=g1<0||l1<0?-1:intern(g1,l1);row.push(j);if(j>=0){rev[j].push([i,b]);if(b===0)rev0[j].push(i)}}ed.push(row)}
 let zero=new Uint8Array(st.length),dead=[];
 for(let i=0;i<st.length;i++){if(st[i].l===4&&ed[i][0]>=0)zero[i]=1;else dead.push(i)}
 for(let i=0;i<dead.length;i++)for(let j of rev0[dead[i]])if(zero[j]){zero[j]=0;dead.push(j)}
 let live=zero.slice(),toward=Array(st.length).fill(null),q=[];
 for(let i=0;i<st.length;i++)if(zero[i])q.push(i);
 for(let i=0;i<q.length;i++)for(let [j,b] of rev[q[i]])if(!live[j]){live[j]=1;toward[j]=[b,q[i]];q.push(j)}
 return {st,ed,root,live,zero,toward}
}
function check(G,T,cap=1000000){
 const L=liveGraph(G),ng=G.states.length,nt=T.states.length;
 function feed(g,s){for(const b of s){if(g<0)return -1;g=G.edges[g][+b]}return g}
 function key(i,t,o){return ((i*nt+t)*(ng+1)+(o+1))}
 let st=[],seen=new Map();
 function put(i,t,o,prev,b){let k=key(i,t,o);if(seen.has(k))return;seen.set(k,st.length);st.push({i,t,o,prev,b})}
 function path(i,bit){let r=[String(bit)];while(st[i].prev>=0){r.push(String(st[i].b));i=st[i].prev}return r.reverse().join("")}
 function extend(i){let r="";while(!L.zero[i]){let [b,j]=L.toward[i];r+=b;i=j}return r}
 if(!L.live[L.root])return {kind:"empty",visited:0};
 put(L.root,0,feed(G.root,T.init),-1,-1);
 for(let j=0;j<st.length;j++){
  const {i,t,o}=st[j];
  for(let b=0;b<2;b++){
   let i1=L.ed[i][b];if(i1<0||!L.live[i1])continue;
   let e=T.edges[t][b];if(e.kind===1)return {kind:"input bad",word:path(j,b)+extend(i1),visited:st.length};
   if(e.kind===2)continue;
   if(e.kind===3)return {kind:"internal leading error",word:path(j,b)+extend(i1),visited:st.length};
   let o1=feed(o,e.out);
   if(o1<0&&T.states[e.to].copy){let w=path(j,b)+extend(i1),r=principal(w);return {kind:"image violates",word:w,out:r.u,visited:st.length}}
   put(i1,e.to,o1,j,b)
  }
  if(st.length>cap)return {kind:"cap",visited:st.length}
 }
 return {kind:"closed",visited:st.length}
}
function samples(n=1200){
 let out=[],u="10010101";
 for(let i=0;i<n;i++){out.push(u);let r=principal(u);if(r.bad)throw Error("actual bad");let z=transRun(u);if(z.length!==1||z[0]!==r.u)throw Error("transducer mismatch "+i);u=r.u}
 return out
}
function saturate(k,opt,samples,limit=1000,cap=1000000){
 let G=newGrammar(k,opt);
 for(const u of samples)G.add(u);
 let initial=G.states.length,trace=[],maxVisited=0;
 for(let i=0;i<limit;i++){
  let a=check(G,ts[0],cap);maxVisited=Math.max(maxVisited,a.visited);
  let b=a.kind==="closed"?check(G,ts[1],cap):null;if(b)maxVisited=Math.max(maxVisited,b.visited);
  if(a.kind==="closed"&&b.kind==="closed")return {kind:"closed",initial,states:G.states.length,edges:G.nedge(),iterations:i,maxVisited,checks:[a,b],certificate:{states:G.states,edges:G.edges,root:G.root,k,opt}};
  let r=a.kind==="closed"?b:a;
  if(r.kind!=="image violates")return {kind:r.kind,initial,states:G.states.length,edges:G.nedge(),iterations:i,maxVisited,witness:r.word,trace:trace.slice(-6)};
  let before=G.nedge();G.add(r.out);
  if(G.nedge()===before)throw Error("counterexample not added: "+JSON.stringify(r));
  trace.push(r);
 }
 return {kind:"iteration cap",initial,states:G.states.length,edges:G.nedge(),iterations:limit,maxVisited,trace:trace.slice(-2)}
}
return {ret,principal,ts,transRun,newGrammar,liveGraph,check,samples,saturate}
}
const K=kernel();
if(typeof module!=='undefined')module.exports=K;
if(typeof require!=='undefined'&&require.main===module){let k=Number(process.argv[2]||9),name=process.argv[3]||'first',opts={raw:{},parity:{parity:true},first:{first:true,parity:true},turn:{first:true,parity:true,last:true},count:{first:true,parity:true,last:true,count:3}};console.log(JSON.stringify(K.saturate(k,opts[name],K.samples(Number(process.argv[4]||1200)),Number(process.argv[5]||600),300000)));}
