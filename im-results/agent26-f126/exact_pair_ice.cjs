"use strict";
const {bitModel}=require("./exact_unary_transducer.cjs");
const U=require("./structural_guard.cjs");
function teacherBatch(m,d,cap=200000,batch=100){
 let suffix=new Map,rev=d.map(()=>[]),q0=[];for(let i=0;i<d.length;i++){if(d[i].accept){suffix.set(i,[]);q0.push(i)}for(let [t,j] of d[i].t)rev[j].push([i,t])}
 for(let k=0;k<q0.length;k++)for(let [i,t] of rev[q0[k]])if(!suffix.has(i)){suffix.set(i,[t,...suffix.get(q0[k])]);q0.push(i)}
 let q=[],ix=new Set;function get(i,s,o,parent,t,e){let k=i+"/"+m.key(s)+"/"+o;if(ix.has(k))return;ix.add(k);q.push({i,s,o,parent,t,e})}
 const adv=(o,ts)=>{for(let t of ts){if(o<0)return -1;o=d[o].t.get(t)??-1}return o};
 function input(k,t,suf=[]){let a=[t];while(k>=0){a.push(q[k].t);k=q[k].parent}return a.reverse().concat(suf)}
 function output(k,e){let a=[e];while(k>=0){a.push(q[k].e);k=q[k].parent}return a.reverse().flat()}
 let cex=[],seen=new Set;function record(x){let k=JSON.stringify(x);if(!seen.has(k)){seen.add(k);cex.push(x)}}
 for(let [h,i] of d[0].t)for(let s of m.init(h))get(i,s,0,-1,h,[]);
 for(let k=0;k<q.length;k++){if(q.length>cap)return {cap:q.length,cex,products:q.length};let a=q[k];
 for(let [t,j] of d[a.i].t){let r=m.step(a.s,t);if(r.bad){record({negative:input(k,t,suffix.get(j)),reason:r.bad});continue}
 for(let b of r.out){let o=adv(a.o,b.e);if(b.s.z===2){if(!d[j].accept)throw Error("ended early");if(o<0||!d[o].accept)record({imp:[input(k,t),output(k,b.e)]});}else get(j,b.s,o,k,t,b.e)}}
 if(cex.length>=batch)return {cex,products:q.length}
 }
 return {closed:cex.length===0,cex,products:q.length}
}
function learnPairs(m,U,opts={}){
 let cutG=opts.cutG??5,modG=opts.modG??2,cutX=opts.cutX??6,modX=opts.modX??6,min=opts.min??4;
 const rounds=opts.rounds??2000,seedRuns=opts.seedRuns??20,seedSteps=opts.seedSteps??100,mergeMode=opts.mergeMode??0;
 const Z=4,O=5,E=3,xx=cutX+modX;
 const cl=(n,c,p)=>n<c?n:c+(n-c)%p,bump=(n,c,p)=>n<c?n+1:c+(n-c+1)%p;
 const pt=(g,x)=>10+g*xx+x,un=t=>[Math.floor((t-10)/xx),(t-10)%xx];
 const enc=w=>{let a=[w[0]];for(let i=1;i<w.length;i+=2)a.push(pt(cl(w[i],cutG,modG),cl(w[i+1],cutX,modX)));return a};
 const P=new Map,N=new Map,I=new Map,wk=w=>w.join(","),put=(map,w)=>map.set(wk(w),w),gok=w=>w.slice(1).every(t=>un(t)[1]>=min);
 let root=enc([0,1,14]);put(P,root);
 function nd(w){
 let y=w[0]===0?20:21,mode=w[0],buf=[mode?y:y-1],j=1,phase,out;
 while(true){let g=j>=w.length?null:w[j],x=w[j+1];
 if(g===null||g>=4){let base=mode?5:6;out=g===null?[base]:g===4?[base+x,...w.slice(j+2)]:[base,g-4,x,...w.slice(j+2)];phase=mode?1:0;if(!mode)buf[buf.length-1]++;break}
 if(mode&&g===1){if(x<2)return null;out=[3,1,x-1,...w.slice(j+2)];phase=0;break}
 let need=mode?(g===2?4:2):(g===1?3:g===2?4:2);if(x<need)return null;
 let odd=(x-need)%2,base=mode?(g===2?5:4):(g===1?4:g===2?3:2);if(!mode&&g!==1)buf.push(2);buf.push(base+x-need-odd);mode=1-odd;j+=2}
 for(let k=buf.length-1;k>=0;k--){let n=buf[k];if(!phase)out[0]+=n;else if(n===2)out[0]+=4;else{out[0]++;out=[3,n-2,...out]}phase=1-phase}
 return out[0]===3?[[0,1,...out.slice(2)],[0,3,...out.slice(2)]]:[[out[0]%2,...out.slice(1)]]
 }
 let seed=opts.seed??123456789,R=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
 for(let a=0;a<seedRuns;a++){let w=[0,1,14];for(let j=0;j<seedSteps;j++){let v=nd(w);if(!v)return {error:"real nondet failure",w};w=v[R()%v.length];let t=enc(w);if(!gok(t))return {error:"real guard failure",w};put(P,t)}}
 if(opts.samples){for(let w of opts.samples.P??[])put(P,w);for(let w of opts.samples.N??[])put(N,w);for(let [a,b] of opts.samples.I??[])I.set(wk(a)+"=>"+wk(b),[a,b]);}
 function build(){
 let nodes=[{t:new Map,typ:"start"}],ends=new Map;
 function insert(w){let i=0;for(let k=0;k<w.length;k++){let t=w[k],j=nodes[i].t.get(t);if(j===undefined){j=nodes.length;nodes[i].t.set(t,j);let typ=k===0?"head":mergeMode===0?"pair":mergeMode===1?(k===1?"first":"pair"):mergeMode===2?(k===1?"first"+w[0]:"pair"):(k===1?"first"+w[0]:"pair"+un(t)[1]%2);nodes.push({t:new Map,typ})}i=j}ends.set(wk(w),i);return i}
 for(let w of P.values())insert(w);for(let w of N.values())insert(w);for(let [a,b] of I.values()){insert(a);insert(b)}
 let pos=[...P.keys()].map(k=>ends.get(k)),neg=[...N.keys()].map(k=>ends.get(k)),imp=[...I.values()].map(([a,b])=>[ends.get(wk(a)),ends.get(wk(b))]);
 let par=nodes.map((_,i)=>i),types=nodes.map(x=>x.typ),find=x=>{while(par[x]!==x)x=par[x];return x};
 function labels(){
 let a=new Set(pos.map(find)),b=new Set(neg.map(find)),adj=new Map;
 for(let x of a)if(b.has(x))return null;
 for(let [i,j] of imp){let x=find(i),y=find(j);if(!adj.has(x))adj.set(x,[]);adj.get(x).push(y)}
 let q=[...a];for(let k=0;k<q.length;k++)for(let y of adj.get(q[k])||[])if(!a.has(y)){if(b.has(y))return null;a.add(y);q.push(y)}return a
 }
 if(!labels())return {error:"inconsistent abstraction samples",nodes:nodes.length};
 function merge(a,b){
 let q=[[a,b]],undo=[];
 function rollback(){for(let i=undo.length-1;i>=0;i--){let [k,x,y]=undo[i];if(k===0)par[x]=x;else nodes[x].t.delete(y)}}
 for(let k=0;k<q.length;k++){let x=find(q[k][0]),y=find(q[k][1]);if(x===y)continue;if(types[x]!==types[y]){rollback();return false}
 par[y]=x;undo.push([0,y]);for(let [t,j] of nodes[y].t){let h=nodes[x].t.get(t);if(h===undefined){nodes[x].t.set(t,j);undo.push([1,x,t])}else q.push([h,j])}}
 if(!labels()){rollback();return false}return true
 }
 let red=new Set([0]);
 while(true){red=new Set([...red].map(find));let blue=new Set;for(let i of red)for(let j of nodes[i].t.values()){let k=find(j);if(!red.has(k))blue.add(k)}if(!blue.size)break;let b=Math.min(...blue),ok=false;for(let a of red)if(types[a]===types[b]&&merge(a,b)){ok=true;break}if(!ok)red.add(b)}
 let acc=labels(),q=[],ix=new Map(),d=[];
 function get(i){i=find(i);let j=ix.get(i);if(j===undefined){j=q.length;ix.set(i,j);q.push(i)}return j}get(0);
 for(let k=0;k<q.length;k++){let i=q[k],t=new Map;for(let [a,j] of nodes[i].t){if(a>=10&&un(a)[1]<min)continue;t.set(a,get(j))}d.push({accept:acc.has(i),t})}
 return {d:U.trim(d),trie:nodes.length}
 }
 function unary(d){
 let q=[],ix=new Map(),o=[];
 function get(s){let k=s.join(","),j=ix.get(k);if(j===undefined){j=q.length;ix.set(k,j);q.push(s)}return j}
 get([0,0,0,0]);
 for(let k=0;k<q.length;k++){let [i,p,g,x]=q[k],t=new Map;function a(tk,s){t.set(tk,get(s))}
 if(p===0){for(let h of [0,1])if(d[i].t.has(h))a(h,[d[i].t.get(h),1,0,0])}
 if(p===1){if(g===0&&d[i].accept)a(E,[-1,3,0,0]);a(Z,[i,1,bump(g,cutG,modG),0]);if(g>0)a(O,[i,2,g,1])}
 if(p===2){a(O,[i,2,g,bump(x,cutX,modX)]);let j=d[i].t.get(pt(g,x));if(j!==undefined){a(Z,[j,1,1,0]);if(d[j].accept)a(E,[-1,3,0,0])}}
 o.push({accept:p===3,t})
 }
 return U.minimize(U.trim(o))
 }
 const hist=[],lasts=[];
 const ret=(more={})=>({...more,hist:hist.slice(-10),counts:{P:P.size,N:N.size,I:I.size},lasts:lasts.slice(-5),samples:{P:[...P.values()],N:[...N.values()],I:[...I.values()]}});
 for(let i=0;i<rounds;i++){
 let b=build();if(b.error)return ret({error:b.error});let d=unary(b.d),a=teacherBatch(m,d,opts.teacherCap??200000,opts.batch??100);
 hist.push({i,states:d.length,abstract:b.d.length,trie:b.trie,P:P.size,N:N.size,I:I.size,products:a.products,kind:a.closed?"closed":a.cap?"cap":"batch",cex:a.cex.length});
 if(a.closed||(a.cap&&!a.cex.length))return ret({closed:!!a.closed,cap:a.cap,dfa:d.map(x=>[+x.accept,[...x.t]]),pairDfa:b.d.map(x=>[+x.accept,[...x.t]])});
 for(let x of a.cex){if(x.negative){let w=enc(U.runs(x.negative));put(N,w);lasts.push({negative:w,reason:x.reason})}
 else{let [w,v]=x.imp.map(x=>enc(U.runs(x)));if(!gok(v)){put(N,w);lasts.push({guard:w,v})}
 else{let k=wk(w)+"=>"+wk(v);I.set(k,[w,v]);lasts.push({imp:[w,v]})}}}
 }
 return ret()
}
module.exports={learnPairs};
if(require.main===module){let [rounds=2000,seedRuns=20,seedSteps=100,mergeMode=0,cutG=5,modG=2,cutX=6,modX=6]=process.argv.slice(2).map(Number);let v=learnPairs(bitModel(),U,{rounds,seedRuns,seedSteps,mergeMode,cutG,modG,cutX,modX});console.log(JSON.stringify(v,null,2))}