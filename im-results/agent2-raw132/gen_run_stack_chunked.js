'use strict';
function makePlan(table,s,dl,dr,mode,cap=600,blockcap=100,chunk=0,zchunk=0,lchunk=0){
  const [phase,l,r]=s;
  if(l.slice(0,dl).some(x=>(x>=1000?x-999:x)>blockcap)||r.slice(0,dr).some(x=>x[0]>blockcap||x[1]>blockcap))return {fail:'blockcap'};
  let L=l.slice(0,dl).map(k=>k>=1000?'1'.repeat(k-999):'1'.repeat(k)+'0').join('');
  let R=r.slice(0,dr).map(([z,o])=>'0'.repeat(z)+'1'.repeat(o)).join('');
  const lo=l.length>=dl,ro=r.length>=dr;
  let q=phase>>1,a=phase&1,fallback=null;
  for(let n=0;n<=cap;n++){
    const h=q*2+a;
    if(n){
      let left=lo?L:L.replace(/0+$/,'');
      let right=ro?R:R.replace(/0+$/,'');
      if((!lo||!left||left.endsWith('0')||lchunk>0)&&(!ro||!right||right.endsWith('1')||zchunk>0)){
        let lp=[];for(let s of left.match(/1*0|1+$/g)||[]){let z=s.endsWith('0'),k=s.length-Number(z);while(lchunk&&k>=lchunk){lp.push(999+lchunk);k-=lchunk}if(z||!lo)lp.push(k);else if(k)lp.push(999+k)}
        let rp=right.match(/0*1+|0+$/g)?.map(s=>[s.match(/^0*/)[0].length,(s.match(/1+$/)||[''])[0].length])||[];
        if(chunk||zchunk){let nr=[];for(let [z,o] of rp){while(zchunk&&z>zchunk){nr.push([zchunk,0]);z-=zchunk}while(chunk&&o>chunk){nr.push([z,chunk]);z=0;o-=chunk}if(z||o)nr.push([z,o])}rp=nr}
        if(lp.every(x=>(x>=1000?x-999:x)<=blockcap)&&rp.every(x=>x[0]<=blockcap&&x[1]<=blockcap)){
          let p={phase:h,lp,rp,dl,dr,n};
          if(h===0||mode==='any')return p;
          if(typeof mode==='number'){if((mode&(1<<h))!==0)fallback=p;}else if(mode!=='strict'&&(!fallback||mode==='last'))fallback=p;
        }
      }
    }
    if(n===cap)break;
    const tr=table[h];
    if(tr==='---')return fallback||{fail:'hole',phase:h,n};
    if(tr[1]==='R'){
      if(!R.length&&ro)return fallback||{fail:'right sentinel',phase:h,n};
      L=tr[0]+L;a=R.length?+R[0]:0;R=R.slice(1);
    }else{
      if(!L.length&&lo)return fallback||{fail:'left sentinel',phase:h,n};
      R=tr[0]+R;a=L.length?+L[0]:0;L=L.slice(1);
    }
    q=tr.charCodeAt(2)-65;
  }
  return fallback||{fail:'timeout'};
}
function closure(t,depth,dlmax,drmax,mode,limit=5000,adaptive=false,cap=600,blockcap=100,chunk=0,zchunk=0,lchunk=0,operationLimit=5000000){
  const K=JSON.stringify;let table=t.match(/.../g),states=new Map(),edges=[new Map(),new Map()],waiting=[new Map(),new Map()],queue=[],seenQ=new Set(),plans=new Map(),operations=0;
  const add=(q,l,r)=>{let k=K([q,l,r]);if(!states.has(k)){states.set(k,[q,l,r]);en(k)}};
  function en(k){if(!seenQ.has(k)){seenQ.add(k);queue.push(k)}}
  function edge(i,a,b){let k=K(a),v=edges[i].get(k);if(!v){v=new Map();edges[i].set(k,v)}let kb=K(b);if(!v.has(kb)){v.set(kb,b);for(let s of waiting[i].get(k)||[])en(s)}}
  function pop(i,p,n,s){let m=new Map([[K(p),p]]);while(n--){let out=new Map();for(let [k,v] of m){if(!waiting[i].has(k))waiting[i].set(k,new Set());waiting[i].get(k).add(s);for(let [j,t] of edges[i].get(k)||[])out.set(j,t)}m=out}return [...m.values()]}
  function push(i,word,tail){for(let j=word.length-1;j>=0;j--){let p=[word[j],...tail.slice(0,depth-1)];edge(i,p,tail);tail=p}return tail}
  edge(0,[],[]);edge(1,[],[]);add(0,[],[]);
  for(let i=0;i<queue.length;i++){
    let s=queue[i];seenQ.delete(s);let [q,l,r]=states.get(s);
    let ctx=K([q,l.slice(0,dlmax),r.slice(0,drmax)]),p=plans.get(ctx);
    if(!p){
      if(adaptive){
        let choices=[];for(let dl=1;dl<=dlmax;dl++)for(let dr=1;dr<=drmax;dr++){
          let z=makePlan(table,[q,l,r],dl,dr,mode,cap,blockcap,chunk,zchunk,lchunk);if(!z.fail)choices.push(z);else p=z;
        }
        if(choices.length)p=choices.sort((a,b)=>(a.phase!==0)-(b.phase!==0)||(a.dl+a.dr-b.dl-b.dr)||b.n-a.n)[0];
      }else p=makePlan(table,[q,l,r],dlmax,drmax,mode,cap,blockcap,chunk,zchunk,lchunk);
      if(p.fail)return {...p,states:states.size,ctx:JSON.parse(ctx)};
      plans.set(ctx,p);
    }
    let L=pop(0,l,p.dl,s),R=pop(1,r,p.dr,s);
    for(let lt of L)for(let rt of R){if(++operations>operationLimit)return {fail:'operation limit',states:states.size};add(p.phase,push(0,p.lp,lt),push(1,p.rp,rt));if(states.size>limit)return {fail:'limit',states:states.size,ctx:JSON.parse(ctx)}}
    if(queue.length>limit*100)return {fail:'queue limit',states:states.size};
  }
  return {states:[...states.values()],edges:edges.map(e=>[...e].flatMap(([a,bs])=>[...bs.values()].map(b=>[JSON.parse(a),b]))),plans:[...plans].map(([ctx,p])=>[JSON.parse(ctx),p]),depth,dlmax,drmax,chunk,zchunk,lchunk};
}
module.exports={closure,makePlan};
if(require.main===module){const fs=require('fs');const rows=fs.readFileSync(process.argv[2]||'LC-residuals.tsv','utf8').trim().split(/\n/).map(x=>x.split(/\s+/));const recipes=[["10395",4,1,3,"strict",5,0,0],["3605",3,1,2,32,0,4,3],["3610",3,1,2,32,0,4,3],["7740",3,1,2,32,0,4,3],["8674",3,1,2,32,0,4,3],["8799",5,4,2,"strict",4,0,0],["9462",5,4,2,"strict",4,0,0]];const out=[];for(const [id,d,dl,dr,mode,c,z,l] of recipes){const [branch,_,t]=rows.find(x=>x[1]===id);const cert=closure(t,d,dl,dr,mode,5000,false,600,100,c,z,l);if(cert.fail)throw Error(id+' '+cert.fail);out.push({branch,id,t,mode,cert});console.log(id,cert.states.length,cert.plans.length)}fs.writeFileSync(process.argv[3]||'LC-chunked-candidates.json',JSON.stringify(out))}
