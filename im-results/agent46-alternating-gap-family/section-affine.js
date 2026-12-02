function A(c,d=0n){return [BigInt(c),BigInt(d)]}

function add(a,b){return [a[0]+b[0],a[1]+b[1]]}

function mul(a,n){n=BigInt(n);return [a[0]*n,a[1]*n]}

function minus(a,n){return [a[0]-BigInt(n),a[1]]}

class Guard{
 constructor(){this.max=null;this.reason=null}
 limit(n,reason){if(this.max===null||n<this.max){this.max=n;this.reason=reason}}
 positive(a){const [c,d]=a;if(c<0n)throw Error("negative count");if(c===0n){if(d!==0n)this.limit(0n,"zero branch");return false}if(d<0n)this.limit((c-1n)/(-d),"positive branch");return true}
 parity(a){if(a[1]%2n!==0n)this.limit(0n,"parity branch");return Number(a[0]%2n)}
 half(a){this.parity(a);return [a[0]/2n,a[1]/2n]}
}

function sectionAffine(f,G,guard){
 let i=0,rem=G.length?G[0][1]:A(0),V=[],vl=A(0),cost=A(0),a,delta=0,pre=[],gate=null,gates={};
 function push(O,s,n=A(1)){if(!guard.positive(n))return;let z=O[O.length-1];if(z&&z[0]===s)z[1]=add(z[1],n);else O.push([s,n])}
 function peek(){return i<G.length?G[i][0]:undefined}
 function pop(){const g=peek();if(g!==undefined){rem=minus(rem,1);if(!guard.positive(rem)){i++;rem=i<G.length?G[i][1]:A(0)}}return g}
 function run(){let n=rem;if(guard.positive(n)){i++;rem=i<G.length?G[i][1]:A(0)}return n}
 function v(s,n=A(1)){push(V,s,n);vl=add(vl,n)}
 function charge(n){cost=add(cost,Array.isArray(n)?n:A(n))}
 v(1);
 while(true){
  let g=peek();
  if(g===3){let n=run();v(1,mul(n,2));charge(mul(n,4));continue}
  g=pop();let t=peek();
  if(g===2){
   let k=A(0);if(t===1){k=run();t=peek();v(1,k)}
   if(t===0){pop();v(1);v(2);charge(add(A(9),mul(k,4)));if(peek()===0){pop();continue}delta=-1;a=1;break}
   v(1,A(3));charge(add(A(8),mul(k,4)));if(t===2){pop();continue}delta=-3;a=1;break
  }
  if(g===0){a=2;charge(3);break}
  if(g===undefined||g>=4){if(g!==undefined)pre.push(g-4);v(1,A(2));a=1;charge(4);break}
  if(g!==1)throw Error("invalid gap");
  gate=t===undefined?-1:t;
  if(t===0)return {G:null,cost:add(cost,A(3)),gate,gates};gates[gate]=(gates[gate]||0n)+1n;
  if(f==="0RB"){delta=1;a=2;charge(7);break}
  if(f==="0RE"||f==="1LB"){if(f==="1LB"&&t===1){pop();delta=3;a=2;charge(9);break}delta=-1;v(1);a=2;charge(f==="0RE"?5:7);break}
  if(f==="1LA"){v(1,A(2));charge(4);if(t===1){pop();continue}delta=-2;a=1;break}
  if(f==="1RA"){delta=-1;pre.push(0)}
  if(f!=="1RA"&&f!=="0RA")throw Error("variant");
  v(1);a=1;charge(4);break;
 }
 let O=[],pending=0;
 const even=guard.parity(vl)===0;
 if(even){push(O,2);push(O,0);charge(18)}else charge(6);
 function pair(b,c){if(b===1){push(O,c+2);charge(c+5)}else{push(O,2);push(O,c);charge(c+14)}}
 for(let j=0;j<V.length;j++){
  const [s,nn]=V[j];let n=minus(nn,even&&j===0?1:0);
  if(pending&&guard.positive(n)){pair(pending,s);pending=0;n=minus(n,1)}
  let pairs=guard.half(n);if(guard.positive(pairs)){if(s===1){push(O,3,pairs);charge(mul(pairs,6))}else{push(O,2,mul(pairs,2));charge(mul(pairs,16))}}
  if(guard.parity(n))pending=s;
 }
 if(!pending)throw Error("decoder parity");
 if(pending===1){push(O,a+1);charge(a+4)}else{push(O,2);push(O,a-1);charge(a+13)}
 for(const s of pre)push(O,s);
 if(delta&&peek()!==undefined)push(O,pop()+delta);
 if(i<G.length){push(O,G[i][0],rem);for(let j=i+1;j<G.length;j++)push(O,...G[j])}
 return {G:O,cost,gate,gates};
}

function evaluate(G,t){t=BigInt(t);return G&&G.map(([s,[c,d]])=>[s,c+d*t])}

function ray(f,base,d,period){
 let G=base.map(([s,c],i)=>[s,A(c,d[i])]),guard=new Guard,cost=A(0),gates={};
 for(let k=0;k<period;k++){
  const r=sectionAffine(f,G,guard);if(!r.G||guard.max===0n)return {ok:false,max:guard.max,reason:guard.reason,at:k};
  G=r.G;cost=add(cost,r.cost);for(const [x,v] of Object.entries(r.gates))gates[x]=(gates[x]||0n)+v;
 }
 const match=G.length===base.length&&G.every(([s,[c,v]],i)=>s===base[i][0]&&c===base[i][1]+d[i]&&v===d[i]);
 return {ok:match,max:guard.max,cost,gates,reason:guard.reason,output:G};
}

function plain(f,G,numberStep){
 if(numberStep&&G.every(x=>x[1]<1000000000000n)){
  const r=numberStep(f,G.map(([s,n])=>[s,Number(n)]));return {G:r.G&&r.G.map(([s,n])=>[s,BigInt(n)]),cost:BigInt(r.cost),gate:r.gate,gates:Object.fromEntries(Object.entries(r.gates).map(([k,v])=>[k,BigInt(v)]))}
 }
 const r=sectionAffine(f,G.map(([s,n])=>[s,A(n)]),new Guard);return {G:evaluate(r.G,0),cost:r.cost[0],gate:r.gate,gates:r.gates};
}

function drive(f,target,maxEvents,numberStep,maxPeriod=256){
 let G=[[2,1n],[0,1n],[2,1n]],n=0n,steps=32n,seen=new Map,gates={},events=0,skips=0,skipped=0n,largest=0n,examples=[],infinite=null,tests=0,rayOk=0;
 while(n<target&&events<maxEvents){
  events++;
  let shape=G.map(x=>x[0]).join(","),prev=seen.get(shape);
  if(prev&&n-prev.n<=BigInt(maxPeriod)){
   let d=G.map((x,i)=>x[1]-prev.G[i][1]);
   if(d.some(x=>x!==0n)){
    const p=Number(n-prev.n);tests++;let r=ray(f,prev.G,d,p);
    if(r.ok){rayOk++;
     if(r.max===null){infinite={base:prev.G,at:prev.n,period:p,d,cost:r.cost,gates:r.gates};break}
     let k=r.max,cap=(target-n)/BigInt(p);if(k>cap)k=cap;
     if(k>0n){if(examples.length<10)examples.push({at:prev.n,period:p,base:prev.G,d,max:r.max,skip:k,cost:r.cost,gates:r.gates});
      G=G.map(([s,c],i)=>[s,c+k*d[i]]);
      steps+=k*r.cost[0]+r.cost[1]*k*(k+1n)/2n;
      n+=k*BigInt(p);skipped+=k*BigInt(p);if(k*BigInt(p)>largest)largest=k*BigInt(p);skips++;
      for(const [x,c] of Object.entries(r.gates))gates[x]=(gates[x]||0n)+k*BigInt(c);
      seen.clear();continue;
     }
    }
   }else{infinite={base:prev.G,at:prev.n,period:Number(n-prev.n),d,cost:null,gates:null};break}
  }
  seen.set(shape,{n,G});
  const r=plain(f,G,numberStep);steps+=r.cost;for(const [x,v] of Object.entries(r.gates))gates[x]=(gates[x]||0n)+v;
  if(!r.G){G=null;break}G=r.G;n++;
 }
 return {f,n,steps,events,skips,skipped,largest,tests,rayOk,gates,examples,infinite,G};
}

module.exports={A,Guard,sectionAffine,evaluate,ray,plain,drive};
