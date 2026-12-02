function pushRun(a,s,n=1){if(!n)return;if(!Number.isSafeInteger(n)||n<0)throw Error("count");let z=a[a.length-1];if(z&&z[0]===s){z[1]+=n;if(!Number.isSafeInteger(z[1]))throw Error("count overflow")}else a.push([s,n])}

function pack(g){let a=[];for(const x of g)pushRun(a,x);return a}

function unpack(g){let a=[];for(const [x,n] of g)for(let k=0;k<n;k++)a.push(x);return a}

function sectionRLE(f,G){
 let i=0,rem=G.length?G[0][1]:0,V=[],vl=0,cost=0,a,delta=0,pre=[],gate=null,gates={};
 function peek(){return i<G.length?G[i][0]:undefined}
 function pop(){const g=peek();if(g!==undefined){if(--rem===0){i++;rem=i<G.length?G[i][1]:0}}return g}
 function run(){let n=rem;if(n){i++;rem=i<G.length?G[i][1]:0}return n}
 function v(s,n=1){pushRun(V,s,n);vl+=n}
 v(1);
 while(true){
  let g=peek();
  if(g===3){let n=run();v(1,2*n);cost+=4*n;continue}
  g=pop();let t=peek();
  if(g===2){
   let k=0;if(t===1){k=run();t=peek();v(1,k)}
   if(t===0){pop();v(1);v(2);cost+=9+4*k;if(peek()===0){pop();continue}delta=-1;a=1;break}
   v(1,3);cost+=8+4*k;if(t===2){pop();continue}delta=-3;a=1;break
  }
  if(g===0){a=2;cost+=3;break}
  if(g===undefined||g>=4){if(g!==undefined)pre.push(g-4);v(1,2);a=1;cost+=4;break}
  if(g!==1)throw Error("invalid gap");
  gate=t===undefined?-1:t;
  if(t===0)return {G:null,cost:cost+3,gate,gates};gates[gate]=(gates[gate]||0)+1;
  if(f==="0RB"){delta=1;a=2;cost+=7;break}
  if(f==="0RE"||f==="1LB"){if(f==="1LB"&&t===1){pop();delta=3;a=2;cost+=9;break}delta=-1;v(1);a=2;cost+=f==="0RE"?5:7;break}
  if(f==="1LA"){v(1,2);cost+=4;if(t===1){pop();continue}delta=-2;a=1;break}
  if(f==="1RA"){delta=-1;pre.push(0)}
  if(f!=="1RA"&&f!=="0RA")throw Error("variant");
  v(1);a=1;cost+=4;break;
 }
 let O=[],pending=0;
 const even=vl%2===0;
 if(even){pushRun(O,2);pushRun(O,0);cost+=18}else cost+=6;
 function pair(b,c){if(b===1){pushRun(O,c+2);cost+=c+5}else{pushRun(O,2);pushRun(O,c);cost+=c+14}}
 for(let j=0;j<V.length;j++){
  const [s,nn]=V[j];let n=nn-(even&&j===0?1:0);
  if(pending&&n){pair(pending,s);pending=0;n--}
  let pairs=Math.floor(n/2);if(pairs){if(s===1){pushRun(O,3,pairs);cost+=6*pairs}else{pushRun(O,2,2*pairs);cost+=16*pairs}n%=2}
  if(n)pending=s;
 }
 if(!pending)throw Error("decoder parity");
 if(pending===1){pushRun(O,a+1);cost+=a+4}else{pushRun(O,2);pushRun(O,a-1);cost+=a+13}
 for(const s of pre)pushRun(O,s);
 if(delta&&peek()!==undefined)pushRun(O,pop()+delta);
 if(i<G.length){pushRun(O,G[i][0],rem);for(let j=i+1;j<G.length;j++)pushRun(O,...G[j])}
 if(!Number.isSafeInteger(cost)||!Number.isSafeInteger(vl))throw Error("step overflow");
 return {G:O,cost,gate,gates};
}

function reference(f,G){
 let i=0,V=[1],a,pre=[],delta=0,gate=null,cost=0;
 while(true){let g=G[i++],t=G[i];if(g===3){V.push(1,1);cost+=4;continue}if(g===2){let k=0;while(G[i]===1){i++;k++}t=G[i];V.push(...Array(k).fill(1));if(t===0){i++;V.push(1,2);cost+=9+4*k;if(G[i]===0){i++;continue}delta=-1;a=1;break}V.push(1,1,1);cost+=8+4*k;if(t===2){i++;continue}delta=-3;a=1;break}if(g===0){a=2;cost+=3;break}if(g===undefined||g>=4){if(g!==undefined)pre.push(g-4);V.push(1,1);a=1;cost+=4;break}gate=t===undefined?-1:t;if(t===0)return {G:null,cost:cost+3,gate,gates};gates[gate]=(gates[gate]||0)+1;if(f==="0RB"){delta=1;a=2;cost+=7;break}if(f==="0RE"||f==="1LB"){if(f==="1LB"&&t===1){i++;delta=3;a=2;cost+=9;break}delta=-1;V.push(1);a=2;cost+=f==="0RE"?5:7;break}if(f==="1LA"){V.push(1,1);cost+=4;if(t===1){i++;continue}delta=-2;a=1;break}if(f==="1RA"){delta=-1;pre=[0]}V.push(1);a=1;cost+=4;break}
 let out=[],j=0;if(V.length%2===0){out=[2,0];j=1;cost+=18}else cost+=6;for(;j+1<V.length;j+=2){let b=V[j],c=V[j+1];if(b===1){out.push(c+2);cost+=c+5}else{out.push(2,c);cost+=c+14}}if(V[j]===1){out.push(a+1);cost+=a+4}else{out.push(2,a-1);cost+=a+13}let tail=G.slice(i);if(tail.length)tail[0]+=delta;return {G:out.concat(pre,tail),cost,gate,gates};
}

module.exports={pushRun,pack,unpack,sectionRLE,reference};
