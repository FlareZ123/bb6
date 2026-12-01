// Candidate k-local run-list grammar for the exact macro model.
// All arrays are nearest-first at the head; full tape stacks are stored reversed.
// This is an independent discovery tool, not a proof unless check reports closed.
const BASE=100;
function step(s,l,r) {
  const x=r[0]||0,g=x?Math.floor(x/BASE):Infinity,m=x%BASE;
  const inc=d=>{if(l[0])l[0]+=d;else l.unshift(d)};
  const gap=d=>{if(r[0])r[0]+=BASE*d};
  const pop=a=>a[0]?a.shift():0;
  if(s===0){
    if(g===0){r.shift();if(m>=2){if(m>2)r.unshift(m-2);l.unshift(1)}else{gap(-1);inc(2)}}
    else if(g===1){r.shift();let k=pop(l);if(m>1)r.unshift(k*BASE+m-1);else gap(k);s=1}
    else if(g===2||g===3){if(g===3&&m===1)return -1;r.shift();if(m>1)r.unshift(m-1);inc(g+1)}
    else {gap(-4);inc(1);s=1}
  }else{
    if(!l[0]){l.unshift(1,2);s=0}
    else {let a=l.shift();if(a===1){inc(3);l.unshift(1);s=0}
      else {let b=(a-2)*BASE+3;if(r[0]&&r[0]<BASE)b+=r.shift();r.unshift(b)}}
  }
  return s;
}
function train(k,n){
  const grams=[new Map(),new Map()],heads=new Map();
  let L=[],R=[],s=0;
  const take=a=>Array.from({length:k+2},(_,i)=>a[a.length-1-i]||0);
  function collect(a,d){for(let j=0;j<=2;j++){let v=a.slice(j,j+k);let z=v.slice(0,-1).join(",");let t=grams[d].get(z);if(!t)grams[d].set(z,t=new Set());t.add(v.at(-1))}}
  for(let i=0;i<n;i++){
    let l=take(L),r=take(R);collect(l,0);collect(r,1);
    let lh=l.slice(0,k),rh=r.slice(0,k);let key=s+"|"+lh.join(",")+"|"+rh.join(",");
    if(!heads.has(key))heads.set(key,[s,lh,rh]);
    const inc=d=>{if(L.length)L[L.length-1]+=d;else L.push(d)};
    const gap=d=>{if(R.length)R[R.length-1]+=BASE*d};
    let x=R.at(-1)||0,g=x?Math.floor(x/BASE):Infinity,m=x%BASE;
    if(s===0){
      if(g===0){R.pop();if(m>=2){if(m>2)R.push(m-2);L.push(1)}else{gap(-1);inc(2)}}
      else if(g===1){R.pop();let a=L.pop()||0;if(m>1)R.push(a*BASE+m-1);else gap(a);s=1}
      else if(g===2||g===3){if(g===3&&m===1)throw Error("actual query");R.pop();if(m>1)R.push(m-1);inc(g+1)}
      else {gap(-4);inc(1);s=1}
    }else{
      if(!L.length){L.push(2,1);s=0}else{let a=L.pop();if(a===1){inc(3);L.push(1);s=0}else{let b=(a-2)*BASE+3;if(R.length&&R.at(-1)<BASE)b+=R.pop();R.push(b)}}
    }
  }
  return {grams,heads};
}
function closure(k,n,cap=1000000,expand=false){
  const {grams,heads}=train(k,n);
  const known=(d,v)=>grams[d].get(v.slice(0,-1).join(","))?.has(v.at(-1));
  let initial=heads.size,checks=0,miss=0,missingGram=0,unsafe=0,examples=[],rounds=0;
  const next=(d,a)=>grams[d].get(a.slice(1).join(","))||[];
  const todo=[...heads.values()];
  for(let i=0;i<todo.length;i++){
    let [s,l,r]=todo[i];
    for(let a of next(0,l))for(let b of next(1,r)){
      let x=[...l,a],y=[...r,b],t=step(s,x,y);checks++;
      if(t<0){unsafe++;if(examples.length<4)examples.push({kind:"unsafe",s,l,r});continue}
      const u=x.slice(0,k),v=y.slice(0,k),key=t+"|"+u.join(",")+"|"+v.join(",");
      if(!heads.has(key)){miss++;if(examples.length<4)examples.push({kind:"head",s,l,r,a,b,out:[t,u,v]});
        if(expand){heads.set(key,[t,u,v]);todo.push([t,u,v])}}
      for(let d=0;d<2;d++){let w=d?y:x;for(let j=0;j+k<=w.length&&j<2;j++){let f=w.slice(j,j+k);if(!known(d,f)){missingGram++;if(examples.length<4)examples.push({kind:"gram",d,f,s,l,r});
         if(expand){let z=f.slice(0,-1).join(",");let t=grams[d].get(z);if(!t)grams[d].set(z,t=new Set());t.add(f.at(-1))}}}}
      if(checks>=cap)return {k,n,initial,heads:heads.size,checks,miss,missingGram,unsafe,examples,capped:true};
    }
  }
  return {k,n,initial,heads:heads.size,grams:grams.map(g=>[...g.values()].reduce((a,b)=>a+b.size,0)),checks,miss,missingGram,unsafe,examples,closed:!miss&&!missingGram&&!unsafe};
}
module.exports={step,train,closure};
