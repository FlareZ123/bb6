// Candidate discovery only; acceptance requires Agent46AutoPump.check in Lean.
function push(w,s){if(!s)return w.slice();return typeof w[0]==="string"?[s+w[0],...w.slice(1)]:[s,...w]}
function pop(w){if(!w.length)return ["0",[]];if(typeof w[0]!=="string")return null;let s=w[0];return [s[0],s.length===1?w.slice(1):[s.slice(1),...w.slice(1)]]}
function pref(w){return typeof w[0]==="string"?w[0]:""}
function drop(w,n){let s=pref(w);if(n>s.length)throw Error("bad cut");if(!n)return w.slice();return s.length===n?w.slice(1):[s.slice(n),...w.slice(1)]}
function norm(w,pre=""){if(!w.length)return pre?[pre]:[];if(typeof w[0]==="string")return norm(w.slice(1),pre+w[0]);let b=w[0].g,m="";while(pre&&b&&pre.at(-1)===b.at(-1)){let c=pre.at(-1);pre=pre.slice(0,-1);b=c+b.slice(0,-1);m=c+m}return [...(pre?[pre]:[]),{g:b},...norm(w.slice(1),m)]}
function grow(w){let a=[];for(let x of w){if(typeof x==="string")a.push(x);else a.push(x.g,x)}return norm(a)}
function evalw(w,n){return w.map(x=>typeof x==="string"?x:x.g.repeat(n)).join("")}
function same(a,b){return a.q===b.q&&JSON.stringify(norm(a.l))===JSON.stringify(norm(b.l))&&JSON.stringify(norm(a.r))===JSON.stringify(norm(b.r))}
function key(a){return JSON.stringify([a.q,a.l,a.r])}
function step(p,z){let a=pop(z.l);if(!a)return null;let c=p[z.q*2+Number(a[0])];if(c<2)return null;let u=c-2,q=u%6,w=u>=12?"1":"0",d=u%12>=6;if(d){let b=pop(z.r);if(!b)return null;return {q,l:push(a[1],b[0]+w),r:b[1]}}return {q,l:a[1],r:push(z.r,w)}}
function local(p,q,lp,rp,I,side,limit=160){let l=lp+(side==="L"?I:""),r=rp+(side==="R"?I:"");let seen=new Set;
 for(let k=1;k<=limit;k++){if(!l.length)return null;let c=p[q*2+Number(l[0])];if(c<2)return null;let u=c-2,w=u>=12?"1":"0",d=u%12>=6,orig=q;q=u%6;
 if(d){if(!r.length)return null;l=r[0]+w+l.slice(1);r=r.slice(1)}else{l=l.slice(1);r=w+r}
 // caller adds initial q check outside this function through stored parameter
 if(q===localQ&&side==="L"&&l===lp&&r.startsWith(rp)&&r.length===rp.length+I.length)return [k,r.slice(rp.length)];
 if(q===localQ&&side==="R"&&r===rp&&l.startsWith(lp)&&l.length===lp.length+I.length)return [k,l.slice(lp.length)];
 let key=q+"/"+l+"/"+r;if(seen.has(key))return null;seen.add(key);
 }return null;
}
let localQ=0;
function prove(p,start,{maxOps=500,maxFixed=1500,order=0}={}){let target={q:start.q,l:grow(start.l),r:grow(start.r)},z=start,seen=new Set,ops=[],fixed=0,coef=0,st=0;
 function flush(){if(st){ops.push(st);st=0}}
 for(let i=0;i<maxOps;i++){
  if(same(z,target)&&fixed>0){flush();return [ops,fixed,coef]}
  let k=key(z);if(seen.has(k))return null;seen.add(k);let advanced=false;
  let sides=order&1?["R","L"]:["L","R"];
  for(let side of sides){let src=side==="L"?z.l:z.r,dst=side==="L"?z.r:z.l,sp=pref(src),j=sp?1:0;if(!src[j]||typeof src[j]==="string")continue;let I=src[j].g,sTail=src.slice(j+1),dp=pref(dst);
   let cuts=Array.from({length:Math.min(dp.length,24)+1},(_,j)=>j);if(order&2)cuts.reverse();
   for(let cut of cuts){let dPre=dp.slice(0,cut),dTail=drop(dst,cut),lp=side==="L"?sp:dPre,rp=side==="L"?dPre:sp;localQ=z.q;let hit=local(p,z.q,lp,rp,I,side);if(!hit)continue;let [cost,O]=hit;
    flush();ops.push([side,sp,dPre,I,O,sTail,dTail,cost]);coef+=cost;
    let newSrc=push(sTail,sp),newDst=[...(dPre?[dPre]:[]),{g:O},...dTail];z={q:z.q,l:side==="L"?newSrc:newDst,r:side==="L"?newDst:newSrc};advanced=true;break}
   if(advanced)break;
  }
  if(advanced)continue;
  z=step(p,z);if(!z)return null;fixed++;st++;if(fixed>maxFixed)return null;
 }return null
}
function events(p,cap=5000){let q=0,l="",r="",h=0,lo=0,hi=0,a=[];for(let t=0;t<=cap;t++){if(h<lo||h>hi){lo=Math.min(h,lo);hi=Math.max(h,hi);if(!l||!r)a.push({t,q,l,r,h})}let c=p[q*2+Number(l[0]??0)];if(c<2)break;let u=c-2,w=u>=12?"1":"0",d=u%12>=6;q=u%6;if(d){l=(r[0]??"0")+w+l.slice(1);r=r.slice(1);h++}else{l=l.slice(1);r=w+r;h--}}return a}
export function candidate(p,cap=5000){let a=events(p,cap);let tries=0;
 for(let i=0;i<Math.min(a.length,100);i++){let x=a[i];for(let j=i+1;j<Math.min(i+25,a.length);j++){let y=a[j];if(x.q!==y.q||(!x.l)!==(!y.l)||(!x.r)!==(!y.r))continue;
  let side=x.l?"L":"R",u=side==="L"?x.l:x.r,v=side==="L"?y.l:y.r,d=v.length-u.length;if(d<=0||d>40)continue;
  for(let k=0;k<=u.length;k++){if(v.slice(0,k)!==u.slice(0,k)||v.slice(k+d)!==u.slice(k))continue;let block=v.slice(k,k+d),pred=u.slice(0,k)+block+block+u.slice(k);if(!a.slice(j+1,j+26).some(z=>z.q===x.q&&((side==="L"&&z.l===pred&&!z.r)||(side==="R"&&z.r===pred&&!z.l))))continue;
   let w=[...(k?[u.slice(0,k)]:[]),{g:block},...(u.slice(k)?[u.slice(k)]:[])],start={q:x.q,l:side==="L"?w:[],r:side==="L"?[]:w};for(let order=0;order<4;order++){tries++;let hit=prove(p,start,{order});if(hit){let [ops,b,a]=hit;return [x.t,x.q,start.l,start.r,ops,b,a]}}if(tries>800)return null;
  }
 }}return null
}
