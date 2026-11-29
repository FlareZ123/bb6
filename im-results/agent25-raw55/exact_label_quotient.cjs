"use strict";
// Discovery only: validity is checked independently by FastBiDFA.
function saturate(table,d,cap=30000){
    const tr=table.replaceAll("_","").match(/.../g).map(v=>v==="---"?null:[+v[0],+(v[1]==="R"),v.charCodeAt(2)-65]);
    const L=d[0].length/2,R=d[1].length/2;
    const edges=[L,R].map(n=>Array.from({length:n},()=>[])),wait=[L,R].map(n=>Array.from({length:n},()=>[]));
    const obs=[L,R].map(n=>new Int32Array(2*n).fill(-1)),seen=new Set(),S=[];
    let fail=false,ec=0;
    function add(s,l,r){const id=(s*L+l)*R+r;if(seen.has(id))return;seen.add(id);S.push([s,l,r]);if(!tr[s]||S.length>cap)fail=true;}
    function pop(t,b,src){const [s,l,r]=t,[w,side,q]=tr[s];if(side)add(2*q+b,d[0][2*l+w],src);else add(2*q+b,src,d[1][2*r+w]);}
    function edge(side,old,b,dest){const key=2*old+b;if(obs[side][key]>=0)return;obs[side][key]=dest;edges[side][dest].push([b,old]);ec++;for(const t of wait[side][dest]){pop(t,b,old);if(fail)return;}}
    edge(0,0,0,0);edge(1,0,0,0);add(0,0,0);
    for(let i=0;i<S.length&&!fail;i++){const t=S[i],[s,l,r]=t,[w,side]=tr[s],other=1-side,old=side?l:r,x=side?r:l;edge(other,old,w,d[other][2*old+w]);if(fail)break;wait[side][x].push(t);for(const [b,src] of edges[side][x]){pop(t,b,src);if(fail)break;}}
    if(fail)throw Error("quotient saturation failed");
    return {S,obs,ec};
}
function quotient(d,w,side){
    const old=w.obs[side],n=old.length/2,otherN=d[1-side].length/2;
    const labels=Array.from({length:n},()=>[]);
    for(const [s,l,r] of w.S){const a=side?r:l,b=side?l:r;labels[a].push(s*otherN+b);}
    for(const v of labels)v.sort((a,b)=>a-b);
    function refine(key){const groups=new Map(),next=new Int32Array(n);for(let i=0;i<n;i++){const v=key(i);if(!groups.has(v))groups.set(v,groups.size);next[i]=groups.get(v);}return next;}
    let part=refine(i=>labels[i].join(","));
    for(;;){const next=refine(i=>[part[i],old[2*i]<0?-1:part[old[2*i]],old[2*i+1]<0?-1:part[old[2*i+1]]].join(","));if(next.every((v,i)=>v===part[i]))break;part=next;}
    // Ascending representative order preserves the blank summary 0.
    const k=1+Math.max(...part),z=Array(k*2).fill(0);
    for(let i=0;i<n;i++)for(let b=0;b<2;b++)if(old[2*i+b]>=0)z[2*part[i]+b]=part[old[2*i+b]];
    const ds=d.slice();ds[side]=z;return ds;
}
function compress(table,dfa,expected){
    const cap=Math.max(30000,expected[0]);
    let d=dfa,w=saturate(table,d,cap);
    if(w.S.length!==expected[0]||w.ec!==expected[1])throw Error("original saturation mismatch");
    for(;;){let changed=false;for(let side=0;side<2;side++){const ds=quotient(d,w,side);if(ds[side].length>=d[side].length)continue;w=saturate(table,ds,cap);d=ds;changed=true;}if(!changed)break;}
    return {dfa:d,states:w.S.length,edges:w.ec};
}
module.exports={compress};
