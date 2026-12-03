const T="1RB1LB1RC0LF0RD1RA0RE0LE1LC---0RB1LF".match(/.../g), enc=d=>[...d].map(x=>(+x).toString(2).padStart(3,"0").split("").reverse().join("")).join(""),norm=w=>w.replace(/0+$/,"");
const assert=(p,msg)=>{if(!p)throw Error(msg)};
function prim(a,h,s){let b=+a.has(h),m=T[s*2+b];assert(m!=="---","E1");if(m[0]==="1")a.add(h);else a.delete(h);return [h+(m[1]==="R"?1:-1),m.charCodeAt(2)-65]}
function run(w){let a=new Set([-2,-1]),h=0,s=0,bs=enc(w);for(let i=0;i<bs.length;i++)if(bs[i]==="1")a.add(i);for(let i=1;i<2000;i++){[h,s]=prim(a,h,s);if(s===0&&h===0){assert(a.has(-1)&&a.has(-2)&&[...a].every(x=>x>=-2),"marker");let v="";for(let j=0;j<=Math.max(0,...a);j+=3)v+=(+a.has(j)+2*+a.has(j+1)+4*+a.has(j+2));return [norm(v),i]}}throw Error("timeout")}
function macro(w){let k=w.match(/^4*/)[0].length,p="7".repeat(k),x=+(w[k]||0),y=+(w[k+1]||0),tail=w.slice(k+2),z,c;if(x===0){assert(y!==2&&y!==6,"unsafe "+w);z=p+"5"+(y%2?y-1:y)+tail;c=6*k+(y%2?16:22)}else if(x%2&&k>0){z="7".repeat(k-1)+"3"+w.slice(k);c=6*k+8}else {z=p+(x-1)+w.slice(k+1);c=x%2?16:6*k+10}return [norm(z),c]}
const good=w=>{w=norm(w);return [...w].every((x,i)=>i===0||!"026".includes(x)||"45".includes(w[i-1]))};
let a=new Set(),h=0,s=0,qs=[];for(let i=0;i<28;i++){qs.push("ABCDEF"[s]+Number(a.has(h)));[h,s]=prim(a,h,s)}assert(h===2&&s===0&&a.size===2&&a.has(0)&&a.has(1),"entry");
let tails=[""];for(let i=0;i<2;i++)tails=tails.concat(tails.filter(w=>w.length===i).flatMap(w=>[..."01234567"].map(d=>w+d)));
let count=0;for(let k=0;k<=6;k++)for(let x of "0123567")for(let y of "01234567")for(let tail of tails){if(x==="0"&&"26".includes(y))continue;let w="4".repeat(k)+x+y+tail;assert(JSON.stringify(run(w))===JSON.stringify(macro(w)),"macro "+w);count++}
let words=0;function all(w,k){if(good(w)){let z=macro(norm(w))[0];assert(good(z),"closure "+w+" -> "+z);words++}if(k)for(let d of "01234567")all(w+d,k-1)}all("",5);
let w="",t=28,targets=[];for(let i=0;i<=200000;i++){if(/^4+$/.test(w)&&targets.length<w.length){let n=w.length;assert(t===28+15*(5**n-1)/2+8*n,"clock");assert(i===(5**n-1)/2,"return count");targets.push([i,w,t])}let [u,c]=macro(w);w=u;t+=c}
console.log(JSON.stringify({qs,count,words,targets},null,2));
