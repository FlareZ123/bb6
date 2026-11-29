"use strict";
// Targeted checks of the paper formulas in MARKED_ZERO.md. Not a proof of rooted safety.
function main(){
 const assert=(p,m)=>{if(!p)throw Error(m)};
 const ones=k=>Array(k).fill(1);
 const pat=l=>{const [a,b,c,d,e]=Array.from({length:5},(_,i)=>l[i]??0);return a===1&&(b===2||b===1&&(c===2||c===1&&(d===2||d===1&&(e===2||e===0))||c===0&&d===1&&e===2))};
 function step(s){const{l,g,r}=s;const a=l[0]??0,b=l[1]??0,L=l.slice(1);
 if(g===0||g===3){const rr=r.length?[r[0]+3,...r.slice(1)]:[3];return{l:l.slice(2),g:b+(a?1:2),r:a?[a,...rr]:rr}}
 if(g===2){const[n,...R]=r;if(!n)throw Error("undefined");return{l:[a+n,...L],g:R.length?3:0,r:R}}
 if(g===1){const[n,...R]=r;if(!n)throw Error("undefined");if(n%2===0)return{l:[0,0,...ones(n/2-1),a+1,...L],g:R.length?1:0,r:R};const k=(n-1)/2;if(!R.length)return{l:[1,0,...ones(k),a+1,...L],g:0,r:[]};const[m,...RR]=R;if(!m)throw Error("undefined");return{l:[m-1,...ones(k),a+1,...L],g:RR.length?3:0,r:RR}}
 throw Error("undefined gap "+g)}
 function mark(s){if(s.g===0||s.g===3){if(s.l.length===0)return"erased";if(s.l.length===1)return s.l[0]>0?"exposed":"erased"}else if(s.l.length===0)return"erased";return step(s)}
 function fate(r,target=null){let s={l:[0],g:1,r};for(let i=0;i<100000;i++){if(target&&JSON.stringify(s)===JSON.stringify(target))return{event:"reduced",steps:i,last:s};const n=mark(s);if(typeof n==="string")return{event:n,steps:i+1,last:s};s=n}return{event:"unknown"}}
 let birthCases=0;for(let z=0;z<3**5;z++){let q=z,L=[];for(let i=0;i<5;i++){L.push(q%3);q=Math.floor(q/3)}
 for(let a=0;a<=1;a++){if(a===0&&L[0]!==0)continue;for(let k=0;k<=20;k++){let pred=a===1?k>=1&&k<=4:k===3||k===1&&L[1]===1&&L[2]===2;assert(pat([...ones(k),a+1,...L])===pred,"birth "+JSON.stringify({a,k,L}));birthCases++}}}
 let oddCases=0;for(let m=3;m<=303;m+=2){for(let p=3;p<=21;p++){for(const tail of [[],[3]]){let r=[m,p,...tail];assert(fate(r).event===(m%4===3?"exposed":"erased"),"odd inner "+r);oddCases++}}if(m%3===0){assert(fate([m]).event===(m%4===3?"exposed":"erased"),"odd terminal "+m);oddCases++}}
 let twoCases=0, stats={};for(let m=3;m<=303;m+=6){for(let h=1;h<=40;h++){const pred=m%4===1?h%2===0:m%8===3?h%2===((m+1)/4-1)/2%2:m%16===15?h%2===1:null;const t=(m+1)/8,C=(3*t+1)/2;const target=m%16===7?{l:[...ones(t-1),2,...ones(h-1)],g:1,r:[C,4+3*C,6]}:null;const result=fate([2*h,m],target);assert(result.event===(target?"reduced":pred?"exposed":"erased"),"two runs "+JSON.stringify({m,h,result,target}));twoCases++;const key=m%16+":"+result.event;stats[key]=(stats[key]||0)+1}}
 let s={l:[1],g:0,r:[]}, births=[];for(let i=0;i<160;i++){if(s.g===1){const a=s.l[0]??0,n=s.r[0];if(n%2===0||s.r.length===1){const k=n%2?(n-1)/2:n/2-1;const W=[...ones(k),a+1,...s.l.slice(1)];if(pat(W)){const residual=s.r.slice(1);births.push({input:i,left:s.l.slice(0,8),right:s.r.slice(),suffix:W.slice(0,8),fate:n%2?"exposed":fate(residual)});}}}s=step(s);while(s.l.length&&s.l.at(-1)===0)s.l.pop()}
 assert(births.length===2&&births[0].input===44&&births[1].input===135&&births.every(b=>b.fate.event==="erased"&&b.fate.steps===14),"blank births "+JSON.stringify(births));
 return{birthCases,oddCases,twoCases,stats,births}
}
console.log(JSON.stringify(main(),null,2));
