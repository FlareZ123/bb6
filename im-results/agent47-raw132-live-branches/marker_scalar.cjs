"use strict";
// Independent bounded checks of the scalar formulas and exact pump.
function extendedChecks(){
 const ones=k=>Array(k).fill(1);
 function step(s){const{l,g,r}=s,a=l[0]??0,b=l[1]??0,L=l.slice(1);if(g===0||g===3){const rr=r.length?[r[0]+3,...r.slice(1)]:[3];return[{l:l.slice(2),g:b+(a?1:2),r:a?[a,...rr]:rr},8+a+b]}if(g===2){const[n,...R]=r;return[{l:[a+n,...L],g:R.length?3:0,r:R},5*n]}if(g===1){const[n,...R]=r;if(n%2===0){const k=n/2-1;return[{l:[0,0,...ones(k),a+1,...L],g:R.length?1:0,r:R},6*k+5]}const k=(n-1)/2;if(!R.length)return[{l:[1,0,...ones(k),a+1,...L],g:0,r:[]},6*k+4];const[m,...RR]=R;return[{l:[m-1,...ones(k),a+1,...L],g:RR.length?3:0,r:RR},6*k+6+5*(m-1)]}throw Error("gap "+g)}
 function mark(s){if(s.g===0||s.g===3){if(s.l.length===0)return"erased";if(s.l.length===1)return s.l[0]>0?"exposed":"erased"}else if(s.l.length===0)return"erased";return step(s)[0]}
 function fate(s){for(let i=0;i<100000;i++){const n=mark(s);if(typeof n==="string")return{event:n,steps:i+1};s=n}return{event:"unknown"}}
 const verdict=b=>b?"exposed":"erased";
 function scalar(C,d,e,p){const trace=[];for(let i=0;i<100;i++){trace.push([C,d,e,p]);if(C%2)return{event:verdict((p+(C-1)/2)%2===0),trace};const s=C/2,H=3*s+d/2,q=(p+s-1)%2;if(H%2)return{event:verdict(q===0),trace};if(C===6&&d===6&&e===6)return{event:"pump",trace};[C,d,e,p]=[H/2,e===3?4:6,6,q]}throw Error("scalar loop")}
 function twos(h,m){if(m%2){if(m%4===1)return{event:verdict(h%2===0)};if(m%8===3)return{event:verdict(h%2===((m+1)/4-1)/2%2)};if(m%16===15)return{event:verdict(h%2===1)};const t=(m+1)/8;return scalar((3*t+1)/2,4,6,(t+h-1)%2)}
 const j=m/2;if(j%2===0)return{event:verdict(h%2===0)};const A=(j+7)/2;if(A%2)return{event:verdict(h%2===(A-1)/2%2)};const t=A/2;if(t%2)return{event:verdict(h%2===0)};return scalar((3*t-4)/2,2,3,(t+h-1)%2)}
 let single=0;for(let h=3;h<=600;h+=3){const b=fate({l:[0],g:1,r:[2*h]});if(b.event!==verdict(h%2===1))throw Error("single "+h);single++}
 let checks=0,maxDepth=0,stats={};for(let m=3;m<=1200;m+=3)for(let h=1;h<=12;h++){const a=twos(h,m),b=fate({l:[0],g:1,r:[2*h,m]});if(a.event!==b.event)throw Error(JSON.stringify({m,h,a,b}));checks++;maxDepth=Math.max(maxDepth,a.trace?.length||0);stats[a.event]=(stats[a.event]||0)+1}
 let baseChecks=0;for(let C=4;C<=100;C++)for(const[d,e]of[[2,3],[4,6],[6,6]])for(const P of[[1],[1,1],[1,2],[1,2,2],[1,1,2,1]]){const a=scalar(C,d,e,P.length%2);if(a.event==="pump")continue;const b=fate({l:P,g:1,r:[C,3*C+d,e]});if(a.event!==b.event)throw Error(JSON.stringify({C,d,e,P,a,b}));baseChecks++}
 let pump=[];for(const L of [[],[0],[2,1],[7,0,3],[1,1,2]]){let s={l:[1,...L],g:1,r:[6,24,6]},costs=[];for(let i=0;i<23;i++){let n,c;[n,c]=step(s);s=n;costs.push(c)}const cost=costs.reduce((a,b)=>a+b,0),expected={l:[1,1,2,...L],g:1,r:[6,24,6]};if(cost!==421||JSON.stringify(s)!==JSON.stringify(expected))throw Error("pump "+JSON.stringify({L,s,cost}));pump.push({L,cost,costs})}
 return{single,checks,maxDepth,stats,baseChecks,pump}
}
console.log(JSON.stringify(extendedChecks(),null,2));
