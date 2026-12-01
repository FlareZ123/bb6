"use strict";
function nd(w){
 let y=w[0]===0?20:21,mode=w[0],buf=[mode?y:y-1],j=1,phase,out,hit=-1;
 while(true){let g=j>=w.length?null:w[j],x=w[j+1];
 if(g===null||g>=4){let base=mode?5:6;out=g===null?[base]:g===4?[base+x,...w.slice(j+2)]:[base,g-4,x,...w.slice(j+2)];phase=mode?1:0;if(!mode)buf[buf.length-1]++;break}
 if(mode&&g===1){if(x<2)return null;out=[3,1,x-1,...w.slice(j+2)];phase=0;hit=j;break}
 let need=mode?(g===2?4:2):(g===1?3:g===2?4:2);if(x<need)return null;
 let odd=(x-need)%2,base=mode?(g===2?5:4):(g===1?4:g===2?3:2);
 if(!mode&&g!==1)buf.push(2);buf.push(base+x-need-odd);mode=1-odd;j+=2}
 for(let k=buf.length-1;k>=0;k--){let n=buf[k];if(!phase)out[0]+=n;else if(n===2)out[0]+=4;else{out[0]++;out=[3,n-2,...out]}phase=1-phase}
 return {hit,scan:j,vs:out[0]===3?[[0,1,...out.slice(2)],[0,3,...out.slice(2)]]:[[out[0]%2,...out.slice(1)]]}
}
const path="1101110001101000100110110001000000011011000110000000100000000000000011010001101100011000000001000100000000000000000000010000000000000000000000000000000000000000000110110001100000000110000000000000000001010000000000000000000000000000000000000011011000110000000010000000000000000001101000010010000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001";
let w=[0,1,14];for(let i=0;i<path.length;i++){let a=nd(w);if(!a||!a.vs[+path[i]])throw Error("invalid path at "+i);w=a.vs[+path[i]]}let a=nd(w);if(a.hit<5)throw Error("not a deep F1");console.log(JSON.stringify({sections:path.length,w,hit:a.hit,outputs:a.vs},null,2));
module.exports={nd,path};
