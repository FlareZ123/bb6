"use strict";
// Four-gram structural potential. Weights are a zlib-compressed 8^4 array of
// uint16 little-endian nonnegative corrections to scale*[last symbol is non-3].
// Index is the four-symbol word interpreted in base 8. No solver at verification.
const DATA={
  "0LC": {
    "scale": 160,
    "A": 960,
    "cap": 160,
    "payload": "eNrtWFtoXEUY/s7m0tw3teama73UmI1rGkITEmMS2yR1e1t6iWmJhloMiLbaNDSRiGBaE4MEfFBCKwtCXqytVC0UUUERpA+FvrQU2j4V3ypISyHPBb8zZ3Z2ztmzm7ObBUs53zBn5585s/OfOf83//8fwA1LeA4vy3YMQcolUqrG6+J3EeOypz1ldhHeRSNyRTHr3ZT1e9AgpDF8hyGWO/hLjAGVor9SzQ/keX3IdZzPfzrN/HLWBdTmvHoFNqDUCONV1/XH8Ib47Tb+Vn29OINpnBTtx7l+Z1brF8iq43PVesIxEsNWaSGHtN526h3U5GAWT5x5/bXiuhdrpBzl/scQZxnX7v8BpXhMk0fhwyvWYBhnHX3DWjtgk2PcaRPb8bx2T6lj/lOr1OkOQtjkyv9a2n8xSxxTcny1/B9y4f89G/8Hscw6qPj/KUuS/7M4Th1nlc11oxW/kSWteeF/1BP/C4wE/0Ocb/K/zuNqZS69rfiFNan/ARxhfUm0X8B6fIZb+IjPaeJplhbuxjuSj0VCh72eLaBCnBV2/tfzfdezWCdLGcvhFP5/q/G/HFepXYeSDcxwD32sjM2sI5IDln3vFDLQJOWY4IObJ7LQiBphgYm7TPuDtA0vmHHI0RT+76PFmfwPa/xfcvB/Wx79v4l/1PoWC36y+X87/9/HQXTxutX2VOV58v8r8b9a7FBI8d9i1Nse+e+OanzNWq3kCHWJyHYddtFCzuMr7nECVXwXUexRsnlP/ar2P+n/XxTXZKxRy90J4T1Moi8t/4FjjIN8eIPF/0Eb/5f5PnX+d6q7F/Cl+L0mzwmL/8n5Fv8H8sj/DjMbMQ7ie+WNb7AYxr9K/19pjSO0OUv/fpbLZECvx1jf1H4Zf3KOxWYr/t8i/b/J/4kU/scz8N/0gHMaezLjNdwUmt7kP1jYRe973wga14UUX4H/Uc6eo74J/XvpMQ/hIhnb7GH1D1HI+9tEDtcuudxn43+Iz1PEMzWgoqViVZLvf8Rx/kc8v/+jLvF/FU6xVklfXsjrCZXP9HD/+7T431y3AbfpcQZ8/581zNO1xhb/F4o86rw4xZORfViND2CHPAeiGfK9Ns8aFLr2XlHrm+jHJcELd/4Db2mxuqXvPJ7Jah8+4D/0a/If6p8CjDyLsFuNlPE8GiP7pxgF6x4z9Uz1ikHtmvD/o8bHtvx/KS3/u7CRujzABeYcJp7MKv8v1vLvAi0f1/P/Ake21Cy4Pyc1TvI/mBP/hzzl/xMq/t/PHRjFOZZPNLvz8//ckZn/NTbrzD//n30I+B+m71zEN6JtfdX42TbeTP+TPv5vEl8mmmwz9mSx+j7tmuD/sDHpMf5/hXs9Tf5fxO855P/pMK/F8tZXRTj8f4nD/yf4ly3/d6wQFVrfnQ9rY+u48ghjro1a3488l9dp8ps+rVeFMw+9hhF5MuUD7vH/WjW+zTeItN9/El+BHi0sq1ZcnP/ZokS1vjBaROrUEmgM6HGcDx8+fPzf+A+1UN40"
  },
  "0LE": {
    "scale": 198,
    "A": 990,
    "cap": 394,
    "payload": "eNrtWFtsFVUUXafIBYvFSkshLaG1Wlpa2yqSFmpbH6WFthaoAjVGLpTXB5QoDx/tbRCtD1ppUUKEJqjxVUjFaE3UD9APIz7SqA0x4qdREg36o4mBGF9r9px7mLnPacuHsXdPZs7sc+bOObPPXnuvfTNgSyOcUolj+M5oDQg4xuz7w3hX6xlyTdEtMAX1yOH7WjF2CZ8/2Wh9YfNXIZXHsGiTcRWWIw8rsWWMc0/X8w87+q523IfOb8lMtOFVo02Cj9d0j/Plh3x5A+33CH7ACmX3XMMzyYxXIF36P1ffmL4kfIrTGJD7xWhBHfbiPrzgcf6SEH22rD0de0SbB+UaXURLW3Ka67QllXu/CZ34zeiFWIileNLT7E1IC5t/OmevxZCj7yZzV467ObobH+MZ0zcLftyFP41+Bz1iCR5HQrxJLT4M66vDow4tM+y+DKtivFGNc0XR8d8g+Ku+7PhPduC/Jy7+c838ufxlMp7ABvSLno2NtGcb7uHpTW7W7RVynU8PL8NmjKDShf/bJC5Fwn/+uPCfE4L/dO7vHgf+geNEZAAd+J33V+IVXv/Gr/CrAT2+X32kvlR/qWMMUjvwD3yqWJWrBrWP61wfd/7dtBi4Z078V6GG/cH9L+WxnnYuFW0FHsY6fIGfcE6PF/J7H8JjKBK7FPC5HbT9Llf8iCaTJzjym3i+z7OdiL1VelqNXqH9rVGyeweWib6UWEgRPYiJIvrfcsc7rXyw0IWYWDISolfxOEif7McZR0YMECWVBv8NzI5no+A/E9cSgX4iKCB5OZ6kROiby3MQM8Wf9krPU47n3iQGTuINPX+KjgJWZhqbxMZ/X1z8F40L/5lh+b9OMmioVIuvgF6QythwJ607V8ePRmKvF6ewRdm5tx4P0Dt6XfEzurSG5X9LfLSCzaeuC8n/lgdkYCf9o9v0zOF6WqDUJf65hKvqTiR2TzIo+b8TC0QrRhce5BHMv8XceUu24xZpX8aPNsdVgwYt+Yy2nTxs9E/i9Ub65OzLhP/jgv/n2Vq5YFjwP0NFwz+YHfKwBmvZeuEZlrRhgSplxrLu35a+c/z+CzK2CydokXbHb9z4Hy//92O+es+ys/pD95zB9w7+3x8X/0H+b+N9CF9xNy/iax2/Yks/8d8krMU+gzmh3uT/YPzv1hWihf/pPAK6DrDiTwHj/UakyHw15OfbmaN78JnH/U9zsUubiU3hGy7oHbKyzb0m0pbjNZ4j5P9BzynmatvJwEoc+L/dI/4XT3DsF0v9F87/3fzb5qC25GGbtE/j9ZhvVqzKvK4gVCrI5y7NP4OoH5DWkhapOw4T3wGTK+x3nNR6M2deRp7YPAo7rOLTNl+fGsL/Z7EChiuW9QlvDPL/ahn3cT2HHP+HZGOawVMsmWfq/yJjeTf+getHXf93es7/KkL9n0MsZTr4/0vkcjvJqX8RbQP59im8hTlqk64Fs1SzWqv2q7Ik++kBsvOzOI8CD/GnMC7/z2K0t+J/lf6/oZxxvYi1/4ip/938f3T5v2aC4z8tyeKfbvyviYB/4AYTnVfqnNkTx6+melpBJC9d7cJ/LXf+iKzSkueI1VR8y98FotT/61iNWPnfW/3vk+shvveE6esU/vEB7HrSRrkT/104avBvR4YO1vsHdKRcTR/1c83+UfH/cs3/rfe/KPZPi8j/NxP/RURANP6fTWtUMAeX4H5Psz8bhn8ftkq7NSL+rfx/hNi7yBXZMh78g1aPhv/zUer/rpj1/+jwXzDB8Z+clKh/3Pz/Hc3/j5rRaQkDOWSRbrfFfCrrf/O9+3ge9PBcrvwHFC4/qyHB2IGkXrafJBwoIQlJyH9G/gXLAUo3"
  },
  "1LC": {
    "scale": 100,
    "A": 500,
    "cap": 109,
    "payload": "eNrtWFtvG1UQnt2z6/huJ7GDjd06NxyFtmlIJKCUcHlphHohoIqWAAJRUF9AqkA8AK8IxAu/AvGAxH/hB/Bj+M6c2eNzNhtn1w0SEM/RXmbPfWa+mTlL5JKS51XnnahKA1sf0Aa/XaFX+dmmckb/NhWhAMV9DzE64T6hhh27QdepjvsbdJtb63aBN1qIlu3Ut2lU4x2Ss0NFO3w34+urKbyuf46/vUQHTo9SasxGgd0/g6vu7D9E2cGosSORZf6qaRnz6y/f00+imxquz+gBPWS+xOvZwl3RbKREhma+lVRtopXnadX52uQerkbzUi/DGpSdP0C9lkhs5U+0wPrZo5GdKYAMZp3/olNAXdhPWsvdDJtI9F/nXsu0ea6r8LkrqW91yxv8t+hNB/9+26L4P7mSiNa9Mas8fyj42gL2V+kGve6gQctnkd8iRmpYwAY1/lsp/F+3+I9T+F8SuX9HP0r7CNcHdI/elvk1beb2faVTfeLA4VfsfhTLYggLqU8Zt/QU+J943UQ6Ae8qkXV5Kv4Dp8z9QB5qCL6GIu8mc13huyLDGmxQU8f2W3S8QzuFwFZuyb+TkQuEdI3vif7K1AcG+zxTE3VVuk+36C1Zr15n/9zwb/aj8b8m2Df4T+LPAo3pReQ+L9NrNlaaZ3sm/CvgTNG+xOvEz+r9Hzj479gx0/hXXP8Q3vAOcyVuOZb4GZ45ezUz/jctMpXVuhJ7iPHWgdWM+FuSFSXr1yWCLPz9nE4Djudlr72CTpOefa5p2r0EVAG/C/yvy+7Nt4m8g1zzzinRdhdXC9eqIFnRs7Cmgei8D20q+P8m5wQKtn+M1kNIvyf6XkB5Bfwu80aTSzn1r4BkZcuk/65nTx/RN/QYF9FdeJ09ep9+wArvcv0l+hrW/8SZrwj+lWQXT+gRiua3GOkHuK8xX+GcuyGRVc9yg16A19qnm858HfihNvMxt2lIPDrbDo/od7TaoPfoUMaP6Vf6k35DhkOiFb2CGmR6Mv4roPASyrf0BX3JvIn/Y+9MdTodoq9iLSvRdww9R2wTA+Z78BAh9F+R+q7E1khyxMDqO7AyjaClfOePJiSpxOom+h5xMfIeYwV1yCepH+L8E8LXHbF/NL5B22eVfYTpX8L8pZz2d7FpJNhvpfC67skmcN41QkxcHJ6LXLNbLnlcGShYEiToXO8mfNAmn8OJ85YgFf9DJ58uevYwdDnFx867jj/XILm1KWPEBea/753/I/T9lH7BiX5PfI6f//e987/2T2X430fwHw9mwH+Qsf7A0bmCXzMZWSBxNcn/tiX/NutrS76WfGnmln1vqlUoOZkqJ66X8LYDHzxy2lVScT+kOeXFn/avPc//6vxX8X895RXDm39LdUSO7HqfP2v2/cz+HY83+F8XfgPZ97H8f9P8Zc5Y/P758w9TFjmPmfAjQVLCx874+jSyjei4NmX/pQLzH7P/jWz/mD6mn+kT+JgJnlfseP1U/I+45kOc/t9lvsb8dsH9Z+mvIvjz6/vyftXqw5d3UfmvnmE/KyfqK3z+3+f/0ElNbWb7u+jo/2/IRaW48VP8307/zw4Rrb6iz1E0mezmYOrf0P+fBZRTsTNI1U/ymY6NtJ1zsRM1Yy/1j2JAnZoJZq/kECeS207Pyf/0RnDEwvyD/sL98b8MZ/P/JHOa00WmvwHFA007"
  }
};

const ext=require("./odd-rank-extended.js");
const zlib=require("node:zlib");
const non3=g=>g<6&&g!==3;
const pad=[6,6,6], end=[7,7,7], clamp=g=>Math.min(g,5);
const strip=(w,b)=>{if(b)return w;let i=0;while(w[i]===3)i++;return w.slice(i)};
function table(f){
  const T=DATA[f], bytes=zlib.inflateSync(Buffer.from(T.payload,"base64"));
  if(bytes.length!==8192)throw Error("bad table size");
  const W=(m,g)=>{const j=2*(((m[0]*8+m[1])*8+m[2])*8+g);
    return T.scale*Number(non3(g))+bytes[j]+256*bytes[j+1]};
  if(W([3,3,3],3)!==0)throw Error("3333 weight must vanish");
  return {...T,W};
}
function feed(T,m,w){
  let c=0;
  for(let g of w){c+=T.W(m,g);m=[m[1],m[2],g]}
  return [m,c];
}
function rank(f,G){
  const T=table(f),[m,c]=feed(T,pad,strip(G,false).map(clamp));
  return c+feed(T,m,end)[1];
}
function rankRLE(f,runs){
  const T=table(f);let m=pad,c=0n,b=false;
  for(let [g,n] of runs){
    g=clamp(g);n=BigInt(n);
    if(n<0n)throw Error("negative run");
    if(n===0n||(!b&&g===3))continue;b=true;
    for(let i=0;i<3&&n>0n;i++,n--){c+=BigInt(T.W(m,g));m=[m[1],m[2],g]}
    if(n>0n)c+=n*BigInt(T.W(m,g));
  }
  return c+BigInt(feed(T,m,end)[1]);
}
function graph(f,T){
  const s0=[[["A",1],1],pad,pad,false,false], states=[s0,null], ids=new Map([[JSON.stringify(s0),0]]), edges=[];
  function id(s){const k=JSON.stringify(s);if(!ids.has(k)){ids.set(k,states.length);states.push(s)}return ids.get(k)}
  for(let i=0;i<states.length;i++){
    const s=states[i];if(s===null)continue;const [t,im,om,ib,ob]=s;
    for(let [u,w] of ext.action(f,t,null)){
      if(u[0][0]!=="copy")continue;
      const [m,c]=feed(T,om,strip(w,ob).map(clamp));
      edges.push([i,1,feed(T,im,end)[1]-c-feed(T,m,end)[1]]);
    }
    for(let g=0;g<=12;g++){
      if(!ib&&g===3)continue;
      for(let [u,w] of ext.action(f,t,g)){
        w=strip(w,ob).map(clamp);
        const [p,a]=feed(T,im,[clamp(g)]),[q,b]=feed(T,om,w);
        edges.push([i,id([u,p,q,true,ob||w.length>0]),a-b]);
      }
    }
  }
  const co=new Set([1]), rev=Array.from({length:states.length},()=>[]);
  for(let [i,j] of edges)rev[j].push(i);
  const stack=[1];while(stack.length){for(let i of rev[stack.pop()])if(!co.has(i)){co.add(i);stack.push(i)}}
  return {states,co,edges:edges.filter(([i,j])=>co.has(i)&&co.has(j))};
}
// Exact shortest-path potential; checking ALL edges is the certificate.
function certify(f){
  const T=table(f), {states,co,edges}=graph(f,T),d=Array(states.length).fill(Infinity);
  d[0]=0;
  for(let k=0;k<co.size-1;k++){
    let changed=false;
    for(let [i,j,w] of edges)if(d[j]>d[i]+w){d[j]=d[i]+w;changed=true}
    if(!changed)break;
  }
  for(let [i,j,w] of edges)if(!Number.isSafeInteger(d[i])||!Number.isSafeInteger(d[j])||!Number.isSafeInteger(w)||d[j]>d[i]+w)throw Error(f+" bad edge "+[i,j,w]);
  if(d[0]!==0||d[1]<0)throw Error(f+" bad endpoint");
  return {variant:f,states:co.size,edges:edges.length,minDrop:d[1],envelope:envelope(T)};
}
function envelope(T){
  const states=[pad], ids=new Map([[pad.join(","),0]]),edges=[];
  function id(s){const k=s.join(",");if(!ids.has(k)){ids.set(k,states.length);states.push(s)}return ids.get(k)}
  for(let i=0;i<states.length;i++)for(let g=0;g<=5;g++){
    if(i===0&&g===3)continue;
    const [m,c]=feed(T,states[i],[g]);
    edges.push([i,id(m),c-T.A*Number(non3(g))]);
  }
  const d=Array(states.length).fill(-Infinity);d[0]=0;
  for(let k=0;k<states.length-1;k++){
    let changed=false;
    for(let [i,j,w] of edges)if(d[j]<d[i]+w){d[j]=d[i]+w;changed=true}
    if(!changed)break;
  }
  for(let [i,j,w] of edges)if(!Number.isSafeInteger(d[i])||!Number.isSafeInteger(d[j])||d[j]<d[i]+w)throw Error("bad envelope edge");
  const B=Math.max(...states.map((m,i)=>d[i]+feed(T,m,end)[1]));
  if(d[0]!==0||B>T.cap||T.A%T.scale!==0)throw Error("bad envelope bound");
  return {states:states.length,edges:edges.length,scale:T.scale,A:T.A,B,multiplier:T.A/T.scale,additive:Math.floor(B/T.scale)};
}
if(require.main===module)console.log(JSON.stringify(ext.variants.map(certify),null,2));
module.exports={table,rank,rankRLE,graph,certify};
