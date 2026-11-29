/* Trace-derived variable-length stack context automata (discovery only).
   The recorded words are not a proof. A closed abstract saturation is required,
   then the original-source FastBiDFA checker verifies the finite certificate. */
function traceContexts(table, n, widths, tops) {
  const p=table.replaceAll("_","").match(/.../g).map(m=>m==="---"?-1:12*+m[0]+6*(m[1]==="R")+m.charCodeAt(2)-65);
  const max=Math.max(...widths), tape=new Uint8Array(2*n+2*max+10), masks=widths.map(k=>(1n<<BigInt(k))-1n);
  let h=n+max+5,q=0,x=[0n,0n], counts=[new Map(),new Map()];
  for(let i=0;i<n;i++){
    let m=p[2*q+tape[h]];
    if(m<0)throw Error("authentic query at "+i);
    for(let d=0;d<2;d++)counts[d].set(x[d],(counts[d].get(x[d])||0)+1);
    const w=m>=12?1:0; tape[h]=w; q=m%6;
    if(m%12>=6){h++;x[0]=((x[0]<<1n)|BigInt(w))&masks[0];x[1]=(x[1]>>1n)|(BigInt(tape[h+widths[1]])<<BigInt(widths[1]-1));}
    else {h--;x[1]=((x[1]<<1n)|BigInt(w))&masks[1];x[0]=(x[0]>>1n)|(BigInt(tape[h-widths[0]])<<BigInt(widths[0]-1));}
  }
  return counts.map((c,d)=>{
    const k=widths[d], words=[...c].sort((a,b)=>b[1]-a[1]||(a[0]>b[0]?-1:a[0]<b[0]?1:0)).slice(0,tops[d]).map(z=>z[0]);
    words.push(0n);
    const nodes=[{d:[-1,-1],link:0}];
    for(const w of words){let i=0;for(let j=k-1;j>=0;j--){let b=Number((w>>BigInt(j))&1n);if(nodes[i].d[b]<0){nodes[i].d[b]=nodes.length;nodes.push({d:[-1,-1],link:0});}i=nodes[i].d[b];}}
    const todo=[];for(let b=0;b<2;b++){if(nodes[0].d[b]<0)nodes[0].d[b]=0;else todo.push(nodes[0].d[b]);}
    for(let j=0;j<todo.length;j++){const i=todo[j];for(let b=0;b<2;b++){const f=nodes[nodes[i].link].d[b],t=nodes[i].d[b];if(t<0)nodes[i].d[b]=f;else{nodes[t].link=f;todo.push(t);}}}
    let start=0;for(let i=0;i<k;i++)start=nodes[start].d[0];if(nodes[start].d[0]!==start)throw Error("blank fixed point");
    return {start,fn:(i,b)=>nodes[i].d[b],size:nodes.length};
  });
}
