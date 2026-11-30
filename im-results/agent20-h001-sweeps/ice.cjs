const alphabet="abcdXZ";const A=alphabet.length;const ix=c=>alphabet.indexOf(c);
function learn(pos,neg,imp){
 let edges=[Array(A).fill(-1)], labels=[], ids=new Map;
 function add(w){if(ids.has(w))return ids.get(w);let q=0;for(let ch of w){let i=ix(ch);if(i<0)throw Error(ch);if(edges[q][i]<0){edges[q][i]=edges.length;edges.push(Array(A).fill(-1))}q=edges[q][i]}ids.set(w,q);return q}
 let P=pos.map(add),N=neg.map(add),I=imp.map(([a,b])=>[add(a),add(b)]);
 let uf=edges.map((_,i)=>i),get=(u,i)=>{while(u[i]!==i)i=u[i];return i};
 function labelsOf(u){let yes=new Set(P.map(x=>get(u,x))),no=new Set(N.map(x=>get(u,x)));let adj=new Map;for(let [x,y] of I){x=get(u,x);y=get(u,y);if(!adj.has(x))adj.set(x,[]);adj.get(x).push(y)}let q=[...yes];for(let x of q){if(no.has(x))return null;for(let y of adj.get(x)||[])if(!yes.has(y)){yes.add(y);q.push(y)}}return yes}
 function merge(a,b){let u=uf.slice(),e=edges.map(x=>x.slice()),todo=[[a,b]];for(let [x,y] of todo){x=get(u,x);y=get(u,y);if(x===y)continue;u[y]=x;for(let j=0;j<A;j++){let v=e[x][j],w=e[y][j];if(v<0)e[x][j]=w;else if(w>=0)todo.push([v,w])}}if(labelsOf(u)===null)return false;uf=u;edges=e;return true}
 if(labelsOf(uf)===null)throw Error("inconsistent sample");
 let red=[0];for(;;){red=[...new Set(red.map(x=>get(uf,x)))];let R=new Set(red),blue=-1;for(let x of red){for(let y of edges[x])if(y>=0&&!R.has(get(uf,y))){blue=get(uf,y);break}if(blue>=0)break}if(blue<0)break;let ok=false;for(let x of red)if(merge(x,blue)){ok=true;break}if(!ok)red.push(blue)}
 let q=[get(uf,0)],map=new Map([[q[0],0]]),out=[],acc=[],yes=labelsOf(uf);
 for(let x of q){acc.push(yes.has(x));out.push(edges[x].map(y=>{if(y<0)return -1;y=get(uf,y);if(!map.has(y)){map.set(y,q.length);q.push(y)}return map.get(y)}))}
 let sink=q.length;out=out.map(row=>row.map((y,i)=>y<0||alphabet[i]==="Z"?sink:y));out.push(Array(A).fill(sink));acc.push(false);return{e:out,f:acc}
}
function accept(d,w){let q=0;for(let ch of w)q=d.e[q][ix(ch)];return d.f[q]}
function seedWitness(d){let seen=new Set(),a=0,w="";while(!seen.has(a)){seen.add(a);let q=a;for(let c of "bXd")q=d.e[q][ix(c)];let s=new Set(),v=w+"bXd";while(!s.has(q)){s.add(q);if(!d.f[q])return v;q=d.e[q][ix("c")];v+="c"}a=d.e[a][ix("a")];w+="a"}return null}
function closure(T,d,cap=300000,batch=10){let n=d.e.length,encode=(t,x,y)=>(t*n+x)*n+y;let arr=[[T.start,0,0,-1,"",""]],seen=new Set([encode(T.start,0,0)]),bad=[];for(let i=0;i<arr.length;i++){let [t,x,y]=arr[i];if(T.f.has(t)&&d.f[x]&&!d.f[y]){let u="",v="";for(let j=i;arr[j][3]>=0;j=arr[j][3]){u=arr[j][4]+u;v=arr[j][5]+v}bad.push([u,v]);if(bad.length>=batch)return{bad,visited:i+1,done:false}}for(let [r,a,b] of T.e[t]){let x2=d.e[x][ix(a)],y2=d.e[y][ix(b)],k=encode(r,x2,y2);if(seen.has(k))continue;seen.add(k);arr.push([r,x2,y2,i,a,b]);if(arr.length>cap)return{bad,visited:i+1,done:false,cap:true}}}return{bad,visited:arr.length,done:true}}
function train(T,ret,sample,rounds=100){let P=new Set(sample.pos),N=new Set(sample.neg),I=new Map(sample.imp.map(x=>[x.join("|"),x]));let log=[],d;
 for(let i=0;i<rounds;i++){d=learn([...P],[...N],[...I.values()]);let w=seedWitness(d);if(w!==null){P.add(w);log.push({n:d.e.length,seed:w});continue}
 let r=closure(T,d,300000,30);log.push({n:d.e.length,visited:r.visited,bad:r.bad.length,cap:!!r.cap});if(!r.bad.length)return{d,success:r.done,sample:{pos:[...P],neg:[...N],imp:[...I.values()]},log}
 for(let [a,b] of r.bad){if(b.includes("Z"))N.add(a);else I.set(a+"|"+b,[a,b])}}
 return{d,success:false,sample:{pos:[...P],neg:[...N],imp:[...I.values()]},log}
}
module.exports={learn,accept,closure,seedWitness,train};