// Exact regular preimage of the F421 D-frontier bad-query language.
function createBackward() {
  const cont={"10":"01","110":"011","010":"101"},term={"00":"d","011":"e","111":"bad"};
  function feed(h,w){
    let [last,pending]=h.split("|"),out="";
    for(const b of w){
      if(!pending)pending=b;
      else{let p=pending+b; if(p==="00")throw Error("bad pair");if(last)out+=last==="11"?"00":last;last=p;pending="";}
    }
    return {h:last+"|"+pending,out};
  }
  const states=[],idx=new Map(),edges=[];
  function intern(p,e,o){const k=p+":"+e+":"+o;let i=idx.get(k);if(i===undefined){i=states.length;states.push({p,e,o});idx.set(k,i);}return i;}
  intern("","|1","|");
  for(let i=0;i<states.length;i++){
    let {p,e,o}=states[i],row=[];
    for(const bit of "01"){
      let q=p+bit;
      if(term[q]==="bad"){row.push({kind:"bad"});continue}
      if(term[q]){
        let w=term[q]==="d"?"1":"10",a=feed(e,w),b=feed(o,w),target=term[q]==="d"?"11|":"10|",end=term[q]==="d"?"01":"10";
        if((a.h===target)===(b.h===target))throw Error("nonunique parity");
        row.push(a.h===target?{kind:"copy",parity:0,out:a.out+end}:{kind:"copy",parity:1,out:b.out+end});continue;
      }
      if(cont[q]){
        let a=feed(e,cont[q]),b=feed(o,cont[q]);row.push({kind:"scan",next:intern("",a.h,b.h),e:a.out,o:b.out});
      }else row.push({kind:"scan",next:intern(q,e,o),e:"",o:""});
    }
    edges.push(row);
  }
  function advance(A,q,w){for(let b of w)q=A.edges[q][+b];return q}
  function accept(A,w){return A.accept[advance(A,0,w)]}
  function direct(w){
    let s=w+"000",p=0,O="",kind;
    for(;;){
      let x=s.slice(p,p+2);
      if(x==="00"){p+=2;kind="d";break}
      if(x==="10"){O+="01";p+=2;continue}
      x=s.slice(p,p+3);
      if(x==="111")return null;
      if(x==="011"){p+=3;kind="e";break}
      if(x==="010")O+="101";else if(x==="110")O+="011";else throw Error("direct parser");
      p+=3;
    }
    let X="1"+O+(kind==="d"?"1":"10"),k=X.length%2,mid="";
    for(let i=k;i<X.length-2;i+=2){let z=X.slice(i,i+2);mid+=z==="11"?"00":z}
    return ((k?"00":"10")+mid+(kind==="d"?"01":"10")+s.slice(p)).replace(/0+$/,"");
  }
  function minimize(A){
    let n=A.edges.length,cls=Int32Array.from(A.accept,x=>x?1:0),classes=A.accept.some(x=>x)&&A.accept.some(x=>!x)?2:1,rounds=0;
    for(;;){
      const ids=new Map(),out=new Int32Array(n);
      // Each signature consists of current class and two target classes.
      // Use exact integer key if safe, otherwise string.
      let numeric=classes<=200000;
      for(let i=0;i<n;i++){
        let a=cls[i],b=cls[A.edges[i][0]],c=cls[A.edges[i][1]],key=numeric?(a*(classes+1)+b)*(classes+1)+c:a+":"+b+":"+c;
        let j=ids.get(key);if(j===undefined){j=ids.size;ids.set(key,j)}out[i]=j;
      }
      cls=out;rounds++;
      if(ids.size===classes)break;
      classes=ids.size;
    }
    const repr=new Int32Array(classes).fill(-1);for(let i=0;i<n;i++)if(repr[cls[i]]===-1)repr[cls[i]]=i;
    let ren=new Int32Array(classes).fill(-1),order=[cls[0]],E=[],F=[];ren[cls[0]]=0;
    for(let i=0;i<order.length;i++){
      let p=repr[order[i]],row=[];F.push(!!A.accept[p]);
      for(let b=0;b<2;b++){let q=cls[A.edges[p][b]];if(ren[q]===-1){ren[q]=order.length;order.push(q)}row.push(ren[q])}
      E.push(row);
    }
    return {edges:E,accept:F,rounds};
  }
  function pre(A,cap=300000){
    const N=A.edges.length,keys=[],map=new Map(),E=[],F=[];
    if(states.length*N*N>Number.MAX_SAFE_INTEGER)throw Error("key overflow");
    function pack(t,e,o){return (t*N+e)*N+o}
    function add(k){
      let i=map.get(k);if(i===undefined){
        if(keys.length>=cap)throw Error("state cap "+cap);
        i=keys.length;keys.push(k);map.set(k,i);
      }return i;
    }
    const bad=-N-1;
    add(pack(0,advance(A,0,"10"),advance(A,0,"00")));
    for(let i=0;i<keys.length;i++){
      let k=keys[i],row=[];
      if(k===bad)row=[i,i];
      else if(k<0){let q=-k-1;row=[add(-A.edges[q][0]-1),add(-A.edges[q][1]-1)]}
      else{
        let o=k%N,q=Math.floor(k/N),e=q%N,t=Math.floor(q/N);
        for(let b=0;b<2;b++){
          let z=edges[t][b];
          if(z.kind==="bad")row.push(add(bad));
          else if(z.kind==="copy")row.push(add(-advance(A,z.parity===0?e:o,z.out)-1));
          else row.push(add(pack(z.next,advance(A,e,z.e),advance(A,o,z.o))));
        }
      }
      E.push(row);
    }
    for(let i=0;i<E.length;i++){
      let j=i;
      for(let k=0;k<3;k++)j=E[j][0];
      let z=keys[j];
      if(z>=0)throw Error("padding failed");
      F.push(z===bad||A.accept[-z-1]);
    }
    // The trailing-zero convention must be invariant at every reachable state.
    for(let i=0;i<E.length;i++)if(F[i]!==F[E[i][0]])throw Error("padding invariance");
    const result=minimize({edges:E,accept:F});
    return {...result,raw:E.length};
  }
  function equal(A,B){
    return A.edges.length===B.edges.length&&A.accept.every((v,i)=>v===B.accept[i]&&A.edges[i][0]===B.edges[i][0]&&A.edges[i][1]===B.edges[i][1]);
  }
  function census(A,maxLen=32){
    let count=Array(A.edges.length).fill(0n);count[0]=1n;let out=[];
    for(let n=0;n<=maxLen;n++){
      if(n===0||n===4||n===8||n===16||n===32)out.push([n,count.reduce((s,v,i)=>s+(A.accept[i]?v:0n),0n).toString()]);
      let next=Array(count.length).fill(0n);for(let i=0;i<count.length;i++)if(count[i]){next[A.edges[i][0]]+=count[i];next[A.edges[i][1]]+=count[i]}count=next;
    }
    return out;
  }
  function test(A,n,maxBits=10){
    let cases=0;
    for(let len=0;len<=maxBits;len++)for(let i=0;i<(1<<len);i++){
      let w=len?i.toString(2).padStart(len,"0"):"",v=w,bad=false;
      for(let j=0;j<n;j++){v=direct(v);if(v===null){bad=true;break}}
      if(accept(A,w)!==bad)throw Error("mismatch at "+w+" n "+n);
      cases++;
    }
    return cases;
  }
  function run(limit=50,cap=300000){
    let A={edges:[[0,0]],accept:[false]},trace=[],checks=0;
    for(let n=1;n<=limit;n++){
      let B;
      try{B=pre(A,cap)}catch(e){if(!String(e).includes("state cap"))throw e;return {status:"cap",trace,checks,scannerStates:states.length,last:A}}
      if(n<=8)checks+=test(B,n);
      let same=equal(A,B),seed=accept(B,"11");
      trace.push({n,raw:B.raw,min:B.edges.length,rounds:B.rounds,seed,census:n<=10||n%10===0?census(B):undefined});
      if(seed)return {status:"seed bad",trace,checks,scannerStates:states.length,last:B};
      if(same)return {status:"fixed",trace,checks,scannerStates:states.length,last:B};
      A=B;
    }
    return {status:"limit",trace,checks,scannerStates:states.length,last:A};
  }
  return {states,edges,advance,accept,direct,minimize,pre,equal,census,test,run};
}
const K=createBackward();
if(typeof module!=='undefined')module.exports=K;
if(typeof require!=='undefined'&&require.main===module){let r=K.run(Number(process.argv[2]||100),Number(process.argv[3]||300000));delete r.last;console.log(JSON.stringify(r));}
