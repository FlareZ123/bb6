// Reproduce: node ra5388-section-certificate.js
function main() {
  // RA5388: checked regular overapproximation of exact E-section macros.
  // Stack top is the head; $ means indefinitely blank left tail.
  // E_r is E scanning 0, U_r is E scanning 1, with solid right run n>=4,
  // n mod 6 = r. Intermediate controls implement stack rewrites, not TM states.
  const rules=[],alpha=["0","1","$"],E=p=>"E"+p,U=p=>"U"+p;
  function rule(p,a,q,w){rules.push({p,a,q,w})}
  function pop(p,a,q){rule(p,a,q,"")}
  function push(p,q,w){for(const a of alpha)rule(p,a,q,w+a)}
  function pad(p){rule(p,"$",p,"0$")}
  // A sweep with n=2k or 2k+1 pushes k-1 copies of 01.
  // Only the residue is retained; allowing zero copies where k-1 is a
  // positive multiple of three is a sound overapproximation.
  function gen(p,pre,suffix){
    const base=pre+"-"+p;
    push(base,base+"-loop0",suffix);
    for(let j=0;j<3;j++)push(base+"-loop"+j,base+"-loop"+((j+1)%3),"01");
    const j=((Math.floor(p/2)-1)%3+3)%3;
    push(base+"-loop"+j,E(4),p%2===0?"001":"");
  }
  for(let p=0;p<6;p++){
    const e=E(p),a="a"+p,b="b"+p,c="c"+p,d="d"+p,z="scan"+p;
    pop(e,"0",a);pad(e);pad(a);pop(a,"0",b);pop(a,"1",c);pad(b);pad(c);
    pop(b,"1","inc"+p);push("inc"+p,E((p+1)%6),"00");
    pop(b,"0","grow-"+p);gen(p,"grow","0111");
    pop(c,"0",d);pad(d);pop(d,"1","scan"+((p+5)%6));
    pad(z);pop(z,"0","scan"+((p+1)%6));pop(z,"1","disp"+p);
    for(const x of alpha)rule("disp"+p,x,x==="1"?U(p):E(p),x);
    pop(U(p),"1","ugrow-"+p);gen(p,"ugrow","00");
  }
  const edges=new Map();
  function add(p,a,q){const k=p+"|"+a;if(!edges.has(k))edges.set(k,new Set());const s=edges.get(k),b=s.size;s.add(q);return s.size!==b}
  add("E4","0","init");add("init","$","accept");
  function closure(S){const q=[...S],out=new Set(q);for(let i=0;i<q.length;i++)for(const x of edges.get(q[i]+"|")||[])if(!out.has(x)){out.add(x);q.push(x)}return out}
  function move(S,a){const out=new Set();for(const p of closure(S))for(const q of edges.get(p+"|"+a)||[])out.add(q);return closure(out)}
  function read(p,w){let S=closure(new Set([p]));for(const a of w)S=move(S,a);return S}
  function witness(p,w){const S=read(p,w),seen=new Set(S),q=[...S].map(s=>[s,w]);for(let i=0;i<q.length;i++){const [s,v]=q[i];if(s==="accept")return v;for(const a of ["","0","1","$"])for(const t of edges.get(s+"|"+a)||[])if(!seen.has(t)){seen.add(t);q.push([t,v+a])}}return null}
  function require(b,msg){if(!b)throw Error(msg)}
  let iterations=0;
  while(true){
    let change=false;
    for(let i=0;i<rules.length;i++){
      const r=rules[i];
      for(const s of read(r.p,r.a)){
        let q=r.q;
        for(let j=0;j<r.w.length-1;j++){const t="r"+i+"_"+j;change=add(q,r.w[j],t)||change;q=t}
        change=add(q,r.w.slice(-1),s)||change;
      }
    }
    if(!change)break;
    require(++iterations<=300,"saturation failed to terminate");
  }
  // Audit the inductive certificate directly, without relying on exactness
  // of the saturation algorithm or even on how its NFA was constructed.
  require(read("E4","0$").has("accept"),"initial configuration missing");
  let checked=0;
  for(const r of rules)for(const s of read(r.p,r.a)){
    require(read(r.q,r.w).has(s),"not closed under "+JSON.stringify(r)+" to "+s);
    checked++;
  }
  for(let p=0;p<6;p++){
    for(const w of ["1","011","0100","010$","01$"])
      require(witness(E(p),w)===null,"bad E prefix "+p+" "+w);
    for(const w of ["0","$"])
      require(witness(U(p),w)===null,"bad U prefix "+p+" "+w);
  }
  // Separate literal-machine regression checks. The proof of arbitrary
  // tails/lengths is the sweep argument in the companion README.
  const tr=["1RB","0RC","1RC","---","0RD","1RA","1LD","1LE","1LF","0RA","0LA","0LF"];
  function normL(w){return w.replace(/0+$/,"")||"0"}
  function normR(w){return w.replace(/0+$/,"")}
  function primitive(L,R,s,steps){
    const T=new Set();let h=0;
    for(let i=0;i<L.length;i++)if(L[i]==="1")T.add(-i);
    for(let i=0;i<R.length;i++)if(R[i]==="1")T.add(i+1);
    for(let t=0;t<steps;t++){
      const a=tr[2*s+Number(T.has(h))];
      require(a&&a!=="---","missing transition at step "+t);
      if(a[0]==="1")T.add(h);else T.delete(h);
      h+=a[1]==="R"?1:-1;s=a.charCodeAt(2)-65;
    }
    let l="",r="";
    for(let i=h;i>=Math.min(h,...T);i--)l+=Number(T.has(i));
    for(let i=h+1;i<=Math.max(h,...T);i++)r+=Number(T.has(i));
    return [s,normL(l),normR(r)];
  }
  function same(a,b){require(JSON.stringify(a)===JSON.stringify(b),JSON.stringify({a,b}))}
  same(primitive("0","",0,15),[4,"0","1111"]);
  let samples=0;
  for(let n=4;n<=28;n++)for(let len=0;len<=6;len++)for(let code=0;code<2**len;code++){
    const V=len?code.toString(2).padStart(len,"0"):"", R="1".repeat(n);
    const k=Math.floor(n/2), P=(n%2===0?"001":"")+"01".repeat(k-1);
    same(primitive("000"+V,R,4,n+(n%2===0?20:10)),[4,normL(P+"0111"+V),"1111"]);
    same(primitive("1"+V,R,4,n+(n%2===0?16:6)),[4,normL(P+"00"+V),"1111"]);
    same(primitive("001"+V,R,4,5),[4,normL("00"+V),"1"+R]);
    samples+=3;
    const z=V.indexOf("1");
    if(z>=0){
      same(primitive("0101"+V,R,4,9+z),[4,normL(V.slice(z+1)),"1".repeat(n+5+z)]);
      samples++;
    }else{
      const got=primitive("0101"+V,R,4,30+len);
      require(got[0]===3&&got[1]==="0","D0 escape check");
      samples++;
    }
  }
  return {rules:rules.length,iterations,edges:[...edges.values()].reduce((a,s)=>a+s.size,0),closureObligations:checked,forbiddenPrefixChecks:42,primitiveMacroSamples:samples,blankEntrySteps:15};
}
console.log(JSON.stringify(main(),null,2));
