// Exact window congruence regression for #746; no dependencies.
function regression(limit=112, samples=1200, maxWindow=12) {
  const pow=(p,e)=>BigInt(p)**BigInt(e),p2=e=>1n<<BigInt(e),v=k=>BigInt(2*k+5),G=k=>8n*p2(k)-BigInt(2*k+3),Q=k=>16n*p2(k)+v(k),abs=x=>x<0n?-x:x;
  const stats={prepared:0,ordinary:0,primary:0,secondary:0,windows:0,highWindows:0,highStarts:0,largeModulus:0,synthetic:0};
  function assert(h,msg){if(!h)throw Error(msg)}
  function ord2(x){x=abs(x);assert(x!==0n,"zero valuation");let r=0;while(!(x&1n)){x>>=1n;r++}return r}
  function lev(x){let k=Math.max(0,x.toString(2).length-4);while(k>0&&x<G(k))k--;while(x>=G(k+1))k++;return k}
  function oddExit(x,k){
    if(x===G(k))return {kind:"fatal"};
    assert(G(k)<x&&x<G(k+1),"band");
    let Z=Q(k)-x,w=ord2(Z),D=Z>>BigInt(w);
    if(D<=v(k))return {kind:"even"};
    let P=(Q(k)-D)/2n,t=ord2(P),y=pow(3,t+1)*(P>>BigInt(t));
    return {kind:"odd",x:y,k:lev(y),w,t,D};
  }
  function testRows(rows){
    if(!rows.length)return;
    const U=rows[rows.length-1].vp;
    for(let i=0;i<rows.length;i++){
      let row=rows[i];if(!row.ordinary)continue;
      let high=row.gn>=32n*row.gd&&U<=2n*row.v&&row.v>=69n;
      if(high){stats.highStarts++;assert(abs(row.q)*32n<=4n*U,"high q");assert(row.bp>row.vp,"high next positive");}
      let D=1n,C=0n,S=1n,E=0n,offset=0n,prev=row,tsum=0,largeProductN=1n,largeProductD=1n;
      for(let j=i+1;j<rows.length&&j-i<=maxWindow;j++){
        const next=rows[j];
        if(!next.ordinary){assert(!high,"restart after high");break;}
        const a=p2(prev.t+1),s=pow(3,prev.t+1),c=s-a,w=p2(next.w),d=BigInt(prev.d);
        assert(a*w*next.q===c*prev.v+s*prev.q-2n*a*d,"adjacent recurrence");
        E=s*E+D*(c*offset-2n*a*d);
        C=s*C+c*D;S=s*S;D=D*a*w;offset+=2n*d;
        assert(D*next.q===C*row.v+S*row.q+E,"window identity");
        assert((C&1n)===1n&&(D&(D-1n))===0n,"odd coefficient / dyadic modulus");
        assert((C*row.v+S*row.q+E)%D===0n,"window congruence");
        stats.windows++;
        if(high){
          tsum+=prev.t+2;
          assert(next.b>next.v&&next.q>0n,"positive suffix");
          assert(w<=U*p2(tsum),"window width bound");
          assert((next.gn>next.gd?next.gn:next.gd)<=8n*w*next.gd,"loss <= 8W");
          largeProductN*=next.gn>next.gd?next.gn:next.gd;largeProductD*=next.gd;
          assert(D*largeProductD*pow(8,j-i)>=largeProductN,"loss product modulus bound");
          stats.highWindows++;
          if(D>=U)stats.largeModulus++;
        }
        prev=next;
      }
    }
  }
  function chain(J,delta,steps){
    let x=8n*p2(J)+v(J)-2n*BigInt(delta),f=oddExit(x,J);
    if(f.kind==="fatal")return;
    assert(f.kind==="odd","first odd");
    let m=ord2(BigInt(delta)),c=BigInt(J)+(5n-(BigInt(delta)>>BigInt(m)))/2n,s=ord2(c);
    let a=J+1-m-s,C=pow(3,s+1)*(p2(m+2)-1n),b=pow(3,s+1)*(c>>BigInt(s));
    x=f.x;let k=f.k,rows=[];stats.prepared++;
    for(let n=0;n<steps;n++){
      let A=p2(a),vv=v(k),B=abs(b)+vv;
      assert(x===A*C+b,"decomposition");
      if(B*(2n*vv+1n)>=A)break;
      let e=oddExit(x,k);if(e.kind!=="odd")break;
      let vp=v(e.k),W=p2(e.w),ss=pow(3,e.t+1),aa=p2(e.t+1),M=p2(k+4-a);
      assert(e.k>k&&e.k<=k+e.t+2,"level cap");
      let an,Cn,bn;
      if(b===vv){
        let q=(M-C-vv)/2n;an=k+3-e.t;Cn=ss;bn=-ss*(q>>BigInt(e.t));
        stats.primary++;rows.push({ordinary:false,v:vv,vp});
      }else{
        let T=(W-1n)*vv+b;if(T===0n){stats.secondary++;break;}
        let h=e.w+e.t+1;assert(h<a&&T%p2(h)===0n,"ordinary precision");
        assert((b-vv)%W===0n,"ordinary q");let q=(b-vv)/W;
        an=a-h;Cn=ss*((W-1n)*M+C);bn=ss*T/p2(h);
        assert(aa*bn===ss*(vv+q),"residue formula");
        let gn=W*(ss*abs(vv+q)+aa*vp),gd=ss*B;
        assert(gn<=gd*(2n*vp+1n),"coarse loss");
        rows.push({ordinary:true,v:vv,vp,b,bp:bn,q,w:e.w,t:e.t,d:e.k-k,gn,gd});
        stats.ordinary++;
      }
      assert(e.x===p2(an)*Cn+bn,"child decomposition");
      [x,k,a,C,b]=[e.x,e.k,an,Cn,bn];
    }
    testRows(rows);
  }
  for(let J=32;J<=limit;J++)for(let d=J+3;d<2*J+4;d++)chain(J,d,30);
  let seed=746;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
  for(let i=0;i<samples;i++){let J=limit+1+rnd(2048-limit);chain(J,J+3+rnd(J+1),60)}
  // Abstract signed recurrence samples deliberately not asserted to be source
  // entries. Start with small signed q at high v; test long-window arithmetic.
  for(let i=0;i<800;i++){
    let vv=2n*BigInt(100000+rnd(10000000))+5n,q=BigInt(2*rnd(31)+1)*(i%2?-1n:1n),w=10+rnd(7),b=vv+p2(w)*q,rows=[];
    for(let j=0;j<20;j++){
      if(b===vv)break;
      w=ord2(b-vv);q=(b-vv)/p2(w);
      if(vv+q<=0n)break;
      let t=ord2(vv+q)-1;if(t<0)break;
      let d=1+rnd(t+2),vp=vv+2n*BigInt(d),ss=pow(3,t+1),aa=p2(t+1),bp=ss*(vv+q)/aa;
      let gn=p2(w)*(ss*abs(vv+q)+aa*vp),gd=ss*(abs(b)+vv);
      rows.push({ordinary:true,v:vv,vp,b,bp,q,w,t,d,gn,gd});vv=vp;b=bp;
    }
    testRows(rows);stats.synthetic++;
  }
  return stats;
}
console.log(JSON.stringify(regression(Number(process.argv[2]??112),Number(process.argv[3]??1200),Number(process.argv[4]??12)),null,2));
