function main(){
  const mod=(a,m)=>(a%m+m)%m;
  function pow(a,e,m){let r=1n;a=mod(a,m);while(e){if(e&1n)r=r*a%m;a=a*a%m;e>>=1n;}return r;}
  function inv(a,m){let [r,s,t,u]=[a,m,1n,0n];while(s){let q=r/s;[r,s,t,u]=[s,r-q*s,u,t-q*u];}if(r!==1n)throw Error('not invertible');return mod(t,m);}
  function logLift(base,target,p,level,seedLevel,period){
    let M=p**seedLevel,k=0n;while(k<period&&pow(base,k,M)!==mod(target,M))k++;
    if(k===period)throw Error('no initial logarithm');
    for(let i=seedLevel;i<level;i++){
      M*=p;let d=0n;while(d<p&&pow(base,k+period*d,M)!==mod(target,M))d++;
      if(d===p)throw Error('log lift failed');
      k+=period*d;period*=p;
    }return k;
  }
  function geom(X,k,L){
    let u=1n,v=1n,g=0n;
    for(const c of k.toString(2)){
      g=g*(u+v)%L;u=u*u%L;v=v*v%L;
      if(c==='1'){g=mod(X*g+v,L);u=u*X%L;v=mod(-3n*v,L);}
    }return g;
  }
  function sample(s){
    if(s%110n!==10n)throw Error('bad s');
    const L=11n**s,t=10n*11n**(s-1n),u=5n*11n**(s-2n),Q=11n**(s-1n);
    const B=7n*L+8n**(s+1n);
    const A=mod(-pow(8n,s+1n,L)*inv(3n,L),L);
    const a=logLift(2n,3n,11n,s,1n,10n);
    let k0=logLift(3n,A,11n,s,2n,5n);
    const want=s%4n===0n?2n:0n;
    while(k0<2n||k0%4n!==want)k0+=u;
    if(k0%10n!==0n)throw Error('bad k mod10');
    const step=4n*u;
    const mres=(k,modulus)=>{
      const den=6n*L, num=pow(3n,k+1n,den*modulus)+B;
      if(num%den!==0n)throw Error('nonintegral m');return num/den%modulus;
    };
    let h=0n,place=1n;
    for(let i=1n;i<s;i++){
      const M=11n*place;
      let d=0n;while(d<11n&&mres(k0+step*(h+d*place),M)!==a%M)d++;
      if(d===11n)throw Error('m lift failed');
      h+=d*place;place=M;
    }
    const k=k0+step*h,period=step*Q,mm=mres(k,t),X=pow(2n,mm,L);
    if(k%2n||k%5n||mm%Q!==a%Q||mm%5n===3n||geom(X,k,L)!==0n)throw Error('invalid witness');
    const kNext=k+period,mmNext=mres(kNext,t),XNext=pow(2n,mmNext,L);
    if(mmNext!==mm||geom(XNext,kNext,L)!==0n)throw Error('bad period');
    return {s,L,t,u,a,k0,h,k,period,m_mod_t:mm,m_mod_11: mm%11n,G_mod_L:geom(X,k,L)};
  }
  function exceptionalBound(level){
    let H=0n,place=1n,M=11n;
    if(mod(pow(2n,15n,M)+243n,M)!==0n)throw Error('base');
    for(let i=2;i<=level;i++){
      M*=11n;let d=0n;
      while(d<11n&&mod(pow(2n,30n*(H+d*place)+15n,M)+243n,M)!==0n)d++;
      if(d===11n)throw Error('11-adic lift');
      H+=d*place;place*=11n;
    }
    const possible=[];
    for(let s=2n;s<BigInt(level);s+=2n){
      if(s%22n===10n&&s%5n!==0n&&s%4n===0n&&mod(pow(8n,5n*(s+1n),11n**s)+243n,11n**s)===0n)possible.push(s);
    }
    if(possible.length)throw Error('unexpected small exceptional s');
    return {level,H,excluded_nonmultiple_five_s_strictly_below:2n*H,small_checks:possible,modulus:place};
  }
  return {samples:[10n,120n,230n].map(sample),exceptional_bound:exceptionalBound(128)};
}
console.log(JSON.stringify(main(),(k,v)=>typeof v==="bigint"?v.toString():v,2));
