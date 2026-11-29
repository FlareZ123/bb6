'use strict';
// Exact finite classifier for the coefficient-controlled affine-ray code.
// No astronomical target B is constructed. See AffineRayResonance.md.
const mod=(a,m)=>((a%m)+m)%m;
function v2(a){if(a===0n)return null;a=a<0n?-a:a;let v=0n;while(!(a&1n)){a>>=1n;v++;}return v;}
function minVal(a,b){return a===null?b:b===null?a:a<b?a:b;}
function invOdd(a,m){if(m===1n)return 0n;let x=1n;for(let b=1n;b<m;b<<=1n)x=mod(x*(2n-a*x),m);if(mod(a*x,m)!==1n)throw Error('inverse');return x;}
function congruence(a,b,e){ // a*k+b=0 mod 2^e
  const g=minVal(v2(a),e),z=1n<<g;
  if(b%z)return null;
  const m=1n<<(e-g);return {r:mod((-b/z)*invOdd(a/z,m),m),m};
}
function intersect(a,b){if(!a||!b)return null;if(a.m>b.m){const t=a;a=b;b=t;}return mod(b.r,a.m)===a.r?b:null;}
function letter(n,d){if(!(n&1n))return {w:'H',n:n/2n,p:1n};const m=(n-d)/2n;if(!(m&1n))return null;return {w:'F',n:(m-d)/2n,p:2n};}
function movePair(x,y,w,q,linear=false){
  if(w==='H'){if(y%2n)return null;return [x+y/2n+(linear?0n:7n*q),y/2n];}
  if(x%4n)return null;return [x/4n,y+3n*x/4n+(linear?0n:42n*q)];
}
function moveState(z,w,q){const a=movePair(z.x1,z.y1,w,q,true),b=movePair(z.x0,z.y0,w,q);if(!a)throw Error('nonintegral coefficient on matching prefix');return b?{x1:a[0],y1:a[1],x0:b[0],y0:b[1]}:null;}
function classify(q,r,b1,b0){
  q=BigInt(q);r=BigInt(r);b1=BigInt(b1);b0=BigInt(b0);
  if(q<=0n||r<=0n)throw Error('positive q,r required');
  let a=6n*r-b1,d=a+6n*q;
  if(d===0n)return {kind:'bounded',reason:'constant coefficient',valuationBound:v2(a)};
  const g=minVal(v2(a),v2(d));a>>=g;d>>=g;
  if(!(d&1n))return {kind:'bounded',reason:'even reduced denominator',valuationBound:g};
  if(d<0n){d=-d;a=-a;}
  let n=-a,z={x1:42n*q,y1:42n*r-7n*b1,x0:44n*q,y0:58n*r-7n*b0-21n*q},p=0n;
  const seen=new Map(),states=[],word=[],weights=[];
  while(!seen.has(n.toString())){
    seen.set(n.toString(),word.length);states.push(z);weights.push(p);
    const t=letter(n,d);
    if(!t)return {kind:'bounded',reason:'forbidden odd run in rational code',valuationBound:g+p+1n,prefix:word.join('')};
    word.push(t.w);p+=t.p;
    const zz=moveState(z,t.w,q);
    if(!zz)return {kind:'bounded',reason:'nonintegral virtual intercept',valuationBound:g+p,prefix:word.join('')};
    z=zz;n=t.n;
  }
  const start=seen.get(n.toString()),before=states[start],p0=weights[start],period=word.slice(start),t=p-p0,P=1n<<t;
  let Q=0n,S=0n,wgt=0n;
  for(const w of period){if(w==='F'){Q+=3n<<wgt;wgt+=2n;S+=6n;}else{wgt++;S++;}}
  if(z.x1!==before.x1||z.y1!==before.y1)throw Error('coefficient period mismatch');
  const dx=z.x0-before.x0,dy=z.y0-before.y0,DN=7n*q*S,E=(P-1n)*dy-Q*DN;
  if(dx+dy!==DN)throw Error('rank drift mismatch');
  if(E!==0n){const j=v2(E)/t+1n;return {kind:'bounded',reason:'nonresonant periodic intercept drift',valuationBound:g+p0+(j+1n)*t,preperiod:word.slice(0,start).join(''),period:period.join(''),error:E};}
  // Drift must be integral at every intermediate phase. Two periods suffice.
  const phases=[];
  for(let i=0;i<start;i++)phases.push({...states[i],dx:0n,dy:0n});
  let zz=z;
  for(let j=0;j<period.length;j++){
    const old=states[start+j];
    phases.push({...old,dx:zz.x0-old.x0,dy:zz.y0-old.y0});
    const next=moveState(zz,period[j],q);
    if(!next)return {kind:'bounded',reason:'nonintegral intermediate period drift',valuationBound:g+p+wgt,preperiod:word.slice(0,start).join(''),period:period.join('')};
    zz=next;
  }
  if(zz.x0-z.x0!==dx||zz.y0-z.y0!==dy)throw Error('drift mismatch');
  // Recover unscaled parity: B contributions vanish modulo 2^(v2(q)+1)
  // throughout a sufficiently deep (but finite) guard window.
  const e=v2(q),m=1n<<e;
  let cls={r:0n,m:1n},driftOK=true;
  for(const ph of phases){
    if(ph.dx%m||ph.dy%m)driftOK=false;
    cls=intersect(cls,congruence(ph.x1,ph.x0,e));
    cls=intersect(cls,congruence(ph.y1,ph.y0,e));
  }
  const allowed=[];
  if(cls&&driftOK){
    for(const k of [cls.r,cls.r+cls.m]){
      let ok=true;
      for(const ph of phases)for(const i of [0n,1n]){
        const X=(ph.x1*k+ph.x0+ph.dx*i)/m,Y=(ph.y1*k+ph.y0+ph.dy*i)/m;
        if((X+Y)%2n===0n&&Y%2n!==0n)ok=false;
      }
      if(ok)allowed.push(k);
    }
  }
  const maxPhaseDepth=p0+2n*t; // two periods witness divisibility and parity incompatibility
  if(!allowed.length)return {kind:'bounded',reason:'resonance incompatible with actual dyadic divisibility or phase',valuationBound:g+maxPhaseDepth,preperiod:word.slice(0,start).join(''),period:period.join('')};
  return {kind:'resonant',preperiod:word.slice(0,start).join(''),period:period.join(''),periodWeight:t,drift:[dx,dy],phaseResidues:allowed,phaseModulus:2n*cls.m,offClassValuationBound:g+maxPhaseDepth,additionalWindowLoss:e>5n?e-5n:0n};
}
module.exports={classify};
if(require.main===module){if(process.argv.length!==6)throw Error('usage: node affine_ray_resonance.cjs q r b1 b0');console.log(JSON.stringify(classify(...process.argv.slice(2)),(_,v)=>typeof v==='bigint'?v.toString():v,2));}
