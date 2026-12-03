// Exact strict ideal-cycle search for #746 grouped valuation words.
// Usage: node ideal_rotation_witness.mjs [maxPeriod a:m a:m ...]
// With no arguments, run the five examples. Floating point is used only
// to select candidate group parameters in examples; all checks are BigInt.
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");return d<0n?[-n,-d]:[n,d];}

function cmp(a,b){const x=a[0]*b[1]-b[0]*a[1];return x<0n?-1:x>0n?1:0;}

function floor(a){return a[0]>=0n?a[0]/a[1]:-((-a[0]+a[1]-1n)/a[1]);}

function addZ(q,z){return Q(q[0]+z*q[1],q[1]);}

function qmul(a,b){return Q(a[0]*b[0],a[1]*b[1]);}

function qreflect(q){return Q(q[1]-q[0],q[1]);}

function dy(n,e=0){return [BigInt(n),e];}

function da(a,b){let e=Math.max(a[1],b[1]);return dy((a[0]<<BigInt(e-a[1]))+(b[0]<<BigInt(e-b[1])),e);}

function dn(a){return dy(-a[0],a[1]);}

function ds(a,b){return da(a,dn(b));}

function dm(a,b){return dy(a[0]*b[0],a[1]+b[1]);}

function dq(a){return Q(a[0],1n<<BigInt(a[1]));}

function dr(a,b){const k=a[1]-b[1];return k>=0?Q(a[0],b[0]<<BigInt(k)):Q(a[0]<<BigInt(-k),b[0]);}

function group(a,m){if(!Number.isSafeInteger(a)||a<1||!Number.isSafeInteger(m)||m<0)throw Error("bad group");const R=3n**BigInt(a),d=R.toString(2).length-1-a,E=a+m+1+d,T=(1n<<BigInt(E+1))-((1n<<BigInt(m+2))-1n)*R;const t=Q(T,R);if(cmp(t,Q(1))>=0)throw Error("invalid positive-group seam");return {a,m,d,E,R,T,t,split:T>0n};}

function coeff(g,high){let e=g.E+(high?1:0);return {r:dy(g.R,e),ct:dy(g.T,e)};}

function at(p,x){const e=Math.max(p.A[1],p.B[1]);return Q((p.A[0]*x[0]<<BigInt(e-p.A[1]))+(p.B[0]*x[1]<<BigInt(e-p.B[1])),x[1]<<BigInt(e));}

function cutAt(p,y){const k=p.A[1]-p.B[1],n=(y[0]<<BigInt(p.B[1]))-p.B[0]*y[1],d=y[1]*p.A[0];return k>=0?Q(n<<BigInt(k),d):Q(n,d<<BigInt(-k));}

function append(pieces,g){const out=[];for(const p of pieces){const lo=at(p,p.l),hi=at(p,p.h),cuts=[p.l,p.h];for(let j=floor(lo);j<=floor(hi);j++){for(const y of g.split?[Q(j),addZ(g.t,j)]:[Q(j)])if(cmp(lo,y)<0&&cmp(y,hi)<0)cuts.push(cutAt(p,y));}cuts.sort(cmp);for(let i=0;i+1<cuts.length;i++){const l=cuts[i],h=cuts[i+1];if(cmp(l,h)>=0)continue;const mid=Q(l[0]+h[0],l[1]+h[1]),y=at(p,mid),j=floor(y),high=!g.split||cmp(y,addZ(g.t,j))>0,{r,ct}=coeff(g,high);out.push({l,h,A:dm(r,p.A),B:da(ds(dm(r,ds(p.B,dy(j))),ct),dy(j+1n))});}}return out;}

function displacement(p,x){return at({A:ds(p.A,dy(1)),B:p.B},x);}

function fracStep(p,g,high){const {r,ct}=coeff(g,high);return {A:dm(r,p.A),B:da(ds(dm(r,p.B),ct),dy(high?0:1))};}

function verify(gs,bits){let p={A:dy(1),B:dy(0)};for(let i=0;i<bits.length;i++)p=fracStep(p,gs[i%gs.length],bits[i]===1);const x=dr(p.B,ds(dy(1),p.A));p={A:dy(1),B:dy(0)};for(let i=0;i<bits.length;i++){const g=gs[i%gs.length],e=bits[i],y=at(p,x);if(cmp(y,Q(0))<=0||cmp(y,Q(1))>=0||(!e&&(!g.split||cmp(y,g.t)>=0))||(e&&cmp(y,g.t)<=0))return null;p=fracStep(p,g,e===1);}return cmp(at(p,x),x)===0?x:null;}

function witness(gs,maxB=32){let pieces=[{l:Q(0),h:Q(1),A:dy(1),B:dy(0)}],maxPieces=1;for(let b=1;b<=maxB;b++){for(const g of gs){pieces=append(pieces,g);maxPieces=Math.max(maxPieces,pieces.length);}if(pieces.length>1+2*b*gs.length)throw Error("piece bound");for(const p of pieces){const lo=displacement(p,p.h),hi=displacement(p,p.l),z=floor(lo)+1n;if(cmp(Q(z),hi)>=0)continue;const x=dr(ds(p.B,dy(z)),ds(dy(1),p.A));if(cmp(x,p.l)<=0||cmp(x,p.h)>=0)throw Error("root not strict");let part={A:dy(1),B:dy(0)},bits=[];for(let i=0;i<b*gs.length;i++){const g=gs[i%gs.length],y=at(part,x),e=cmp(y,g.t)>0?1:0;if(cmp(y,g.t)===0)throw Error("seam root");bits.push(e);part=fracStep(part,g,e===1);}const v=verify(gs,bits);if(!v||cmp(v,x)!==0||bits.reduce((n,e)=>n+BigInt(e),0n)!==z)throw Error("independent witness verification failed");return {period:b,shift:z.toString(),bits:bits.join(""),maxPieces};}}return {period:null,maxPieces};}

function near(q){const a=q[0],b=q[1],scale=10n**8n;return Number(a*scale/b)/Number(scale);}

function findGroup(m,lo,hi,start=5000,limit=250000,reflect=false){for(let a=start;a<limit;a++){const f=a*Math.log2(3)-Math.floor(a*Math.log2(3)),t=2**(m+2-f)-2**(m+2)+1,v=reflect?1-t:t;if(v<near(lo)-1e-8||v>near(hi)+1e-8)continue;const g=group(a,m),w=reflect?qreflect(g.t):g.t;if(g.split&&cmp(w,lo)>0&&cmp(w,hi)<0)return g;}throw Error("no candidate found");}

function test(){let tests=[];for(const [m,n,upper] of [[0,0,false],[2,3,false],[1,2,true],[3,4,true]]){const R=upper?Q(1,1n<<BigInt(m+1)):Q(1,(1n<<BigInt(m+2))-1n),S=upper?Q(1,1n<<BigInt(n+1)):Q(1,(1n<<BigInt(n+2))-1n),lo=upper?Q(1,2):Q(1,3),hi=upper?Q(7,12):Q(1,2);const x=findGroup(m,qmul(S,lo),qmul(S,hi),5000,250000,upper),y=findGroup(n,qmul(R,lo),qmul(R,hi),x.a+1,250000,upper);const w=witness([x,y],8);if(w.period!==3)throw Error("family should have 3-cycle");tests.push({type:upper?"upper box":"lower box",groups:[[x.a,m],[y.a,n]],seams:[near(x.t),near(y.t)],...w});}const x=findGroup(0,Q(89,1000),Q(91,1000),5000),y=findGroup(0,Q(131,2000),Q(133,2000),x.a+1);tests.push({type:"middle-image crossing",groups:[[x.a,0],[y.a,0]],seams:[near(x.t),near(y.t)],...witness([x,y],20)});return tests;}
if(process.argv.length===2) console.log(JSON.stringify(test(),null,2));
else {const [, , b, ...args]=process.argv; const gs=args.map(s=>{const [a,m]=s.split(":").map(Number);return group(a,m);});if(!gs.length)throw Error("provide groups a:m"); console.log(JSON.stringify(witness(gs,Number(b)),null,2));}
