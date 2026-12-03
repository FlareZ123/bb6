
const t="1RB0LF1RC1RA0RD0RE1LB---1LF0RB0LC1LA".match(/.../g);
const step=([q,l,r],opaque=false)=>{if(l[0]==="X"||(!l&&opaque))return null;let a=t[q*2+(l[0]==="1"?1:0)];if(a==="---")return null;const [b,d,s]=a,q2=s.charCodeAt(0)-65;if(d==="R"&&(r[0]==="X"||(!r&&opaque)))return null;return d==="R"?[q2,(r[0]||"0")+b+l.slice(1),r.slice(1)]:[q2,l.slice(1),b+r]};
const specs=[
  ["high",4,8,9,0,16,192,true],
  ["low0",6,0,4,9,8,109,false],
  ["low1",6,1,4,11,8,117,false],
  ["low2",6,2,10,0,12,364,false],
  ["low3",6,3,10,2,12,372,false],
  ["low4",6,4,5,13,16,315,false],
  ["low5",6,5,5,15,16,323,false],
  ["low6",6,6,11,4,20,556,false],
  ["low7",6,7,11,6,20,564,false],
];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const evalw=(w,n)=>w.map((p,i)=>i%2?p.repeat(n):p).join("");
const ev=(z,n)=>[z[0],evalw(z[1],n),evalw(z[2],n)];
function normw(w){let a=w.slice();for(let i=0;i+1<a.length;i+=2){while(a[i]&&a[i+1]&&a[i].at(-1)===a[i+1].at(-1)){let x=a[i].at(-1);a[i]=a[i].slice(0,-1);a[i+1]=x+a[i+1].slice(0,-1);a[i+2]=x+a[i+2]}}return a}
const norm=z=>[z[0],normw(z[1]),normw(z[2])];
function frames(w){let a=normw(w),out=[a];if(a.length===1)return out;while(a[2]&&a[1]&&a[2][0]===a[1][0]){let x=a[2][0];a=a.slice();a[0]+=x;a[1]=a[1].slice(1)+x;a[2]=a[2].slice(1);out.push(a)}return out}
function pop(w){if(w[0][0]==="X"||(!w[0]&&w.length>1))return null;return [w[0][0]||"0",[w[0].slice(1),...w.slice(1)]]}
function push(w,s){return [s+w[0],...w.slice(1)]}
function ps([q,l,r]){let x=pop(l);if(!x)return null;let a=t[q*2+(x[0]==="1"?1:0)];if(a==="---")return null;let [b,d,s]=a,q2=s.charCodeAt(0)-65;if(d==="L")return [q2,x[1],push(r,b)];let y=pop(r);if(!y)return null;return [q2,push(x[1],y[0]+b),y[1]]}
function tr(z,k){let a=[z];for(let i=0;i<k;i++){z=step(z);if(!z)throw Error("query "+i);a.push(z)}return a}

function solveSpec(spec){
  const [name,n,m,n2,m2,A,B,high]=spec;
  const start=[0,["001"],["10".repeat(n),"10","1".repeat(m)+(high?"X":"")]];
  const goal=[0,["001"],high?["10".repeat(n2),"10","X"]:["10".repeat(n2)+"1".repeat(m2),"11",""]];
  const T=tr(ev(start,0),B),U=tr(ev(start,1),B+A);
  if(!eq(T.at(-1),ev(goal,0))||!eq(U.at(-1),ev(goal,1)))throw Error("bad endpoints "+name);
  const memo=new Set();let visits=0,maxb=0,maxa=0;
function aligned(z,b,a){return b<=B&&a<=A&&eq(ev(z,0),T[b])&&eq(ev(z,1),U[b+a])}

function* moves(b,a,z){
  const lf=frames(z[1]),rf=frames(z[2]);
  if(b<B){const f=[z[0],lf.at(-1),rf.at(-1)],g=ps(f);if(g&&aligned(g,b+1,a))yield {b:b+1,a,z:g,edge:{kind:"step",f,g}}}
  if(a<A)for(let side=1;side<=2;side++){
    for(let s of (side===1?lf:rf)){
      if(s.length===1||s[0].length>16)continue;
      let [p,I,...tail]=s;
      for(let o of (side===1?rf:lf)){
        for(let j=0;j<=Math.min(16,o[0].length);j++){
          let op=o[0].slice(0,j),ot=[o[0].slice(j),...o.slice(1)];
          let c=side===1?[z[0],p+I,op]:[z[0],op,p+I];
          for(let k=1;k<=Math.min(150,A-a);k++){
            c=step(c,true);if(!c)break;
            if(c[0]!==z[0]||c[side]!==p||!c[3-side].startsWith(op))continue;
            let O=c[3-side].slice(j);
            if(!O||O.length!==I.length)continue;
            let f=side===1?[z[0],s,o]:[z[0],o,s],g=side===1?[z[0],push(tail,p),[op,O,...ot]]:[z[0],[op,O,...ot],push(tail,p)];
            if(aligned(g,b,a+k))yield {b,a:a+k,z:g,edge:{kind:"sweep",f,g,k,side,p,I,tail,op,O,ot}};
          }
        }
      }
    }
  }
}
function solve(){
let st=[{b:0,a:0,z:start,it:null}],path=null;
while(st.length){
  let u=st.at(-1);
  if(u.b===B&&u.a===A&&eq(norm(u.z),norm(goal))){path=st.slice(1).map(x=>x.edge);break}
  if(!u.it){
    let key=u.b+"|"+u.a+"|"+JSON.stringify(norm(u.z));if(memo.has(key)){st.pop();continue}
    memo.add(key);visits++;maxb=Math.max(maxb,u.b);maxa=Math.max(maxa,u.a);if(visits>150000)break;
    u.it=moves(u.b,u.a,u.z);
  }
  let nx=u.it.next();if(nx.done)st.pop();else st.push({...nx.value,it:null});
}
return {path,visits,maxb,maxa,last:st.at(-1)?.z};
}



  return {spec,start,goal,...solve()};
}
