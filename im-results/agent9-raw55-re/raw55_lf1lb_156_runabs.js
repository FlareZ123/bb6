// Run-list abstraction for exact Raw55 LF1LB leaf 156. Discovery only until source replay.
function runDfa(p){
 const {k=2,periods=[],c=2,m=1,tail=0,long=false}=typeof p==="number"?{k:p}:p;
 const words=[[]],tails=[[]],flags=[false],ids=new Map([["| |0",0]]),delta=[new Map()];
 function normalize(v){let changed=true;while(changed){changed=false;outer:for(let i=0;i<v.length;i++)for(let q of periods){let end=i+q*(c+m);if(end>v.length)continue;let ok=true;for(let j=i+q;j<end;j++)if(v[j]!==v[i+(j-i)%q]){ok=false;break}if(ok){v=v.slice(0,i).concat(v.slice(i+m*q));changed=true;break outer}}}return v}
 function push(i,b){let j=delta[i].get(b);if(j!==undefined)return j;let v=normalize([b,...words[i]]),f=long&&(flags[i]||v.length>k),t=tail?tails[i].length<tail?[b,...tails[i]]:tails[i]:[];v=v.slice(0,k);let key=v.join(",")+"| "+t.join(",")+"|"+(+f);j=ids.get(key);if(j===undefined){j=words.length;ids.set(key,j);words.push(v);tails.push(t);flags.push(f);delta.push(new Map())}delta[i].set(b,j);return j}
 return {push,words,tails,flags,delta,size:()=>words.length};
}
function solveRun(lp,rp,cap=300000,M=24){
 const base=M+1,H=2**20,Q=H*H,d=[runDfa(lp),runDfa(rp)],edges=[new Map(),new Map()],waiting=[new Map(),new Map()],seen=new Map(),todo=[],ev=[];
 let fail=null,limit=false,last=null;
 const list=(m,i)=>{let a=m.get(i);if(!a){a=[];m.set(i,a)}return a};
 const side=s=>(s===0||s===7||s>=200)?1:0;
 function add(s,l,r,from){if(fail||limit)return;const key=s*Q+l*H+r;if(seen.has(key))return;let st=[s,l,r,todo.length,from];seen.set(key,st[3]);todo.push(st);if(todo.length>cap||l>=H||r>=H)limit=true}
 function push(side,i,b){let j=d[side].push(i,b),es=list(edges[side],j);if(!es.some(e=>e[0]===b&&e[1]===i)){let e=[b,i];es.push(e);for(let st of list(waiting[side],j))ev.push([st,e])}return j}
 function Lpush(l,b){if(b>M||b<1){fail=["L-bound",b];return l}return push(0,l,b)}
 function Rpush(r,g,m){if(g<0||m<1||g>M||m>M){fail=["R-bound",g,m];return r}return push(1,r,g*base+m)}
 function apply(st,e){let [s,l,r]=st,sd=side(s),[b,i]=e;last={st,e};if(sd)r=i;else l=i;let g=b===0?Infinity:Math.floor(b/base),m=b%base;
 if(s===0){
   if(b===0){add(2,l,r,st[3]);return}
   if(g===0){if(m>=2){if(m>2)r=Rpush(r,0,m-2);l=Lpush(l,1);add(0,l,r,st[3])}else add(7,l,r,st[3]);return}
   if(g===1){add(100+m-1,l,r,st[3]);return}
   if(g===2||g===3){if(g===3&&m===1){fail=["halt"];return}if(m>1)r=Rpush(r,0,m-1);add(g+2,l,r,st[3]);return}
   r=Rpush(r,g-4,m);add(2,l,r,st[3]);return
 }
 if(s===1){if(b===0){l=Lpush(Lpush(l,2),1);add(0,l,r,st[3])}else if(b===1)add(6,l,r,st[3]);else add(300+b-2,l,r,st[3]);return}
 if(s>=2&&s<=6){const amount=[0,0,1,2,3,4,3][s];l=Lpush(l,b+amount);if(s===6)l=Lpush(l,1);add(s===2?1:0,l,r,st[3]);return}
 if(s===7){if(b!==0){if(g===0){fail=["invalid-gap"];return}r=Rpush(r,g-1,m)}add(3,l,r,st[3]);return}
 if(s>=100&&s<200){let mm=s-100;if(mm>0){r=Rpush(r,b,mm);add(1,l,r,st[3])}else add(200+b,l,r,st[3]);return}
 if(s>=200&&s<300){if(b!==0)r=Rpush(r,g+s-200,m);add(1,l,r,st[3]);return}
 if(s>=300){let gg=s-300;if(b!==0&&g===0)r=Rpush(r,gg,m+3);else{if(b!==0)r=Rpush(r,g,m);r=Rpush(r,gg,3)}add(1,l,r,st[3]);return}
 throw Error("phase");
 }
 edges[0].set(0,[[0,0]]);edges[1].set(0,[[0,0]]);add(0,0,0,-1);
 let i=0,j=0;while(!fail&&!limit&&(i<todo.length||j<ev.length)){if(j<ev.length){const [st,e]=ev[j++];apply(st,e);if(j===ev.length){ev.length=0;j=0}}else{let st=todo[i++],sd=side(st[0]),x=st[sd+1];list(waiting[sd],x).push(st);for(let e of list(edges[sd],x))ev.push([st,e])}}
 let trace=[];if(fail&&last){let st=last.st;for(let j=0;j<20&&st;j++){trace.push([st[0],d[0].words[st[1]],d[1].words[st[2]].map(b=>[Math.floor(b/base),b%base])]);st=todo[st[4]]}}
 return {status:fail?"fail":limit?"cap":"ok",states:todo.length,reason:fail,dfa:d.map(x=>x.size()),edges:edges.map(m=>[...m.values()].reduce((a,v)=>a+v.length,0)),trace};
}
module.exports={runDfa,solveRun};
