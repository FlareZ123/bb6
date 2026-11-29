/* Discovery only: shared-prefix canonical enumeration. Must match enumerate_canon.cpp, which independently regenerates the exact roster. `f` supplies parse/show from discover_compact.js. */
function enumerateShared(table){
 const L=1000,O=1024,W=2048,bits=Array.from({length:W},(_,i)=>1n<<BigInt(i)),below=bits.map(b=>2n*b-1n),mask=(1n<<BigInt(W))-1n,above=bits.map(b=>mask^(b-1n));
 const p=f.parse(table),opens=[],hs=[],ts=[],qs=[],prev=Array.from({length:6},()=>[]);let nodes=0,maxScore=-1,maxWitness=null;
 function delay(p,state=0,seen=1){let best=[];for(let q=0;q<6;q++)if(!(seen>>q&1)){let a=p[2*q];if(a===-1||(a>=0&&a<12&&a%6===state)){let path=[q,...delay(p,q,seen|(1<<q))];if(path.length>best.length)best=path}}return best}
 function record(n,s){let pp=p.slice();pp[s]=-2;let path=delay(pp),score=n+1+path.length;if(score>maxScore){maxScore=score;maxWitness={n,slot:s,delay:path.length,delayPath:path,table:pp.map(m=>m===-2?'HHH':m<0?'---':(m>=12?'1':'0')+(m%12>=6?'R':'L')+String.fromCharCode(65+m%6)).join('').match(/.{6}/g).join('_')}}}
 function truncate(n){while(qs.length>n){let q=qs.pop();hs.pop();ts.pop();prev[q].pop()}}
 function visit(n0,q,h,t){nodes++;let n=n0;for(;n<=L;n++){let s=2*q+Number((t>>BigInt(h))&1n);if(p[s]<0){record(n,s);if(p.filter(x=>x<0).length>1){let cut=2;for(let i=0;i<12;i++)if(p[i]>=0)cut=Math.max(cut,Math.floor(i/2)+1,p[i]%6+1);for(let i=0;i<24;i++)if(i%6<=cut){p[s]=i;visit(n,q,h,t);truncate(n)}p[s]=-1}return}
 let low=h,high=h,i=n-1,pr=prev[q];for(let a=pr.length-1;a>=0;a--){let j=pr[a];if(n-j>256)break;while(i>=j){let x=hs[i--];if(x<low)low=x;if(x>high)high=x}let d=h-hs[j];if(d>=0&&((ts[j]^(t>>BigInt(d)))&above[low])===0n)return;if(d<=0&&((ts[j]^(t<<BigInt(-d)))&below[high])===0n)return}
 hs.push(h);ts.push(t);qs.push(q);pr.push(n);let a=p[s];if(a>=12)t|=bits[h];else t&=~bits[h];h+=a%12>=6?1:-1;q=a%6
 }opens.push([opens.length,f.show(p)])}
 visit(0,0,O,0n);return {nodes,openCount:opens.length,opens,maxScore,maxWitness}
}
