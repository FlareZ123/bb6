// Exact return recurrence for frozen Raw44 B1=0LB leaf 194.
function trim(w){return w.replace(/0+$/,"")}

function macro(L,R){let s=R+"00000";if(s.startsWith("00")){let l=(L.match(/^1*/)||[""])[0].length;return [trim(L.slice(l+1)),trim("0".repeat(l)+"111"+R.slice(2)),5+l,"00"]}if(s.startsWith("01"))return [trim("1"+L),trim("1"+R.slice(2)),3,"01"];if(s.startsWith("10"))return [null,null,2,"10"];for(const [p,a,b,c] of [["1100","1101","",4],["1101","1","000",7],["11110","10101","",5],["11111","101","00",7],["11100","101","11",7],["11101","101","01",7]])if(s.startsWith(p))return [trim(a+L),trim(b+R.slice(p.length)),c,p];throw Error(s)}

function primitive(L,R){let t=new Map;for(let i=0;i<L.length;i++)if(L[i]==="1")t.set(-i-1,1);for(let i=0;i<R.length;i++)if(R[i]==="1")t.set(i+1,1);let h=0,q="B",n=0;const T={A:["1RB","0RF"],B:["1RC","0LB"],C:["0RD","0RE"],D:["1LD","1LB"],E:[null,"1RA"],F:["1RD","1RB"]};do{let a=T[q][t.get(h)||0];if(!a)return [null,null,n,"10"];if(a[0]==="1")t.set(h,1);else t.delete(h);h+=a[1]==="R"?1:-1;q=a[2];n++;if(n>10000)throw Error("loop")}while(q!=="B"||t.has(h));let lo=h,hi=h;for(let k of t.keys()){lo=Math.min(lo,k);hi=Math.max(hi,k)}let l="",r="";for(let i=h-1;i>=lo;i--)l+=t.has(i)?"1":"0";for(let i=h+1;i<=hi;i++)r+=t.has(i)?"1":"0";return [trim(l),trim(r),n]}

function check(){let count=0;for(let i=0;i<128;i++)for(let j=0;j<256;j++){let L=trim(i.toString(2).padStart(7,"0")),R=trim(j.toString(2).padStart(8,"0"));let x=macro(L,R),y=primitive(L,R);if(JSON.stringify(x.slice(0,3))!==JSON.stringify(y.slice(0,3)))throw Error(JSON.stringify({L,R,x,y}));count++}return count}

function run(n){let L="1",R="",steps=1n,stats={};for(let k=0;k<n;k++){let [l,r,c,p]=macro(L,R);stats[p]=(stats[p]||0)+1;steps+=BigInt(c);if(p==="10")return {k,steps:String(steps),hazard:true,L,R,stats};L=l;R=r}return {n,steps:String(steps),hazard:false,Llen:L.length,Rlen:R.length,stats}}
if(require.main===module){console.log("checked",check(),"short configurations");console.log(run(Number(process.argv[2]||100000)))}
module.exports={macro,primitive,check,run};
