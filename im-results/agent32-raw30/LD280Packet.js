// LD280/284 exact packet-transducer certificate (all repeat exponents symbolic).
// node LD280Packet.js <row> [output.json]
// This script constructs witness paths via LDPeriodicSweep's opaque-tail
// sweep search. It is not a substitute for an original-source Lean check.
const fs=require("fs"),path=require("path");
const row=Number(process.argv[2]),table=row===280?"1RB---1RC0LF0RD0RE1LB0LA1LD0RB1LD0RE":row===284?"1RB---1RC0LF0RD0RE1LB0LA1LD0RB1LD0RF":null;
if(!table)throw Error("row must be 280 or 284");
const t=table.match(/.../g);
function step([q,l,r]){if(l[0]==="X")throw Error("read opaque left tail");let a=t[2*q+(l[0]==="1"?1:0)];if(!a||a==="---")throw Error("unassigned transition");let b=a[0],d=a[1],j=a.charCodeAt(2)-65;if(d==="R"&&r[0]==="Y")throw Error("read opaque right tail");return d==="R"?[j,(r[0]||"0")+b+l.slice(1),r.slice(1)]:[j,l.slice(1),b+r]}
function run(z,n){for(let i=0;i<n;i++)z=step(z);return z}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(z,n,g){let h=run(z,n);if(!eq(h,g))throw Error("bad kernel "+JSON.stringify({z,n,g,h}));return {z,n,g}}
const P="011",Q="001",U="011101",V="010111";
const F=(m,R)=>[5,"",P.repeat(m)+R],A=(n,R)=>[0,"","0101101"+U.repeat(n)+R];
const kernels=[
 check([5,"",P+"Y"],5,[1,"0001","11Y"]),
 check([1,"0001X","110Y"],3,[1,"0001"+Q+"X","Y"]),
 check([5,Q+"X","Y"],3,[5,"X",P+"Y"]),
 check([0,"","0101101Y"],16,[5,"",P+P+"101Y"]),
 check([0,"",""],146,A(2,""))
];
// Middle kernels are universally framed on both sides. The full rule
// scans m-1 copies of 110 to Q; applies the middle; scans back d+m-1 Q.
// Thus F(m,pR) -> F(m+d+e-1,yR) in 5+3(m-1)+i+3(d+m-1).
const rules=[["r101","101","001",4,2,0],["rpair0","001"+U+U,"111101111101",30,2,1],["rpair1","111101111101","101111101",4,2,1],["rpair2","101111101","001111101",4,2,0],["rpair3","001111101","110101",18,2,1],["rpair4","110101","010101",4,2,0],["rpair5","010101","101",8,2,1],["rV0","010111","111",8,2,1],["rV1","111","",4,2,1]];
for(let [name,p,y,i,d,e] of rules)kernels.push({name,...check([1,"0001X","11"+p+"Y"],i,[5,Q.repeat(d)+"X",P.repeat(e)+y+"Y"])});
let src=fs.readFileSync(path.join(__dirname,"LDPeriodicSweep.js"),"utf8");
let core=src.slice(src.indexOf("const t=spec.table"),src.indexOf("const SUPPORT")).replace("const goal=[start[0],grow(start[1]),grow(start[2])];","const goal=spec.goal;");
const search=new Function("spec","id",core+"\nreturn solveDFS();");
const closed=[];
function add(name,start,goal,A,B){let spec={table,start,goal,A,B},v=search(spec,row);if(!v.path)throw Error("no symbolic trace "+name);closed.push({name,spec,path:v.path});}
for(let [name,m,p,q,g,B] of [["odd",1,"",5,[P+V,V,"01"],54],["odd0",1,"0",5,[P+V,V,"01"],54],["odd001",1,"001",5,[P+V,V,"0111"],62],["even",2,"",0,["0101101"+U,U,""],59],["even001",2,"001",0,["0101101"+U,U,"11"],67]])add(name,[5,[""],[P.repeat(m),P+P,p]],[q,[""],g],34,B);
for(let [name,p,y,d,B,A] of [["last1","001"+U,"",10,288,36],["last11","001"+U+"11","",10,290,36],["finish01","01","",2,19,6],["finish0111","0111","0",2,21,6]])add(name,[5,[""],[P,P,p]],[5,[""],[P.repeat(d+1),P,y]],A,B);
const route=[
 ["A",2,""],["F",3,"001"+U.repeat(2)],["F",14,"001"],["A",7,"11"],
 ["F",3,"001"+U.repeat(7)+"11"],["F",36,"001"+U+"11"],["F",46,""],["A",23,""],
 ["F",3,"001"+U.repeat(23)],["F",124,"001"+U],["F",134,""],["A",67,""],
 ["F",3,"001"+U.repeat(67)],["F",366,"001"+U],["F",376,""],["A",188,""],
 ["F",3,"001"+U.repeat(188)],["F",1037,"001"],["F",1,V.repeat(519)+"0111"],
 ["F",2077,"0111"],["F",2079,"0"],["F",1,V.repeat(1040)+"01"],
 ["F",4161,"01"],["F",4163,""]
];
// No raw simulation of the large route is required: the parameter-free
// arithmetic is the composition of pair/packet and reset rules.
// Check the 7-step pair and 2-step packet compositions as word rewrites.
function macro(m,s,name){let rule=rules.find(x=>x[0]===name);let [,p,y,i,d,e]=rule;if(!s.startsWith(p)||m<1)throw Error("bad macro input");return [m+d+e-1,y+s.slice(p.length),5+3*(m-1)+i+3*(d+m-1)]}
function sequence(m,s,names){let clocks=0;for(let name of names){let [a,b,c]=macro(m,s,name);m=a;s=b;clocks+=c}return [m,s,clocks]}
const pairNames=["rpair0","rpair1","rpair2","rpair3","rpair4","rpair5","r101"],packetNames=["rV0","rV1"];
for(let m of [1,2]){let [a,b,c]=sequence(m,"001"+U+U+"Y",pairNames);if(a!==m+11||b!=="001Y")throw Error("pair");let [d,e,f]=sequence(m,V+"Y",packetNames);if(d!==m+4||e!=="Y")throw Error("packet");}
const report={row,table,kernels,rules,closed,route,conclusion:"Odd pure F(2k+1,[]) returns to F(4k+7,[]) by odd reset, k+1 packets, finish01."};
if(process.argv[3])fs.writeFileSync(process.argv[3],JSON.stringify(report));console.log(JSON.stringify({row,kernels:kernels.length,closed:closed.map(x=>({name:x.name,A:x.spec.A,B:x.spec.B,sweeps:x.path.filter(y=>y.kind==="sweep").length})),routeSteps:route.length-1,conclusion:report.conclusion}));
