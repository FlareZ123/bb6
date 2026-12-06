// Exact-word pushdown saturation for P111. The generated certificate is
// independent of the search algorithm: Lean checks every rewrite and edge.
// node generate_p111_cert.js > F22P111WordCert.lean
const rules=[["000",["ret","001"]],["001",["ret","011"]],["010",["pushF","1",2]],["0110",["ret","0100"]],["1000",["ret","1001"]],["1001",["ret","1011"]],["1010",["pushF","1",3]],["10110",["ret","10100"]],["11000",["pushF","1001",4]],["11001",["pushF","1011",4]],["11010",["pushF","1",7]],["110110",["pushF","10100",4]],["0111",["bad"]],["10111",["bad"]],["110111",["bad"]],["111000",["pushF","1001",8]],["111001",["pushF","1011",8]],["111010",["pushF","1",9]],["1110110",["pushF","10100",8]],["1110111",["bad"]],["1111",["bad"]]];
const trie=[{}];for(const [p,a] of rules){let n=0;for(const b of p){if(trie[n][b]===undefined){trie[n][b]=trie.length;trie.push({})}n=trie[n][b]}trie[n].rule=a}
const frames=["010","1010","00","100","0","0100","N1","N100","10","N100_10"]; 
const ract=f=>f<6?["ret",frames[f]]:f===6?["pushF","1",5]:f===7?["pushF","100",4]:f===8?["ret","10"]:f===9?["pushF","100",8]:["call","10"];
const rle=(x,f)=>!x.length||x[0][0]!==f?[[f,1],...x.slice(0,1)]:[[f,Math.min(x[0][1]+1,3)],...x.slice(1)];
const ds=[[]],di=new Map([["[]",0]]),de=[new Map([["10,0",[10,0]]])],dp=[Array(10).fill(null)],wait=[[]];
const edges=new Map(),eps=new Map(),active=new Set(),todo=[],parseQ=[],retQ=[],seen=new Set(),wwait=new Map();
const get=(m,p,init)=>{if(!m.has(p))m.set(p,init());return m.get(p)};
const ctrl=(mode,d)=>"C:"+mode+":"+d,I=(q,p)=>"I:"+q+":"+p,B="B",F="F";
const E=p=>get(edges,p,()=>new Map()),W=p=>get(wwait,p,()=>[]);
let nc=0;
function add(p,a,s){let k=a+"|"+s;if(!E(p).has(k)){E(p).set(k,[a,s]);todo.push([p,a,s]);nc++}}
function addEps(q,s){let es=get(eps,s,()=>new Set());if(!es.has(q)){es.add(q);for(const [a,t] of E(s).values())add(q,a,t)}}
function pushword(q,w,s){if(!w){addEps(q,s);return}for(let i=0;i<w.length;i++)add(i?I(q,w.slice(0,i)):q,+w[i],i+1<w.length?I(q,w.slice(0,i+1)):s)}
function pushframe(d,f){if(dp[d][f]===null){let x=rle(ds[d],f),k=JSON.stringify(x);if(!di.has(k)){di.set(k,ds.length);ds.push(x);de.push(new Map());dp.push(Array(10).fill(null));wait.push([])}dp[d][f]=di.get(k)}let q=dp[d][f],k=f+","+d;if(!de[q].has(k)){de[q].set(k,[f,d]);for(const p of wait[q])retQ.push([p,f,d])}return q}
function act(d,a,s){if(a[0]==="bad")throw Error("bad "+d+" "+s);if(a[0]==="ret")pushword(ctrl(1,d),a[1],s);if(a[0]==="call")pushword(ctrl(0,d),a[1],s);if(a[0]==="pushF")pushword(ctrl(0,pushframe(d,a[2])),a[1],s)}
function parser(p,n,s){let k=p+"|"+n+"|"+s;if(!seen.has(k)){seen.add(k);parseQ.push([p,n,s])}}
function child(p,n,a,s){let v=trie[n][a===2?0:a];if(v===undefined)throw Error("trie");parser(p,v,a===2?B:s)}
add(B,2,F);pushword(ctrl(0,0),"10001",B);
let ti=0,pi=0,ri=0;
while(ti<todo.length||pi<parseQ.length||ri<retQ.length){if(nc+seen.size>1000000)throw Error("cap");
 if(ri<retQ.length){let [p,f,d]=retQ[ri++];act(d,ract(f),p);continue}
 if(pi<parseQ.length){let [p,n,s]=parseQ[pi++],d=+p.split(":")[2];let a=trie[n].rule;if(a)act(d,a,s);else{W(s).push([p,n]);for(let [b,t] of E(s).values())child(p,n,b,t)}continue}
 let [p,a,s]=todo[ti++];if(p.startsWith("C:")&&!active.has(p)){active.add(p);let [,m,d]=p.split(":").map(Number);if(m===0)parser(p,0,p);else{wait[d].push(p);for(let [f,e] of de[d].values())retQ.push([p,f,e])}}
 for(let q of get(eps,p,()=>new Set()))add(q,a,s);
 for(let [q,n] of W(p))child(q,n,a,s);
}
let labels=Array.from({length:ds.length*3},(_,i)=>ctrl(i%3,Math.floor(i/3)));labels.push(B);
let nodes=new Set([...edges.keys(),...Array.from(edges.values()).flatMap(m=>Array.from(m.values(),x=>x[1]))]);const known=new Set(labels);labels.push(...Array.from(nodes).filter(p=>p!==F&&!known.has(p)).sort());
let ids=new Map(labels.map((p,i)=>[p,i]));
let rows=labels.map(p=>{let e=Array.from(E(p).values());return [e.filter(x=>x[0]===0).map(x=>ids.get(x[1])).sort((a,b)=>a-b),e.filter(x=>x[0]===1).map(x=>ids.get(x[1])).sort((a,b)=>a-b),e.some(x=>x[0]===2)]});
let pops=de.map(m=>Array.from(m.values()).sort((a,b)=>a[0]-b[0]||a[1]-b[1]));
let blank=ids.get(B);
const ed=(p,b)=>[...rows[p][b],...(b===0&&rows[p][2]?[blank]:[])];
const walk=(p,w)=>{let s=new Set([p]);for(let b of w)s=new Set([...s].flatMap(q=>ed(q,+b)));return [...s]};
const sub=(t,s)=>(!rows[s][2]||rows[t][2])&&[0,1].every(b=>ed(s,b).every(q=>ed(t,b).includes(q)));
const carry=(q,w,s)=>walk(q,w).some(t=>sub(t,s));
function checkAct(d,a,s){if(a[0]==="bad")return false;if(a[0]==="ret")return carry(3*d+1,a[1],s);if(a[0]==="call")return carry(3*d,a[1],s);let e=dp[d][a[2]];return e!==null&&pops[e].some(([f,g])=>f===a[2]&&g===d)&&carry(3*e,a[1],s)}
for(let d=0;d<ds.length;d++){
 for(let [p,a] of rules)if(!walk(3*d,p).every(s=>checkAct(d,a,s)))throw Error("call check "+d+" "+p);
 if(active.has(ctrl(1,d)))for(let [f,e] of pops[d])if(!checkAct(e,ract(f),3*d+1))throw Error("ret check "+d);
}
if(!walk(0,"10001").some(q=>rows[q][2]))throw Error("entry");
const list=x=>"["+x.join(",")+"]";
const rowstr=([z,o,t])=>"⟨"+list(z)+","+list(o)+","+t+"⟩";
const popstr=x=>list(x.map(([f,d])=>"("+f+","+d+")"));
const pushstr=x=>"(fun f => ("+list(x.map(e=>e===null?"none":"some "+e))+")[f]?.join)";
const bt=(xs,render,a=0,b=xs.length)=>{if(b-a===1)return render(xs[a]);const mid=Math.floor((a+b)/2);return "(if n < "+mid+" then "+bt(xs,render,a,mid)+" else "+bt(xs,render,mid,b)+")"};
const fn=(name,ty,xs,render,def)=>"def "+name+" (n : Nat) : "+ty+" := if n < "+xs.length+" then "+bt(xs,render)+" else "+def;
let out=["import F22P111WordSafety","namespace BB6.Agent10F22P111WordSafety","set_option maxHeartbeats 0","set_option maxRecDepth 100000","",fn("certNfa","Row",rows,rowstr,"⟨[],[],false⟩"),fn("certPops","List (Nat × Nat)",pops,popstr,"[]"),fn("certPushes","Nat → Option Nat",dp,pushstr,"fun _ => none"),"def cert : Cert := ⟨certNfa,certPops,certPushes,"+ds.length+","+blank+"⟩","theorem blankOK : term cert cert.blank = true := by decide +kernel","theorem initOK : acceptB cert 0 [true,false,false,false,true] = true := by decide +kernel","theorem popEndOK : (10,0) ∈ pop cert 0 := by decide +kernel","theorem descSize : cert.size = "+ds.length+" := rfl"];
// Individual kernel reductions and a balanced proof of the universal range.
for(let d=0;d<ds.length;d++)out.push("theorem check"+d+" : checkDesc cert "+d+" = true := by decide +kernel");
function proof(a,b){if(b-a===1)return "  have he : d = "+a+" := by omega\n  subst d\n  exact check"+a+"\n";let m=Math.floor((a+b)/2);return "  by_cases h"+a+"_"+b+" : d < "+m+"\n  ·\n"+proof(a,m).split("\n").filter(x=>x).map(x=>"  "+x).join("\n")+"\n  ·\n"+proof(m,b).split("\n").filter(x=>x).map(x=>"  "+x).join("\n")+"\n"}
out.push("theorem checked : Checked cert := by\n  intro d hd\n  rw [descSize] at hd\n"+proof(0,ds.length),"#print axioms checked","end BB6.Agent10F22P111WordSafety","");
console.log(out.join("\n"));
