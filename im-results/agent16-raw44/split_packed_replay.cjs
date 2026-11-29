// Deterministic split certificate emitter. The JS preflight is not a Lean proof.
function generate(src,id){
 const assert=(b,s)=>{if(!b)throw Error(s)};
 const ns=`BB6Coverage.Agent16.Raw44Pump${id}Split`, pre=`Raw44Pump${id}Split`;
 const table=src.match(/def table : PartialMachine :=[\s\S]*?(?=\ndef initial)/)[0].trim();
 const tr={};for(const m of table.matchAll(/\|\s*(\d+),(true|false) => some \(some ⟨(true|false),(true|false),(\d+)⟩\)/g))tr[m[1]+(m[2]==="true"?"1":"0")]=[m[3]==="true"?"1":"0",m[4]==="true",+m[5]];
 const config=s=>{let m=s.match(/config (\d+) (\[[^\]]*\]) (\[[^\]]*\])/);assert(m,"config");return [+m[1],JSON.parse(m[2]),JSON.parse(m[3])]};
 const ini=config(src.match(/def initial : PZ := [^\n]+/)[0]);
 const asLean=z=>`config ${z[0]} ${JSON.stringify(z[1])} ${JSON.stringify(z[2])}`;
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pop=w=>{if(!w[0].length){if(w.length>1)throw Error("variable boundary");return ["0",[""]]}return [w[0][0],[w[0].slice(1),...w.slice(1)]]};
 const push=(w,s)=>[s+w[0],...w.slice(1)];
 function step(z,known=false){let [q,l,r]=z;if(known&&(!l[0].length))throw Error("unknown left");let [a,L]=pop(l);let mv=tr[q+a];assert(mv,"undefined transition");let [w,dir,next]=mv;if(dir){if(known&&!r[0].length)throw Error("unknown right");let [b,R]=pop(r);return [next,push(L,b+w),R]}return [next,L,push(r,w)]}
 function runOp(z,op){let [kind,n,k]=op,[q,l,r]=z;if(kind==="steps"){for(let i=0;i<n;i++)z=step(z);return [z,0,n]}let right=kind==="right";let [lp,L,rp,R,I]=right?[l[0].slice(0,n),[l[0].slice(n),...l.slice(1)],r[0],r.slice(2),r[1]]:[l[0],l.slice(2),r[0].slice(0,n),[r[0].slice(n),...r.slice(1)],l[1]];assert(typeof I==="string"&&L.length&&R.length,"sweep");let a=[q,[lp+(right?"":I)],[rp+(right?I:"")]];for(let i=0;i<k;i++)a=step(a,true);assert(a[0]===q,"state");let O=right?a[1][0].slice(lp.length):a[2][0].slice(rp.length);assert(eq(a,[q,[lp+(right?O:"")],[rp+(right?"":O)]]),"sweep output");return [right?[q,[lp,O,...L],push(R,rp)]:[q,push(L,lp),[rp,O,...R]],k,0]}
 let seg=[],z=ini,ta=0,tb=0, count=0;
 for(const m of src.matchAll(/def c(\d+) : Chunk := ⟨(\[[^\]]*\]), ⟨(config [^\n]+), (\d+), (\d+)⟩⟩/g)){
   assert(+m[1]===count++,"chunk index");const expected=config(m[3]);let a=0,b=0;
   for(const o of m[2].matchAll(/\.(steps|right|left) (\d+)(?: (\d+))?/g)){
     let ops=[];if(o[1]==="steps"){for(let rem=+o[2];rem>0;rem-=64)ops.push(["steps",Math.min(rem,64),0])}else ops.push([o[1],+o[2],+o[3]]);
     for(let op of ops){let [out,x,y]=runOp(z,op);seg.push({op,z:out,a:x,b:y});z=out;a+=x;b+=y}
   }
   assert(eq(z,expected)&&a===+m[4]&&b===+m[5],`chunk ${m[1]} mismatch`);ta+=a;tb+=b;
 }
 assert(count===(id===302?225:191),"chunk count");
 const norm=w=>{let out=[],carry="";for(let i=0;i<w.length-1;i+=2){let p=carry+w[i],b=w[i+1];carry="";while(p.length&&b.length&&p.at(-1)===b.at(-1)){let c=p.at(-1);p=p.slice(0,-1);b=c+b.slice(0,-1);carry=c+carry}out.push(p,b)}out.push(carry+w.at(-1));return out};
 const grow=w=>w.map((s,i)=>i%2===0&&i+1<w.length?s+w[i+1]:s);
 assert(z[0]===ini[0]&&eq(norm(z[1]),norm(grow(ini[1])))&&eq(norm(z[2]),norm(grow(ini[2]))),"norm");
 const entry=+src.match(/theorem entry : run0 table (\d+)/)[1];let e=[0,[""],[""]],entries=[];
 for(let i=0;i<entry;i+=100){let k=Math.min(100,entry-i);for(let j=0;j<k;j++)e=step(e);entries.push({k,z:e})}
 const ev0=w=>w.filter((_,i)=>i%2===0).join("");
 assert(eq(e,[ini[0],[ev0(ini[1])],[ev0(ini[2])]]),"entry");
 const header=imports=>imports.map(x=>"import "+x).join("\n")+`\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace ${ns}\nopen BB6Coverage Agent31Pump Auto Packed Chunked\n`;
 const close=`\nend ${ns}\n`, files={};
 let base=header(["Agent16ChunkedSweep"])+table+`\n\ndef z0 : PZ := ${asLean(ini)}\n`+seg.map((s,i)=>`def z${i+1} : PZ := ${asLean(s.z)}`).join("\n")+`
theorem affineJoin {p : PartialMachine} {n a b c d : Nat} {u v w : Z0}
    (h : run0 p (a*n+b) u = some v) (g : run0 p (c*n+d) v = some w) :
    run0 p ((a+c)*n+(b+d)) u = some w := by
  simpa only [Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using join0 h g
`;
 const enames=entries.map((s,i)=>`def e${i+1} : Z0 := ⟨${s.z[0]},bits "${s.z[1][0]}",bits "${s.z[2][0]}"⟩`).join("\n");
 base+=`\ndef e0 : Z0 := ⟨0,[],[]⟩\n`+enames+"\n";
 files[pre+"Base.lean"]=base+close;
 let parts=[],join=(xs,op)=>xs.length===1?xs[0]:`(${op} ${join(xs.slice(0,Math.floor(xs.length/2)),op)} ${join(xs.slice(Math.floor(xs.length/2)),op)})`;
 for(let i=0;i<seg.length;i+=16){let group=seg.slice(i,i+16),mod=pre+"Part"+i, a=0,b=0;let s=header([pre+"Base"]),hs=[];
   for(let j=0;j<group.length;j++){let {op,a:x,b:y}=group[j],k=i+j;let [kind,n,clock]=op;let leanop=`.${kind} ${n}`+(kind==="steps"?"":` ${clock}`);s+=`\ntheorem h${k} : Packed.run table [${leanop}] z${k} = some ⟨z${k+1},${x},${y}⟩ := by decide +kernel\n`;
     s+=`theorem r${k} (n : Nat) : run0 table (${x}*n+${y}) (z${k}.eval n) = some (z${k+1}.eval n) :=\n  Packed.run_sound table [${leanop}] h${k} n\n`;a+=x;b+=y;hs.push(`(r${k} n)`);
   }
   s+=`\ntheorem part${i} (n : Nat) : run0 table (${a}*n+${b}) (z${i}.eval n) = some (z${i+group.length}.eval n) :=\n  ${join(hs,"affineJoin")}\n`;
   files[mod+".lean"]=s+close;parts.push({mod,name:`(part${i} n)`});
 }
 let ep=[];
 for(let i=0;i<entries.length;i+=12){let group=entries.slice(i,i+12),mod=pre+"Entry"+i,s=header([pre+"Base"]),hs=[],total=0;
   for(let j=0;j<group.length;j++){let k=i+j,steps=group[j].k;total+=steps;s+=`\ntheorem eh${k} : run0 table ${steps} e${k} = some e${k+1} := by decide +kernel\n`;hs.push(`eh${k}`)}
   s+=`\ntheorem ep${i} : run0 table ${total} e${i} = some e${i+group.length} :=\n  ${join(hs,"join0")}\n`;files[mod+".lean"]=s+close;ep.push({mod,name:`ep${i}`});
 }
 let final=header([...parts,...ep].map(p=>p.mod))+`
theorem entry : run0 table ${entry} ⟨0,[],[]⟩ = some (z0.eval 0) := by
  exact ${join(ep.map(x=>x.name),"join0")}

theorem finalNorm : z${seg.length}.norm = (z0.grow 1).norm := by decide +kernel

theorem transfer (n : Nat) : run0 table (${ta}*n+${tb}) (z0.eval n) = some (z0.eval (n+1)) := by
  have h : run0 table (${ta}*n+${tb}) (z0.eval n) = some (z${seg.length}.eval n) :=
    ${join(parts.map(x=>x.name),"affineJoin")}
  have hn := congrArg (fun z : PZ => z.eval n) finalNorm
  rw [PZ.norm_sound,PZ.norm_sound,PZ.grow_sound] at hn
  rw [hn] at h
  simpa only [Nat.add_comm 1 n] using h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => z0.eval n) ${entry} (fun n => ${ta}*n+${tb}) entry (by intro n; omega) transfer m hm

#print axioms never
`;
 files[pre+"Final.lean"]=final+close;
 return {files,summary:{id,oldChunks:count,newSegments:seg.length,entry,ta,tb,parts:parts.length,entryParts:ep.length}};
}
if(require.main===module){const fs=require("node:fs"),path=require("node:path"); const out=process.argv[2]||__dirname;fs.mkdirSync(out,{recursive:true});for(const id of [302,604]){const r=generate(fs.readFileSync(path.join(__dirname,"Raw44Pump"+id+"Chunked.lean"),"utf8"),id);for(const [name,contents] of Object.entries(r.files))fs.writeFileSync(path.join(out,name),contents);console.log(JSON.stringify(r.summary));}}
module.exports={generate};
