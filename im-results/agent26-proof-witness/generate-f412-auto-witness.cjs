function emitAuto(data){
  const bits=w=>"["+Array.from(w,b=>b==="1"?"true":"false").join(",")+"]";
  const cnt=(a,b)=>(a===0?String(b):(a===1?"n":`${a}*n`)+(b?`+${b}`:""));
  const expr=w=>!w?"[]":w.split(".").map(x=>{const [p,a,b]=x.split(":");return a===undefined?bits(p):`rep ${bits(p)} (${cnt(+a,+b)})`}).join(" ++ ");
  const cfg=z=>{const [q,l,r]=z.split("/");return `⟨${q},${expr(l)},${expr(r)}⟩`};
  const mv=m=>`⟨${m[0]==="1"},${m[1]==="R"},${"ABCDEF".indexOf(m[2])}⟩`;
  const trans=key=>{const t=key.match(/.{3}/g);let p=`fChild (5 : Fin 9) ${mv(t[11])}`;for(const j of [1,3,9,10])if(t[j]!=="---")p=`refine (${p}) (${j>>1},${!!(j&1)}) (some ${mv(t[j])})`;return p};
  function single(w){
    const ps=w.split("."),i=ps.findIndex(x=>x.includes(":"));if(i<0||ps.filter(x=>x.includes(":")).length!==1)throw Error("expected single repeat");
    const [P,a,b]=ps[i].split(":");return [ps.slice(0,i).join(""),P,+a,+b,ps.slice(i+1).join("")];
  }
  function equalitySingle(w1,w2){
    const uvs=[single(w1),single(w2)];let [[u1,P1,a1,b1,v1],[u2,P2,a2,b2,v2]]=uvs;
    let X1=P1.repeat(a1),X2=P2.repeat(a2),t1=P1.repeat(b1)+v1,t2=P2.repeat(b2)+v2,reverse=false;
    if(!u2.startsWith(u1)){if(!u1.startsWith(u2))throw Error("prefix");[u1,u2,X1,X2,t1,t2]=[u2,u1,X2,X1,t2,t1];reverse=true;}
    const W=u2.slice(u1.length);if(t1!==W+t2||X1+W!==W+X2)throw Error("conjugacy");
    const S=[];for(let i=0;i<2;i++){const [u,P,a,b,v]=uvs[i],w=[w1,w2][i],j=i+1,normalized=`${bits(u)} ++ rep ${bits(P.repeat(a))} n ++ ${bits(P.repeat(b)+v)}`;
      S.push(`  have h${j} := expand ${bits(u)} ${bits(P)} ${bits(v)} ${a} ${b} n`);
      S.push(`  change ${bits(u)} ++ rep ${bits(P)} (${a}*n+${b}) ++ ${bits(v)} = ${normalized} at h${j}`);
      S.push(`  have e${j} : ${expr(w)} = ${normalized} := by\n    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h${j}`);
    }
    S.push("  rw [e1,e2]");if(reverse)S.push("  symm");S.push(`  exact extendPrefix ${bits(u1)} ${bits(X1)} ${bits(X2)} ${bits(W)} ${bits(t2)} (by rfl) n`);return S.join("\n");
  }
  function equality(w1,w2){
    if(w1===w2)return "  rfl";
    if(w1.split(".").filter(x=>x.includes(":")).length===1)return equalitySingle(w1,w2);
    function cuts(w){
      const ps=w.split("."),ii=ps.map((x,i)=>x.includes(":")?i:-1).filter(i=>i>=0);
      if(ii.length!==2)return [];
      const [i,j]=ii,mid=ps.slice(i+1,j).join(""),pre=ps.slice(0,i).join(""),suf=ps.slice(j+1).join("");
      const join=(...parts)=>parts.filter(Boolean).join(".");
      return Array.from({length:mid.length+1},(_,t)=>[join(pre,ps[i],mid.slice(0,t)),join(mid.slice(t),ps[j],suf)]);
    }
    const ev=(w,n)=>w.split(".").map(x=>{const [p,a,b]=x.split(":");return a===undefined?p:p.repeat(+a*n + +b)}).join("");
    const indent=s=>s.split("\n").map(x=>"  "+x).join("\n");
    for(const [a,b] of cuts(w1))for(const [c,d] of cuts(w2)){
      if(![0,1,2].every(n=>ev(a,n)===ev(c,n)&&ev(b,n)===ev(d,n)))continue;
      let ha,hb;try{ha=a===c?"  rfl":equalitySingle(a,c);hb=b===d?"  rfl":equalitySingle(b,d)}catch(e){continue;}
      const norm="simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append]";
      return `  have ha : ${expr(a)} = ${expr(c)} := by\n${indent(ha)}\n  have hb : ${expr(b)} = ${expr(d)} := by\n${indent(hb)}\n  calc\n    ${expr(w1)} = (${expr(a)}) ++ (${expr(b)}) := by ${norm}\n    _ = (${expr(c)}) ++ (${expr(d)}) := by rw [ha,hb]\n    _ = ${expr(w2)} := by ${norm}`;
    }
    throw Error("cannot partition multi-repeat words");
  }
  const cases=[];let cur;
  for(const line of data.split(/\r?\n/)){if(!line.trim()||line.startsWith("#"))continue;const a=line.trim().split(/\s+/);if(a.length===4){if(cur)throw Error("missing END");cur={id:a[0],key:a[1],t:a[2],start:a[3],stages:[]};}else if(a[0]==="END"){cur.target=a[1];cases.push(cur);cur=null;}else{if(!cur||a.length!==2)throw Error("bad stage");cur.stages.push(a);}}
  if(cur)throw Error("missing END");
  const header=`import F412Partition\nimport PumpWord\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace BB6.Agent26F412F1Auto\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent26PumpWord\n`;
  const src=cases.map(({id,key,t,start,stages,target})=>{
    const ns=`Case${id}`,lines=[`namespace ${ns}`,`def p : PartialMachine := ${trans(key)}`,`def C (n : Nat) : Z0 := ${cfg(start)}`,`theorem entry : run0 p ${t} ⟨0,[],[]⟩ = some (C 0) := by decide`],costs=[];let z=start;
    stages.forEach(([a,zz],j)=>{let cost,proof;if(/^\d+$/.test(a)){cost=a;proof="by rfl";}else{const [d,lp,rp,I,O,c,L,R]=a.split("/"),[P,aa,bb]=I.split(":"),count=cnt(+aa,+bb);cost=`${c}*(${count})`;proof=`by\n  have h := sweep${d} p ${z.split("/")[0]} ${bits(lp)} ${bits(rp)} ${bits(P)} ${bits(O)} ${c}\n    (by intro l r; rfl) (${count}) (${expr(L)}) (${expr(R)})\n  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h`;}
      lines.push(`theorem s${j} (n : Nat) : run0 p (${cost}) ${cfg(z)} = some ${cfg(zz)} := ${proof}`);costs.push(cost);z=zz;});
    const a=z.split("/"),b=target.split("/"),diff=[];if(a[0]!==b[0])throw Error("state mismatch");
    for(const [i,name] of [[1,"l"],[2,"r"]])if(a[i]!==b[i]){lines.push(`theorem final_${name} (n : Nat) : ${expr(a[i])} = ${expr(b[i])} := by\n${equality(a[i],b[i])}`);diff.push(`← final_${name} n`);}
    lines.push(`def cost (n : Nat) : Nat := ${costs.join("+")}`);let h="(s0 n)";for(let j=1;j<stages.length;j++)h=`(join0 ${h} (s${j} n))`;
    lines.push(`theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by\n  have h := ${h}\n  change run0 p (cost n) (C n) = some ${cfg(target)}\n  ${diff.length?`rw [${diff.join(",")}]`:"skip"}\n  exact h`);
    lines.push(`theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=\n  never_of_growth p C ${t} cost entry (by intro n; unfold cost; omega) growth m hm\n#print axioms never\nend ${ns}`);
    return lines.join("\n\n")+"\n";
  }).join("\n");
  return {src:header+src+"\nend BB6.Agent26F412F1Auto\n",cases};
}
if (typeof module !== "undefined") {module.exports=emitAuto;if(require.main===module){const fs=require("node:fs"),path=require("node:path");const input=process.argv[2]||path.join(__dirname,"F412F1AutoWitnesses.txt"),output=process.argv[3]||path.join(__dirname,"F412F1Auto.lean");const r=emitAuto(fs.readFileSync(input,"utf8"));fs.writeFileSync(output,r.src);console.log(r.cases.length+" checked-candidate declarations");}}
