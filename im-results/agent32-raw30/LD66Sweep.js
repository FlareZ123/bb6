// Exact affine certificates for five row66 D1 children; a sixth is a literal cycle.
// Spec parameters are proposals until original-source Lean acceptance.
const fs=require("fs"),path=require("path");
const src=fs.readFileSync(path.join(__dirname,"LDPeriodicSweep.js"),"utf8");
const root="1RB1LF1RC0LB0RD0RE1LB---1LD0RA1RE---";
const raw=[
["0LA",2907,160,1236,"000011000011110001100001100001100110001100110001100110001111000110","011011011011","01101101111"],
["0LE",2377,1020,2612,"000011000011110001111011000000","01101100011011011011011011011","0110110110110110110110001101101101101111"],
["1LA",5749,0,664,"00001100001111000111101001100011000000","1111","1101000110000001111011101100011111101101101101111"],
["1LD",2281,960,2492,"000011000011110001111011000000","01101100011011011011011011011","0110110110110110110110001101101101101111"],
["1RB",2995,160,1296,"000011000011110001100001100001100110001100110001100110001111000110","011011011011","01101101111"]];
const specs=Object.fromEntries(raw.map(([d,seed,A,B,p,I,s])=>["66D"+d,{table:root.replace("---",d),seed,A,B,start:[1,[""],[p,I,s]]}]));
const generate=new Function("specs",src.slice(src.indexOf("function generate"),src.indexOf("if(typeof require")).replace("return [135,222,238,290].includes(Number(id))?solveGreedy():solveDFS();","const g=solveGreedy();return g.path?g:solveDFS();")+"\nreturn generate")(specs);
const id=process.argv[2],out=process.argv[3],name="Raw30ZeroRELD"+id,ns="BB6.Agent32"+name;
if(!out)throw Error("usage: node LD66Sweep.js 66D0LA OUTDIR");
let proof;
if(id==="66D0RC"){
  const t=root.replace("---","0RC").match(/.../g),entry=8802,clock=5654;
  function step([q,l,r],opaque=false){
    if(opaque&&!l.length)throw Error("opaque left tail touched");
    const a=t[2*q+(l[0]==="1"?1:0)];if(!a||a==="---")throw Error("unassigned transition");
    const [b,d,n]=a,k=n.charCodeAt(0)-65;
    return d==="R"?[k,(r[0]||"0")+b+l.slice(1),r.slice(1)]:[k,l.slice(1),b+r];
  }
  const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  const w=x=>"w \""+x+"\"";
  const z=(c,opaque=false)=>"⟨"+c[0]+","+w(c[1])+(opaque?" ++ L":"")+","+w(c[2])+"⟩";
  const lines=["import SweepPumping","set_option maxRecDepth 100000","set_option maxHeartbeats 0","namespace "+ns,"open BB6Coverage BB6Coverage.Agent31Pump","def w (s : String) : List Bool := s.toList.map (· == '1')","def table : PartialMachine := fun s => match s.1.val,s.2 with"];
  for(let i=0;i<12;i++){
    const a=t[i];if(a==="---")continue;
    lines.push("  | "+(i>>1)+","+(i%2===1?"true":"false")+" => some (some ⟨"+(a[0]==="1"?"true":"false")+","+(a[1]==="R"?"true":"false")+","+(a.charCodeAt(2)-65)+"⟩)");
  }
  lines.push("  | _,_ => none");
  const join=a=>{if(a.length===1)return a[0];const j=Math.floor(a.length/2);return "(join0 "+join(a.slice(0,j))+" "+join(a.slice(j))+")"};
  function chain(label,start,k,opaque){
    let c=start,names=[],min=c[1].length;
    for(let i=0;i<k;){let begin=c,n=Math.min(40,k-i),h=label+names.length;
      for(let j=0;j<n;j++){c=step(c,opaque);min=Math.min(min,c[1].length)}
      lines.push("theorem "+h+(opaque?" (L : List Bool)":"")+" : run0 table "+n+" "+z(begin,opaque)+" = some "+z(c,opaque)+" := rfl");
      names.push(opaque?"("+h+" L)":h);i+=n;
    }
    lines.push("theorem "+label+(opaque?" (L : List Bool)":"")+" : run0 table "+k+" "+z(start,opaque)+" = some "+z(c,opaque)+" := by","  exact "+join(names));
    return {c,min};
  }
  const seed=chain("seed",[0,"",""],entry,false);
  const [q,l,r]=seed.c,p=l.slice(0,116),s=l.slice(116);
  if(q!==3||s.length!==67||r.length!==32)throw Error("wrong seed");
  const cycle=chain("cycle",[q,p,r],clock,true), I=cycle.c[1].slice(p.length);
  if(!eq(cycle.c,[q,p+I,r])||I.length!==110||cycle.min!==53)throw Error("incorrect exact pump");
  console.log(JSON.stringify({entry,clock,p,I,s,r,min:cycle.min}));
  lines.push("def family (n : Nat) : Z0 := ⟨3,"+w(p)+" ++ (rep ("+w(I)+") n ++ "+w(s)+"),"+w(r)+"⟩",
    "theorem first : run0 table "+entry+" ⟨0,[],[]⟩ = some (family 0) := seed",
    "theorem growth (n : Nat) : run0 table "+clock+" (family n) = some (family (n+1)) := by",
    "  have H := cycle (rep ("+w(I)+") n ++ "+w(s)+")",
    "  simpa only [family,rep,List.append_assoc,show "+w(p+I)+" = "+w(p)+" ++ "+w(I)+" by rfl] using H",
    "theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=",
    "  never_of_growth table family "+entry+" (fun _ => "+clock+") first (by intro; decide) growth m hm",
    "#print axioms never","end "+ns);
  proof=lines.join("\n")+"\n";
}else if(id==="66D1LC"){
  const t=root.replace("---","1LC").match(/.../g);
  function step([q,l,r]){let a=t[q*2+(l[0]==="1"?1:0)];if(a==="---")throw Error("hole");let[b,d,n]=a,k=n.charCodeAt(0)-65;return d==="R"?[k,(r[0]||"0")+b+l.slice(1),r.slice(1)]:[k,l.slice(1),b+r]}
  let lines=["import SweepPumping","set_option maxRecDepth 100000","set_option maxHeartbeats 0","namespace "+ns,"open BB6Coverage BB6Coverage.Agent31Pump","def w (s : String) : List Bool := s.toList.map (· == '1')","def table : PartialMachine := fun s => match s.1.val,s.2 with"];
  for(let i=0;i<12;i++){let a=t[i];if(a==="---")continue;lines.push("  | "+(i>>1)+","+(i%2===1?"true":"false")+" => some (some ⟨"+(a[0]==="1"?"true":"false")+","+(a[1]==="R"?"true":"false")+","+(a.charCodeAt(2)-65)+"⟩)")}
  lines.push("  | _,_ => none");
  const z=c=>"⟨"+c[0]+',w "'+c[1]+'",w "'+c[2]+'"⟩';
  let c=[0,"",""],names=[];
  for(let i=0;i<631;){let begin=c,k=Math.min(80,631-i),n="seed"+names.length;for(let j=0;j<k;j++)c=step(c);lines.push("theorem "+n+" : run0 table "+k+" "+z(begin)+" = some "+z(c)+" := rfl");names.push(n);i+=k}
  if(JSON.stringify(step(step(c)))!==JSON.stringify(c))throw Error("cycle");
  lines.push("def family (_ : Nat) : Z0 := "+z(c),"theorem first : run0 table 631 ⟨0,[],[]⟩ = some (family 0) := by","  exact "+names.reduce((a,b)=>"(join0 "+a+" "+b+")"),"theorem growth (k : Nat) : run0 table 2 (family k) = some (family (k+1)) := rfl","theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=","  never_of_growth table family 631 (fun _ => 2) first (by intro; decide) growth m hm","#print axioms never","end "+ns);
  proof=lines.join("\n")+"\n";
}else proof=generate(id);
fs.writeFileSync(path.join(out,name+".lean"),proof);
fs.writeFileSync(path.join(out,"modules.tsv"),name+" "+ns+".never\n");
