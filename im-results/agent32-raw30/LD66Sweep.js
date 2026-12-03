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
if(id==="66D1LC"){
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
