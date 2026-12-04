// Generate source certificates from the exact frozen Raw30 row69 literal.
// Reuses the existing LF91 sound symbolic alignment, not an extrapolation.
const fs=require("fs"),path=require("path");
const data=JSON.parse(fs.readFileSync(path.join(__dirname,"LD69Witnesses.json"),"utf8"));
const base=data.root.match(/.../g);
let src=fs.readFileSync(path.join(__dirname,"LF91Sweep.js"),"utf8");
let code=src.slice(src.indexOf("function step"),src.indexOf('if(typeof require'));
if(!code.includes('t[7]=code;'))throw Error("LF91 solver interface changed");
code=code.replace('t[7]=code;','const [d,f]=code.split("_");t[7]=d;t[d[1]==="L"?10:11]=f;').replaceAll("Raw30ZeroRELF91Sweep","Raw30ZeroRELD69Sweep");
const api=new Function("base",code+"\nreturn {step,solve,makeModule}")(base);
const id=process.argv[2],out=process.argv[3];
if(!id||!out)throw Error("usage: node LD69Sweep.js 69D0LF_0LB OUTDIR");
const key=id.replace(/^69D/,"");
const spec=data.affine.find(s=>s[0]===key),cyc=data.cycles.find(s=>s[0]===key),pump=data.pumps.find(s=>s[0]===key);
const mod="Raw30ZeroRELD"+id,ns="BB6.Agent32Raw30ZeroRELD69Sweep";
let proof,theorem;
if(spec){
 const r=api.solve(spec);console.log(JSON.stringify(r.summary));
 proof=api.makeModule([r]);theorem=ns+".D"+key+".never";
}else if(cyc||pump){
 const [k,entry,clock,q,P,I,R,S]=cyc||[pump[0],pump[1],pump[2],pump[3],pump[4],pump[5],pump[7],pump[6]];
 const [d,f]=key.split("_"),t=base.slice();t[7]=d;t[d[1]==="L"?10:11]=f;
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const w=s=>'w "'+s+'"';
 const z=(c,opaque=false)=>"⟨"+c[0]+","+w(c[1])+(opaque?" ++ X":"")+","+w(c[2])+"⟩";
 let lines=["import SweepPumping","set_option maxRecDepth 100000","set_option maxHeartbeats 0","namespace "+ns+".D"+key,"open BB6Coverage BB6Coverage.Agent31Pump","def w (s : String) : List Bool := s.toList.map (· == '1')","def table : PartialMachine := fun s => match s.1.val,s.2 with"];
 for(let i=0;i<12;i++){let a=t[i];if(a==="---")continue;lines.push("  | "+(i>>1)+","+(i%2===1?"true":"false")+" => some (some ⟨"+(a[0]==="1"?"true":"false")+","+(a[1]==="R"?"true":"false")+","+(a.charCodeAt(2)-65)+"⟩)")}
 lines.push("  | _,_ => none");
 let c=[0,"",""],hs=[];
 const join=a=>{if(a.length===1)return a[0];let j=Math.floor(a.length/2);return "(join0 "+join(a.slice(0,j))+" "+join(a.slice(j))+")"};
 for(let i=0;i<entry;){let begin=c,n=Math.min(80,entry-i),h="seed"+hs.length;for(let j=0;j<n;j++){c=api.step(c,t);if(!c)throw Error("seed hole")};lines.push("theorem "+h+" : run0 table "+n+" "+z(begin)+" = some "+z(c)+" := rfl");hs.push(h);i+=n}
 const tail=pump?S:"",target=[q,P+tail,R];
 if(!eq(c,target))throw Error("seed mismatch "+JSON.stringify(c)+" vs "+JSON.stringify(target));
 let v=[q,P,R];
 for(let i=0;i<clock;i++){if(pump&&!v[1])throw Error("opaque left tail touched");v=api.step(v,t);if(!v)throw Error("cycle query")}
 if(!eq(v,[q,P+I,R]))throw Error("cycle endpoint");
 if(pump){
   lines.push("theorem cycle (X : List Bool) : run0 table "+clock+" "+z([q,P,R],true)+" = some "+z(v,true)+" := rfl","def family (n : Nat) : Z0 := ⟨"+q+","+w(P)+" ++ (rep ("+w(I)+") n ++ "+w(tail)+"),"+w(R)+"⟩","theorem growth (n : Nat) : run0 table "+clock+" (family n) = some (family (n+1)) := by","  have H := cycle (rep ("+w(I)+") n ++ "+w(tail)+")","  simpa only [family,rep,List.append_assoc,show "+w(P+I)+" = "+w(P)+" ++ "+w(I)+" by rfl] using H");
 }else{
   lines.push("def family (_ : Nat) : Z0 := "+z(target),"theorem growth (n : Nat) : run0 table "+clock+" (family n) = some (family (n+1)) := rfl");
 }
 lines.push("theorem first : run0 table "+entry+" ⟨0,[],[]⟩ = some (family 0) := by","  exact "+join(hs),"theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=","  never_of_growth table family "+entry+" (fun _ => "+clock+") first (by intro; decide) growth m hm","#print axioms never","end "+ns+".D"+key);
 proof=lines.join("\n")+"\n";theorem=ns+".D"+key+".never";
}else throw Error("not a certified witness: "+key);
fs.mkdirSync(out,{recursive:true});
fs.writeFileSync(path.join(out,mod+".lean"),proof);
fs.writeFileSync(path.join(out,"modules.tsv"),mod+" "+theorem+"\n");
