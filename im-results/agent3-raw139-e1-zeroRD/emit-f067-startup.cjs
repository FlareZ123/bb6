// Deterministic chunk certificate emitter for pinned F067.
// Usage: node emit-f067-startup.cjs <pinned upstream Lean file> [output]
'use strict';
const fs=require('node:fs'),path=require('node:path');
function emit(replay,source) {
 const once=(s,a,b)=>{if(s.split(a).length!==2)throw Error("nonunique replay anchor "+a);return s.replace(a,b)};
 let src=replay.split("module.exports=replay;")[0];
 src=once(src,"c1=6n,jumps=0;","c1=6n,jumps=0; const checkpoints=[{n:0,m,l,r,c:c1}]; const mark=i=>{if((i+1)%200===0||i===11727)checkpoints.push({n:i+1,m,l,r,c:c1})};");
 src=once(src,"t.s));continue","t.s));mark(i);continue");
 src=once(src,"({m,l,r}=t)}\n check(m===","({m,l,r}=t);mark(i)}\n check(m===");
 src=once(src,'check(jumps===1062,"jumps");','check(jumps===1062,"jumps");return checkpoints;');
 const cps=new Function("source",src+"\nreturn replay(source);")(source);
 if(cps.length!==60||cps[59].c!==7063998873248594n)throw Error("checkpoint cardinality or cost");
 const list=xs=>"["+xs.map(([v,c])=>"("+v+","+c+")").join(",")+"]";
 let out="/- Generated from the pinned F067 replay. Each concrete chunk is independently kernel checked. -/\nimport F067RayPhase1\nopen BB6BlockFAR\nnamespace BB6.Agent3F067\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\nstructure StartupState where\n  mode : StackMode\n  left : RLEStack\n  right : RLEStack\n\ndef evalStartup (s : StartupState) := evalStackCfg s.mode (evalRLE s.left) (evalRLE s.right)\n\ntheorem startupChunkSound (n c : Nat) (s t : StartupState)\n    (h : runPhase1Steps n s.mode s.left s.right = .stepped c t.mode t.left t.right) :\n    ReachesIn target_tm c (evalStartup s) (evalStartup t) := runPhase1Steps_sound h\n\n";
 cps.forEach((p,i)=>{out+="def startupC"+i+" : StartupState := ⟨."+p.m+","+ (i===59?"expectedPhase1L":list(p.l))+","+list(p.r)+"⟩\n"});
 out+="\n";
 for(let i=1;i<cps.length;i++){let d=cps[i].c-cps[i-1].c;out+="theorem startupChunk"+i+" : ReachesIn target_tm "+d+" (evalStartup startupC"+(i-1)+") (evalStartup startupC"+i+") :=\n  startupChunkSound "+(cps[i].n-cps[i-1].n)+" "+d+" _ _ (by decide +kernel)\n"}
 function join(a,b){if(a===b)return "startupChunk"+a;let m=(a+b)>>1;return "(ReachesIn.trans "+join(a,m)+" "+join(m+1,b)+")"}
 out+="\ntheorem phase1_raw_reach : (cfg_F [] [1]) [target_tm]⊢^{7063998873248588}\n    (cfg_F (evalRLE expectedPhase1L) [5]) := by\n  exact "+join(1,59)+"\n\n#print axioms phase1_raw_reach\nend BB6.Agent3F067\n";
 return out;
}
const result=emit(fs.readFileSync(path.join(__dirname,'../agent48-f067/replay.cjs'),'utf8'),fs.readFileSync(process.argv[2],'utf8'));
if(process.argv[3])fs.writeFileSync(process.argv[3],result);else process.stdout.write(result);
