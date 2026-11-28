// Deterministic terminal affine certificate emitter from pinned F067.
'use strict';
const fs=require('node:fs'),path=require('node:path');
function emit(replay,source) {
 const once=(s,a,b)=>{if(s.split(a).length!==2)throw Error("nonunique replay anchor "+a);return s.replace(a,b)};
 let src=replay.split("module.exports=replay;")[0];
 src=once(src,'let c3=0n,s=body(1n,21090n),halt=false,i=0;','let c3=0n,s=body(1n,21090n),halt=false,i=0;const trace=[];');
 src=once(src,'let t=sub(400,false,true,u);if(t.halt)','let t=sub(400,false,true,u);trace.push({i,s,ks,u,t});if(t.halt)');
 src=once(src,'const total=c1+c2+c3;','return trace;const total=c1+c2+c3;');
 const tr=new Function("source",src+"\nreturn replay(source);")(source);
 if(tr.length!==186||!tr[185].t.halt)throw Error("unexpected terminal trace");
 const list=xs=>"["+xs.map(([v,c])=>"("+v+","+c+")").join(",")+"]";
 const vec=xs=>"⟨"+xs.join(",")+"⟩";
 let f=null;const forms=[];
 for(let i=185;i>=0;i--){const {ks,t}=tr[i];if(t.halt){if(i!==185)throw Error("early halt");f=[0n,1n,0n,0n,t.c]}else {let [g,h,d,e,c]=f;f=[g+1n,h,d+g,e+h,c+t.c]}
   for(const k of ks){let [g,h,d,e,c]=f;f=[4n*g+h,h,6n*g+16n*d+4n*e,h+4n*e,c+(28n*k+390n)*g+(5n*k+136n)*h+56n*d+10n*e]}
   forms[i]=f;
 }
 let out="/- Generated terminal trace; all peel/subcall equalities are independently kernel checked. -/\nimport F067RayPhase3Form\nnamespace BB6.Agent3F067\nopen BB6.Agent3F067Phase3Affine (Form)\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n";
 tr.forEach((p,i)=>{out+="def terminalS"+i+" : RLEStack := "+(i===0?"bodyStackRLE 1 21090":list(p.s))+"\n";if(p.ks.length)out+="def terminalU"+i+" : RLEStack := "+list(p.u)+"\n";out+="def terminalF"+i+" : Form := "+vec(forms[i])+"\n"});
 for(let i=185;i>=0;i--){let p=tr[i];const u=p.ks.length?"terminalU"+i:"terminalS"+i;const ks="["+p.ks.join(",")+"]";
 out+="theorem terminalForm"+i+" : runPhase3Form "+(186-i)+" terminalS"+i+" = some terminalF"+i+" :=\n  ";
 if(i===185)out+="form_halt 0 terminalS185 "+u+" "+ks+" "+p.t.c+" (by decide +kernel) (by decide +kernel)\n";
 else out+="form_step "+(185-i)+" terminalS"+i+" "+u+" terminalS"+(i+1)+" "+ks+" "+p.t.c+" terminalF"+(i+1)+" (by decide +kernel) (by decide +kernel) terminalForm"+(i+1)+"\n";
 }
 out+="\n#print axioms terminalForm0\nend BB6.Agent3F067\n";
 return {out,form:forms[0].map(String)};
}
const {out,form}=emit(fs.readFileSync(path.join(__dirname,'../agent48-f067/replay.cjs'),'utf8'),fs.readFileSync(process.argv[2],'utf8'));
if(process.argv[3])fs.writeFileSync(process.argv[3],out);else process.stdout.write(out);
console.error('terminal form',form);
