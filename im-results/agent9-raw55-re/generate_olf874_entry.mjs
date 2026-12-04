export function entryGenerate(){
const T=["1RB","0LE","1RC","1LF","0RD",null,"1LD","0RE","1RD","0LF","1RA","0LB"],H="0110100",P="1111110100",Q="0100101000";
function step(z,pad=false){let[q,l,r]=z;if(!l.length&&!pad)return null;let t=T[2*"ABCDEF".indexOf(q)+Number(l[0]||0)];if(!t)return null;let[w,d,p]=t;if(d==="L")return[p,l.slice(1),w+r];if(!r.length&&!pad)return null;return[p,(r[0]||"0")+w+l.slice(1),r.slice(1)]}
let z=["A","0".repeat(296),"0".repeat(1071)],sections=[];for(let t=0;t<=751371;t++){if(z[0]==="B"&&z[1].startsWith(H)&&!z[2].includes("1")){let w=z[1].replace(/0+$/,"")+"00",n=0;while(w.startsWith(P,7+10*n))n++;sections.push({t,z,w,n,a:z[1].length-w.length,r:z[2].length})}if(t===751371)break;z=step(z);if(!z)throw Error("entry strict failed "+t)}
if(sections.length!==214||sections[213].t!==751371)throw Error("entry sections "+sections.length)
const b=s=>`(olfbits! "${s}")`,q=s=>"ABCDEF".indexOf(s),cfg=(z)=>`⟨${q(z[0])}, ${b(z[1])} ++ L, ${b(z[2])} ++ R⟩`;
const ns=`set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace BB6.Agent9Raw55OLF874Cycle\nopen BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55OLF874Macro\nopen BB6.Agent9Raw55OLF874Packets BB6.Agent9Raw55OLF874Alternating BB6.Agent9Raw55OLF874Heterogeneous\n`;
const end="\nend BB6.Agent9Raw55OLF874Cycle\n";
let files={};let src="import Raw55OLF874CycleWords\n"+ns;
for(let [j,s] of sections.entries())src+=`def ecfg${j} : Z0 := B (H ++ rep P ${s.n} ++ ${b(s.w.slice(7+10*s.n))} ++ List.replicate ${s.a} false) (List.replicate ${s.r} false)\n`;
src+=`\ntheorem entryStart : run0 table 24 ⟨0, List.replicate 296 false, List.replicate 1071 false⟩ = some ecfg0 := by rfl\n`;
files.Raw55OLF874EntryWords=src+end;
let groups=8;
for(let g=0;g<groups;g++){src="import Raw55OLF874EntryWords\n"+ns;let from=g*27,to=Math.min(213,from+27);for(let j=from;j<to;j++){let s=sections[j],v=sections[j+1],pre=7+10*s.n,c=v.t-s.t-52*s.n-55,d=s.a-v.a,l=s.w.slice(pre)+"0".repeat(Math.max(0,d)),body=v.w.slice(pre+4)+"0".repeat(Math.max(0,-d)),tail=Math.min(s.a,v.a),rr=v.r;if(!v.w.startsWith(H+P.repeat(s.n)+"1111"))throw Error("prefix "+j);let z=["B","10"+l,Q],ops=[],done=0;while(done<c){let k=Math.min(800,c-done),before=z;for(let i=0;i<k;i++){z=step(z);if(!z)throw Error("strict "+j)}ops.push([before,z,k]);done+=k}if(JSON.stringify(z)!==JSON.stringify(["B","0"+body,Q]))throw Error("endpoint "+j);
for(let k=0;k<=ops.length;k++)src+=`private def e${j}_${k} (L R : List Bool) : Z0 := ${cfg(k===0?ops[0][0]:ops[k-1][1])}\n`;
for(let k=0;k<ops.length;k++)src+=`private theorem es${j}_${k} (L R : List Bool) : run0 table ${ops[k][2]} (e${j}_${k} L R) = some (e${j}_${k+1} L R) := by rfl\n`;
src+=`private theorem ecore${j} (L R : List Bool) : run0 table ${c} (B ([true,false] ++ ${b(l)} ++ L) (Q ++ R)) = some (B (false :: (${b(body)} ++ L)) (Q ++ R)) := by\n  have h0 := es${j}_0 L R\n`;
for(let k=1;k<ops.length;k++)src+=`  have h${k} := join0 h${k-1} (es${j}_${k} L R)\n`;
src+=`  exact h${ops.length-1}\n`;
src+=`theorem entryStep${j} : run0 table ${v.t-s.t} ecfg${j} = some ecfg${j+1} := by\n  have h := section_of_turn ${s.n} ${c} (${b(l)} ++ List.replicate ${tail} false) (${b(body)} ++ List.replicate ${tail} false) (List.replicate ${rr} false) (by exact ecore${j} (List.replicate ${tail} false) (rep Q ${s.n} ++ List.replicate ${rr} false))\n  exact h\n`;
}
src+=`\ntheorem entryGroup${g} : run0 table ${sections[to].t-sections[from].t} ecfg${from} = some ecfg${to} := by\n  have h := entryStep${from}\n`;
for(let j=from+1;j<to;j++)src+=`  have h := join0 h entryStep${j}\n`;
src+="  exact h\n";
files["Raw55OLF874EntryPhase"+g]=src+end;
}
src=Array.from({length:groups},(_,i)=>`import Raw55OLF874EntryPhase${i}`).join("\n")+"\n"+ns;
src+=`theorem blankEntryPadded : run0 table 751371 ⟨0, List.replicate 296 false, List.replicate 1071 false⟩ = some ecfg213 := by\n  have h := entryStart\n`;
for(let g=0;g<groups;g++)src+=`  have h := join0 h entryGroup${g}\n`;
src+="  exact h\n\n#print axioms blankEntryPadded\n";
files.Raw55OLF874Entry=src+end;return {files,sections:sections.length};
}
