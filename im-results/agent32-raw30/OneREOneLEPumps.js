// Exact partial-table replay; opaque X must never be read.
// node OneREOneLEPumps.js > Raw30OneREOneLEPumps.lean
function generate(){
const rows=[
[1,"1RB0LA1RC1LA0RD1RE1LB1RF1LE0LB0RA---",813,510,0,"1111011111011","000101","001001000100","00100100010011"],
[5,"1RB---1RC0LB0RD1RE1LB0LD1LE0RF0RA1RD",1197,372,1,"11111111100111100111","","100010","000100010100000100010"],
[6,"1RB0LA1RC---0RD1RE1LB1RA1LE1LF1RA0LC",348,357,0,"111111111","0000000","0000000011111","0000000011111"]
];
const z=(q,l,r)=>`⟨${q},w "${l}",w "${r}"⟩`;
const zp=(q,l,r)=>`⟨${q},w "${l}",w "${r.slice(0,-1)}" ++ R⟩`;
let out=["import SweepPumping","set_option maxRecDepth 100000","set_option maxHeartbeats 0","namespace BB6.Agent32Raw30OneREOneLEPumps","open BB6Coverage BB6Coverage.Agent31Pump",`def w (s : String) : List Bool := s.toList.map (· == '1')`];
for(const [id,tm,seed,period,q,l,p,b,t] of rows){
const table=tm.match(/.../g);
function step(s){let [q,l,r]=s;const a=l[0]??"0";if(a==="X")throw Error("opaque read");const tr=table[2*q+Number(a)];if(tr==="---")throw Error("hole");const v=tr[0],n=tr.charCodeAt(2)-65;if(tr[1]==="R"){const h=r[0]??"0";if(h==="X")throw Error("opaque right");return [n,h+v+l.slice(1),r.slice(1)]}const h=l[1]??"0";if(h==="X")throw Error("opaque left");return [n,l.slice(1),v+r]}
function equal(a,b){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(JSON.stringify([id,a,b]));}
out.push(`namespace R${id}`,`def table : PartialMachine := fun s => match s.1.val,s.2 with`);
for(let j=0;j<12;j++){const tr=table[j];if(tr!=="---")out.push(`  | ${j>>1},${j%2?"true":"false"} => some (some ⟨${tr[0]==="1"?"true":"false"},${tr[1]==="R"?"true":"false"},${tr.charCodeAt(2)-65}⟩)`)}
out.push("  | _,_ => none");
let a=[0,"",""],proof=[];
for(let i=0;i<seed;){const k=Math.min(40,seed-i),start=a;for(let j=0;j<k;j++)a=step(a);const name=`seed${i}`;out.push(`theorem ${name} : run0 table ${k} ${z(...start)} = some ${z(...a)} := rfl`);proof.push(name);i+=k}
equal(a,[q,l,p+t]);
const join=xs=>xs.reduce((a,b)=>`(join0 ${a} ${b})`);
out.push(`theorem seed : run0 table ${seed} ⟨0,[],[]⟩ = some ${z(...a)} := by`,`  exact ${join(proof)}`);
a=[q,l,p+"X"];proof=[];
for(let i=0;i<period;){const k=Math.min(8,period-i),start=a;for(let j=0;j<k;j++)a=step(a);if(!a[2].endsWith("X"))throw Error("tail moved");const name=`cycle${i}`;out.push(`theorem ${name} (R : List Bool) : run0 table ${k} ${zp(...start)} = some ${zp(...a)} := rfl`);proof.push(`(${name} R)`);i+=k}
equal(a,[q,l,p+b+"X"]);
out.push(`theorem cycle (R : List Bool) : run0 table ${period} ⟨${q},w "${l}",w "${p}" ++ R⟩ = some ⟨${q},w "${l}",w "${p}" ++ w "${b}" ++ R⟩ := by`,`  exact ${join(proof)}`,`def family (n : Nat) : Z0 := ⟨${q},w "${l}",w "${p}" ++ (rep (w "${b}") n ++ w "${t}")⟩`,`theorem first : run0 table ${seed} ⟨0,[],[]⟩ = some (family 0) := seed`,`theorem growth (n : Nat) : run0 table ${period} (family n) = some (family (n+1)) := by`,`  have H := cycle (rep (w "${b}") n ++ w "${t}")`,`  simpa only [family,rep,List.append_assoc] using H`,`theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=`,`  never_of_growth table family ${seed} (fun _ => ${period}) first (by intro; decide) growth m hm`,`#print axioms never`,`end R${id}`);
}
out.push("end BB6.Agent32Raw30OneREOneLEPumps");return out.join("\n")+"\n";
}
process.stdout.write(generate());
