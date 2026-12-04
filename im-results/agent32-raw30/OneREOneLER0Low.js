// Adapt the existing one-exponent exact symbolic generator to a non-self return.
// node OneREOneLER0Low.js 3 > Raw30OneREOneLER0Low3.lean
function lowSource(s,id) {
  let body=s.slice(s.indexOf("function generate"),s.indexOf("if(typeof require"));
  const sub=(old,nu)=>{if(!body.includes(old))throw Error("generator interface changed: "+old);body=body.replace(old,nu)};
  sub("const goal=[start[0],grow(start[1]),grow(start[2])];","const goal=spec.goal;");
  sub('"def start : PZ :="+pz(start));','"def start : PZ :="+pz(start),"def finish : PZ :="+pz(goal));');
  sub(' (start.eval n) = some (start.eval (1+n)) := by","  rw [← PZ.grow_sound start 1 n]",',' (start.eval n) = some (finish.eval n) := by",');
  sub('  if(spec.packed){','  lines.push("#print axioms advance","end BB6.Agent32Raw30ZeroRELF34",""); return SUPPORT+lines.join("\\n");\n  if(spec.packed){');
  const table="1RB1LA1RC0RF0RD1RE1LB0LB1LE0LA---0RE";
  const j=Number(id);if(j!==3&&j!==5)throw Error("unsupported low row");
  const name="R0Low"+j, specs={[name]:{table,start:[4,["0"+"1".repeat(j)+"0"+"1".repeat(8),"1",""],[""]],goal:[4,["1".repeat(5),"1","0"+"1".repeat(j===3?8:10)],[""]],A:j===3?16:20,B:j===3?142:198,seed:0}};
  return new Function("specs",body+"\nreturn generate;")(specs)(name).replaceAll("Agent32Raw30ZeroRELDR0Low","Agent32Raw30OneREOneLER0Low");
}
const fs=require("fs"),path=require("path");process.stdout.write(lowSource(fs.readFileSync(path.join(__dirname,"LDPeriodicSweep.js"),"utf8"),process.argv[2]));
