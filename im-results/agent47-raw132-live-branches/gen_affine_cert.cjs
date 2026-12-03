// Emit Lean certificate declarations from the exact symbolic explorer.
const {affineCoverage}=require("./affine_return.cjs");
function form(f){return "⟨"+f.join(",")+"⟩"}
function left(L){return "["+L.map(([v,k])=>"("+form(v)+","+form(k)+")").join(",")+"]"}
function right(R){return "["+R.map(form).join(",")+"]"}
function rule(r){
 let a=r.a&&form(r.a),k=r.k&&form(r.k),m=r.m&&form(r.m),q=r.q&&form(r.q);
 let L=left(r.L),R=r.R&&right(r.R);
 switch(r.kind){
 case "transfer":return ".transfer "+a+" "+form(r.n)+" "+L+" "+R;
 case "even":return ".even "+k+" "+a+" "+L+" "+R;
 case "oddInner":return ".oddInner "+k+" "+m+" "+a+" "+L+" "+R;
 case "oddEnd":return ".oddEnd "+k+" "+a+" "+L;
 case "pairs":return ".pairs "+a+" "+q+" "+L+" "+R;
 case "resetZero":return ".resetZero "+r.b+" "+L+" "+R+" "+r.four;
 case "resetPos":return ".resetPos "+a+" "+r.b+" "+L+" "+R+" "+r.four;
 default:throw Error(r.kind)
 }
}
function declaration(cell,index){
 const r=affineCoverage(0,600,cell);if(r.kind!=="return")throw Error("not a return "+cell);
 return "def cert_"+index+" : Certificate := ⟨⟨"+cell.join(",")+"⟩,"+form(r.R[0])+","+form(r.R[1])+",[\n  "+r.rules.map(rule).join(",\n  ")+"\n]⟩\n\n"+
 "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 20000000 in\ntheorem cert_"+index+"_checked : cert_"+index+".check=true := by\n  apply certificate_check_of_parts\n  · rfl\n  · unfold cert_"+index+"\n    "+"refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_\n    ".repeat(r.rules.length)+"rfl\n  · rfl\n\n#print axioms cert_"+index+"_checked\n";
}
function header(){return "import H081AffineTrace\n\nnamespace BB6Coverage.Agent47H081.Affine\n\n"}
function footer(){return "\nend BB6Coverage.Agent47H081.Affine\n"}
if(require.main===module){
 let a=process.argv.slice(2);
 if(a[0]==="--cell"){console.log(header()+declaration(a.slice(1).map(Number),0)+footer());}
 else {let d=Number(a[0]||8),offset=Number(a[1]||0),limit=Number(a[2]||100);
 const leaves=affineCoverage(d).leaves.filter(l=>l.kind==="return");
 console.log(header()+leaves.slice(offset,offset+limit).map((l,i)=>declaration(l.cell,offset+i)).join("\n")+footer());}
}
module.exports={declaration,header,footer};
