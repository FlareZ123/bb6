/* Same DFA, but index the sparse relation by source state and only check
 * macro rewrites at explicitly covered prefix states. No discovery changes. */
function indexed(s){
 const m=s.match(/def pairs : List \(Fin (\d+) × Fin \d+\) := \[([^\n]*)\]/);
 if(!m)throw Error("missing pairs");const n=Number(m[1]),rows=Array.from({length:n},()=>[]);
 for(const x of m[2].matchAll(/\((\d+),(\d+)\)/g))rows[+x[1]].push(+x[2]);
 const pm=BigInt(s.match(/def preMask : Nat := (\d+)/)[1]);
 const qs=Array.from({length:n},(_,i)=>i).filter(i=>(pm>>BigInt(i))&1n);
 s=s.replace("import CorrelatedBlankCore","import CorrelatedIndexedCore");
 s=s.replace(m[0],"def rowsData : Array (List (Fin "+n+")) := #[\n  "+rows.map(r=>"["+r.join(",")+"]").join(",\n  ")+"\n]\ndef rows (q : Fin "+n+") : List (Fin "+n+") := rowsData[q.val]?.getD []\ndef prefixStates : List (Fin "+n+") := ["+qs.join(",")+"]");
 s=s.replace("BB6.CorrelatedBlank.sparseCert pre dead pairs","BB6.CorrelatedIndexed.indexedCert pre dead rows");
 s=s.replace(/theorem pairs_checked[^\n]*\n/,"theorem rows_checked : (List.finRange "+n+").all (BB6.CorrelatedIndexed.rowOK dfa certificate rows) = true := by decide +kernel\n");
 s=s.replace("BB6.CorrelatedBlank.sparse_goodOK dfa pre dead pairs dead_checked pairs_checked","BB6.CorrelatedIndexed.indexed_goodOK dfa pre dead rows dead_checked rows_checked");
 s=s.replace("theorem rules_checked : tree.leaves.all (BB6.CorrelatedBlank.macroOK dfa certificate) = true := by decide +kernel",
 "theorem prefixes_checked : BB6.CorrelatedIndexed.prefixCover certificate prefixStates = true := by decide +kernel\n"+
 "theorem local_rules_checked : tree.leaves.all (fun m => prefixStates.all (BB6.CorrelatedBlank.macroAt dfa certificate m)) = true := by decide +kernel\n"+
 "theorem rules_checked : tree.leaves.all (BB6.CorrelatedBlank.macroOK dfa certificate) = true :=\n  BB6.CorrelatedIndexed.macrosOK_of_prefix dfa certificate prefixStates prefixes_checked tree.leaves local_rules_checked");
 if(!s.includes("local_rules_checked")||s.includes("pairs_checked"))throw Error("transform failed");
 return s;
}
module.exports={indexed};
