import PackedCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent47FastBiDFAChunks
open BB6Coverage BB6.Agent32FastBiDFA BB6.Agent1NGram

def chunkCheck (p : PartialMachine) (c : BB6.Agent32FastBiDFA.Cert) (q : Fin 6) (a : Bool) (start len : Nat) : Bool :=
  (List.range' start len).all (fun l => (BB6.Agent32FastBiDFA.row c q a l).all (stateStepOK p c q a l))

theorem rowCheck_of_chunks (p : PartialMachine) (c : BB6.Agent32FastBiDFA.Cert) (q : Fin 6) (a : Bool)
    (chunks : List (Nat × Nat))
    (cover : chunks.flatMap (fun t => List.range' t.1 t.2) = List.range (rows c q a).size)
    (hc : ∀ t ∈ chunks, chunkCheck p c q a t.1 t.2 = true) : rowCheck p c q a = true := by
  unfold rowCheck
  rw [← cover]
  apply List.all_eq_true.mpr
  intro l hl
  obtain ⟨t,ht,hl⟩ := List.mem_flatMap.mp hl
  exact List.all_eq_true.mp (hc t ht) l hl
#print axioms rowCheck_of_chunks
end BB6.Agent47FastBiDFAChunks
