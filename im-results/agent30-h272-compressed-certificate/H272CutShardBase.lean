import H272CutFast

namespace H272CutShardBase
open H272CutCarry H272CutFinish H272CutFast
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def shardGuesses (j : Nat) : List Int := ((guesses 6).drop (16*j)).take 16
def shardCheck (eps j : Nat) : Bool :=
  (shardGuesses j).all fun g => checkBlockFast eps (leaf eps) (chunk g)

theorem shard_split : guesses 6 =
    shardGuesses 0 ++ shardGuesses 1 ++ shardGuesses 2 ++ shardGuesses 3 := by decide +kernel

/-- Compose already kernel-checked blocks by proof, without simplifying or
    re-evaluating the expensive Boolean checker during the join. -/
theorem block_cons {eps : Nat} {g : Int} {gs : List Int}
    (hg : checkBlockFast eps (leaf eps) (chunk g)=true)
    (ht : gs.all (fun x => checkBlockFast eps (leaf eps) (chunk x))=true) :
    (g::gs).all (fun x => checkBlockFast eps (leaf eps) (chunk x))=true :=
  Bool.and_eq_true_iff.mpr ⟨hg,ht⟩

theorem shard_of_list {eps j : Nat} {gs : List Int}
    (he : shardGuesses j=gs)
    (h : gs.all (fun x => checkBlockFast eps (leaf eps) (chunk x))=true) :
    shardCheck eps j=true := by
  unfold shardCheck
  rw [he]
  exact h

theorem shard_join (eps : Nat)
    (h0 : shardCheck eps 0=true) (h1 : shardCheck eps 1=true)
    (h2 : shardCheck eps 2=true) (h3 : shardCheck eps 3=true) :
    checkOffsetFast eps (leaf eps)=true := by
  apply offset_fast_of_chunks
  intro g hg
  rw [shard_split] at hg
  simp only [List.mem_append] at hg
  rcases hg with ((h | h) | h) | h
  · exact List.all_eq_true.mp h0 g h
  · exact List.all_eq_true.mp h1 g h
  · exact List.all_eq_true.mp h2 g h
  · exact List.all_eq_true.mp h3 g h

#print axioms block_cons
#print axioms shard_of_list
#print axioms shard_join
end H272CutShardBase
