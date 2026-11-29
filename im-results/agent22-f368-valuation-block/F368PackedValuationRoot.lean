import F368RunPackedBridge
import F368ValuationRoot

namespace F368.Grammar.RunPacked
open F368.BoundedExcursion F368.ValuationBridge
open NestedFatal (word)
open F368.Excursion302 (ReturnClosed return_nonhalt return_closes_completion)
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

/-- Root-specific arithmetic premise, using the executable packed grammar.
    Only the initial and post-clean reachable polynomial states are tested. -/
def PackedCleanBound (K : Nat) : Prop :=
  ∀ P s, Orbit packedRule 1 RW.empty P s 0 → ¬ Divisible (K+1) P

def PackedTapeInv (l : Tape) : Prop :=
  l = blank ∨ ∃ (w : List Bool) (s : RW) (u : List Tok) (r : Nat),
    Orbit packedRule 1 RW.empty (polyWord w) s r ∧ Rep s u ∧
      l = word w (gTape u)

/-- The certified finite roster and a root valuation premise suffice
    for source-level closure; no assumption of a preexisting infinite orbit. -/
theorem packed_valuation_return_closed {C : List RW} {K : Nat}
    (H : ∀ s ∈ C, RowSafe C packedRule K s)
    (hroot : RW.empty ∈ C) (B : PackedCleanBound K) :
    ReturnClosed PackedTapeInv := by
  intro l hl
  rcases hl with hb | ⟨w,s,u,r,ho,hrep,hl⟩
  · subst l
    refine ⟨11,word [] (gTape []),by decide,
      Or.inr ⟨[],RW.empty,[],0,Orbit.start,Rep.empty,rfl⟩,?_⟩
    exact run_comp (ValuationHazard.Ablank blank) (ValuationHazard.blankReturn blank)
  · subst l
    obtain ⟨t,v,hT,hNext⟩ := orbit_extends H hroot B ho
    obtain ⟨n,u',hn,hrep',hr⟩ := packed_source_return w s t u v hrep hT
    let w' := (blockScan false w).out ++ v
    have hc : polyWord w' =
        (divX (polyNumerator (polyWord w)) <<< v.length) ^^^ polyValue 0 v := by
      rw [show w' = (blockScan false w).out ++ v by rfl,polyWord_append,divX_blockScan]
    rw [← hc] at hNext
    exact ⟨n,word w' (gTape u'),hn,Or.inr ⟨w',t,u',_,hNext,hrep',rfl⟩,hr⟩

theorem packed_valuation_nonhalt {C : List RW} {K : Nat}
    (H : ∀ s ∈ C, RowSafe C packedRule K s)
    (hroot : RW.empty ∈ C) (B : PackedCleanBound K) :
    ∀ n, (run n (a blank blank)).isSome = true :=
  return_nonhalt PackedTapeInv (packed_valuation_return_closed H hroot B) (Or.inl rfl)

theorem packed_valuation_completion {C : List RW} {K : Nat}
    (H : ∀ s ∈ C, RowSafe C packedRule K s)
    (hroot : RW.empty ∈ C) (B : PackedCleanBound K)
    (m : BB6.Coverage.SimpleMachine) (hm : completion m) :
    ∀ n, (BB6.Coverage.run (BB6.Coverage.tick m) n).isSome = true :=
  return_closes_completion PackedTapeInv (packed_valuation_return_closed H hroot B)
    (Or.inl rfl) m hm

#print axioms packed_valuation_return_closed
#print axioms packed_valuation_nonhalt
#print axioms packed_valuation_completion
end F368.Grammar.RunPacked
