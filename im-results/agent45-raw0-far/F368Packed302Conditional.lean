import F368Packed302Data
import F368ValuationRoot
namespace F368.Grammar.RunPacked
open F368.BoundedExcursion F368.ValuationBridge
open F368.NestedFatal (word)
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

/-- A single root-specific divisibility premise. The quantifier runs over
    successful finite prefixes; it does not presuppose an infinite orbit. -/
def PackedCleanValuationBound : Prop :=
  ∀ P s, Orbit packedRule 1 RW.empty P s 0 → ¬ Divisible 303 P

def PackedTapeInv (l : Tape) : Prop :=
  l = blank ∨ ∃ (w : List Bool) (s : RW) (u : List Tok) (r : Nat),
    Rep s u ∧ Orbit packedRule 1 RW.empty (polyWord w) s r ∧
    l = word w (gTape u)

theorem packed_valuation_return_closed
    (H : ∀ s ∈ roster302.toList, RowSafe roster302.toList packedRule 302 s)
    (B : PackedCleanValuationBound) : F368.Excursion302.ReturnClosed PackedTapeInv := by
  intro l hl
  rcases hl with hblank | ⟨w,s,u,r,hr,ho,hl⟩
  · subst l
    refine ⟨11,word [] (gTape []),by decide,
      Or.inr ⟨[],RW.empty,[],0,Rep.empty,Orbit.start,rfl⟩,?_⟩
    exact run_comp (ValuationHazard.Ablank blank) (ValuationHazard.blankReturn blank)
  · subst l
    obtain ⟨t,v,hT,hNext⟩ := orbit_extends H roster302_root B ho
    obtain ⟨n,u',hn,hr',hsource⟩ := packed_source_return w s t u v hr hT
    let w' := (blockScan false w).out ++ v
    have hc : polyWord w' =
        (divX (polyNumerator (polyWord w)) <<< v.length) ^^^ polyValue 0 v := by
      rw [show w' = (blockScan false w).out ++ v by rfl,polyWord_append,divX_blockScan]
    rw [← hc] at hNext
    exact ⟨n,word w' (gTape u'),hn,Or.inr ⟨w',t,u',_,hr',hNext,rfl⟩,hsource⟩

theorem packed_valuation_nonhalt
    (H : ∀ s ∈ roster302.toList, RowSafe roster302.toList packedRule 302 s)
    (B : PackedCleanValuationBound) : ∀ n, (run n (a blank blank)).isSome = true :=
  F368.Excursion302.return_nonhalt PackedTapeInv
    (packed_valuation_return_closed H B) (Or.inl rfl)

theorem packed_valuation_completion
    (H : ∀ s ∈ roster302.toList, RowSafe roster302.toList packedRule 302 s)
    (B : PackedCleanValuationBound) (m : BB6.Coverage.SimpleMachine) (hm : completion m) :
    ∀ n, (BB6.Coverage.run (BB6.Coverage.tick m) n).isSome = true :=
  F368.Excursion302.return_closes_completion PackedTapeInv
    (packed_valuation_return_closed H B) (Or.inl rfl) m hm

#print axioms packed_valuation_nonhalt
#print axioms packed_valuation_completion
end F368.Grammar.RunPacked
