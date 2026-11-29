import F368ExcursionData
import F368ValuationBridge
import F368Coverage
namespace F368.Excursion302
open Grammar BoundedExcursion ValuationBridge
open NestedFatal (word)
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

/-- Sufficient reachability invariant over A-at-right-end tapes.
    The only unproved obligation is preservation of an appropriate Inv,
    not agreement with the primitive transition system. -/
def ReturnClosed (Inv : Tape → Prop) : Prop :=
  ∀ l, Inv l → ∃ n l', 0 < n ∧ Inv l' ∧
    run n (a l blank) = some (a l' blank)

theorem return_reaches (Inv : Tape → Prop) (h : ReturnClosed Inv)
    (k : Nat) (l : Tape) (hl : Inv l) :
    ∃ n l', k ≤ n ∧ Inv l' ∧ run n (a l blank) = some (a l' blank) := by
  induction k generalizing l with
  | zero => exact ⟨0,l,by omega,hl,rfl⟩
  | succ k ih =>
    obtain ⟨t,v,ht,hv,hr⟩ := h l hl
    obtain ⟨n,w,hn,hw,hr'⟩ := ih v hv
    exact ⟨t+n,w,by omega,hw,run_comp hr hr'⟩

theorem return_nonhalt (Inv : Tape → Prop) (h : ReturnClosed Inv)
    (hblank : Inv blank) : ∀ n, (run n (a blank blank)).isSome = true := by
  intro n
  obtain ⟨t,v,ht,_,hr⟩ := return_reaches Inv h n blank hblank
  cases e : run n (a blank blank) with
  | some c => rfl
  | none =>
    have he : t = n+(t-n) := by omega
    rw [he,run_add,e] at hr
    contradiction

theorem return_closes_completion (Inv : Tape → Prop) (h : ReturnClosed Inv)
    (hblank : Inv blank) (m : BB6.Coverage.SimpleMachine) (hm : completion m) :
    ∀ n, (BB6.Coverage.run (BB6.Coverage.tick m) n).isSome = true := by
  apply nonhalt_completion m hm
  exact (no_primitive_halt_iff (.A blank blank)).mp (return_nonhalt Inv h hblank)


theorem source_return (w : List Bool) (s t : List Tok) (v : List Bool)
    (h : sourceRule s (polyPhase (polyWord w)) = some (t,v)) :
    ∃ n, 0 < n ∧ run n (a (word w (gTape s)) blank) =
      some (a (word ((blockScan false w).out ++ v) (gTape t)) blank) := by
  rw [polyPhase_word] at h
  unfold sourceRule at h
  cases he : evalData 2048 (scanPhase (blockScan false w).phase) s with
  | none => simp [he] at h
  | some x =>
    rcases x with ⟨n,g⟩
    simp only [he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨ht,hv⟩
    subst t
    subst v
    have hr : ∀ r, run n (d (blockLeft (blockScan false w).phase (gTape s)) r) =
        some (a (word (splitBlocks g).1 (gTape (splitBlocks g).2)) r) := by
      intro r
      have hs := evalData_sound 2048 (scanPhase (blockScan false w).phase) s g n he r
      rw [entry_phase,← gTape_raw,gTape_split g] at hs
      exact hs
    have hs := blockSuffixReturn w (gTape s)
      (word (splitBlocks g).1 (gTape (splitBlocks g).2)) blank n hr
    refine ⟨4+((blockScan false w).ticks+n+2*(bitWords (blockScan false w).out).length),by omega,?_⟩
    have hc := run_comp (ValuationHazard.Ablank (word w (gTape s))) hs
    unfold word at *
    rw [bitWords_append,pairs_append]
    exact hc

/-- The only root-specific premise excludes divisibility by X^303 at
    the initial or post-clean states of successful finite prefixes. -/
def CleanValuationBound : Prop :=
  ∀ P s, Orbit sourceRule 1 ([] : List Tok) P s 0 → ¬ Divisible 303 P

def TapeInv (l : Tape) : Prop :=
  l = blank ∨ ∃ (w : List Bool) (s : List Tok) (r : Nat),
    Orbit sourceRule 1 ([] : List Tok) (polyWord w) s r ∧
      l = word w (gTape s)

theorem valuation_return_closed
    (H : ∀ s ∈ cleanStates, RowSafe cleanStates sourceRule 302 s)
    (B : CleanValuationBound) : ReturnClosed TapeInv := by
  intro l hl
  rcases hl with hblank | ⟨w,s,r,ho,hl⟩
  · subst l
    refine ⟨11,word [] (gTape []),by decide,Or.inr ⟨[],[],0,Orbit.start,rfl⟩,?_⟩
    exact run_comp (ValuationHazard.Ablank blank) (ValuationHazard.blankReturn blank)
  · subst l
    obtain ⟨t,v,hT,hNext⟩ := orbit_extends H root_mem B ho
    obtain ⟨n,hn,hr⟩ := source_return w s t v hT
    let w' := (blockScan false w).out ++ v
    have hc : polyWord w' =
        (divX (polyNumerator (polyWord w)) <<< v.length) ^^^ polyValue 0 v := by
      rw [show w' = (blockScan false w).out ++ v by rfl,polyWord_append,divX_blockScan]
    rw [← hc] at hNext
    exact ⟨n,word w' (gTape t),hn,Or.inr ⟨w',t,_,hNext,rfl⟩,hr⟩

theorem valuation_nonhalt
    (H : ∀ s ∈ cleanStates, RowSafe cleanStates sourceRule 302 s)
    (B : CleanValuationBound) : ∀ n, (run n (a blank blank)).isSome = true :=
  return_nonhalt TapeInv (valuation_return_closed H B) (Or.inl rfl)

theorem valuation_completion
    (H : ∀ s ∈ cleanStates, RowSafe cleanStates sourceRule 302 s)
    (B : CleanValuationBound) (m : BB6.Coverage.SimpleMachine) (hm : completion m) :
    ∀ n, (BB6.Coverage.run (BB6.Coverage.tick m) n).isSome = true :=
  return_closes_completion TapeInv (valuation_return_closed H B) (Or.inl rfl) m hm

#print axioms source_return
#print axioms valuation_nonhalt
#print axioms valuation_completion
end F368.Excursion302
