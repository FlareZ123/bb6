import F368RunPackedCheck
import BoundedExcursion
import F368ValuationBridge
namespace F368.Grammar.RunPacked
open Rise
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem split_reg_fst (v : List Bool) (w : List Tok) :
    (splitBlocks (regTokens v ++ w)).1 = v ++ (splitBlocks w).1 := by
  induction v with
  | nil => rfl
  | cons b v ih => cases b <;> simpa [regTokens,regTok,splitBlocks] using ih

theorem Rep.prefix_rel {r : RW} {w : List Tok} (hr : Rep r w) : r.prefix.rel (splitBlocks w).1 := by
  cases hr with
  | endRun h =>
    rw [← List.append_nil (regTokens _),split_reg_fst]
    simpa [RW.prefix,splitBlocks] using h
  | @seg t u r x w h ht =>
    rw [split_reg_fst]
    cases x <;> simpa [RW.prefix,Anom.tok,splitBlocks] using h

def packedRule (s : RW) (p : Bool) : Option (RW × List Bool) :=
  (evalFast 128 (corePhase p) s).map fun g => (g.normalize,g.prefix.decode)

theorem packedRule_out {p : Bool} {s t : RW} {w : List Tok} {v : List Bool}
    (hr : Rep s w) (h : packedRule s p = some (t,v)) :
    ∃ g, Out (scanPhase p) w g ∧ Rep t (splitBlocks g).2 ∧ (splitBlocks g).1=v := by
  obtain ⟨a,ha,hav⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g,hg,ho⟩ := evalFast_sound hr ha
  have hp : (corePhase p).scan = scanPhase p := by cases p <;> rfl
  rw [hp] at ho
  have he := Reg.decode_rel hg.prefix_rel
  have h1 := congrArg Prod.fst hav
  have h2 := congrArg Prod.snd hav
  simp only at h1 h2
  rw [← h1,← h2,he]
  exact ⟨g,ho,hg.normalize,rfl⟩

theorem checkD_rule {a : Array RW} {s : RW} (h : checkD a s = true) :
    ∃ t v, packedRule s false = some (t,v) ∧ t ∈ a.toList := by
  obtain ⟨t,ht,ha⟩ := checkD_sound h
  obtain ⟨i,hi⟩ := ha
  obtain ⟨g,hg,he⟩ := Option.map_eq_some_iff.mp ht
  refine ⟨t,g.prefix.decode,?_,?_⟩
  · simp [packedRule,hg,he]
  · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi)

theorem checkP_rule {s t : RW} (h : checkP s = some t) :
    ∃ v, packedRule s true = some (t,v) ∧ ∀ b ∈ v, b=false := by
  unfold checkP at h
  cases he : evalFast 128 .P s with
  | none => simp [he] at h
  | some g =>
    simp only [he,bind,Option.bind_some] at h
    split at h
    · rename_i hz
      simp only [Option.some.injEq] at h
      subst t
      refine ⟨g.prefix.decode,by simp [packedRule,corePhase,he],?_⟩
      have hr : g.prefix = Reg.U g.prefix.len := by
        generalize heq : g.prefix = r at hz ⊢
        cases r with
        | mk l c => simpa [Reg.U] using hz
      have hd : g.prefix.decode = List.replicate g.prefix.len false := by
        have hh := congrArg Reg.decode hr
        exact hh.trans (Reg.decode_rel (Reg.U_rel _))
      simp [hd]
    · contradiction

/-- Reuse Agent39's valuation interface: the faster numerical check proves
    the exact same pure-U row property on run-packed suffix states. -/
theorem checkRow_safe {a : Array RW} {s : RW} {n : Nat} (h : checkRow a n s = true) :
    F368.BoundedExcursion.RowSafe a.toList packedRule n s := by
  induction n generalizing s with
  | zero => exact checkD_rule h
  | succ n ih =>
    simp only [checkRow,Bool.and_eq_true] at h
    refine ⟨checkD_rule h.1,?_⟩
    have hp := h.2
    split at hp
    · contradiction
    · rename_i t ht
      obtain ⟨v,hv,hz⟩ := checkP_rule ht
      exact ⟨t,v,hv,hz,ih hp⟩

/-- Genuine source return for a packed-rule step, regardless of whether
    the given prefix occurs in the authentic blank-start trajectory. -/
theorem packed_source_return (w : List Bool) (s t : RW) (u : List Tok) (v : List Bool)
    (hr : Rep s u) (h : packedRule s (polyPhase (polyWord w)) = some (t,v)) :
    ∃ n u', 0 < n ∧ Rep t u' ∧ run n (a (NestedFatal.word w (gTape u)) blank) =
      some (a (NestedFatal.word ((blockScan false w).out ++ v) (gTape u')) blank) := by
  obtain ⟨g,ho,ht,hv⟩ := packedRule_out hr h
  obtain ⟨n,hn⟩ := out_sound ho
  have hr' : ∀ r, run n (d (blockLeft (blockScan false w).phase (gTape u)) r) =
      some (a (NestedFatal.word v (gTape (splitBlocks g).2)) r) := by
    intro r
    have hs := hn r
    rw [polyPhase_word,entry_phase,← gTape_raw,gTape_split g,hv] at hs
    exact hs
  have hs := blockSuffixReturn w (gTape u)
    (NestedFatal.word v (gTape (splitBlocks g).2)) blank n hr'
  refine ⟨4+((blockScan false w).ticks+n+2*(bitWords (blockScan false w).out).length),
    (splitBlocks g).2,by omega,ht,?_⟩
  have hc := run_comp (ValuationHazard.Ablank (NestedFatal.word w (gTape u))) hs
  unfold NestedFatal.word at *
  rw [bitWords_append,pairs_append]
  exact hc

#print axioms checkRow_safe
#print axioms packed_source_return
end F368.Grammar.RunPacked
