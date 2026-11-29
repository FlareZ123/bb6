import F368RunPackedBridge
namespace F368.Grammar.RunPacked
open Rise
set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Untrusted successor indices are checked against the exact evaluator,
    avoiding repeated roster searches during kernel evaluation. -/
def checkDAt (a : Array RW) (i : Nat) (s : RW) : Bool :=
  match nextFast false s,a[i]? with
  | some t,some u => decide (t=u)
  | _,_ => false

def checkWitness (a : Array RW) : List Nat → RW → Bool
  | [],_ => false
  | [i],s => checkDAt a i s
  | i::j::js,s => checkDAt a i s &&
      match checkP s with
      | none => false
      | some t => checkWitness a (j::js) t

theorem checkDAt_sound {a : Array RW} {i : Nat} {s : RW} (h : checkDAt a i s = true) :
    ∃ t v, packedRule s false = some (t,v) ∧ t ∈ a.toList := by
  unfold checkDAt at h
  cases he : nextFast false s with
  | none => simp [he] at h
  | some t =>
    cases hi : a[i]? with
    | none => simp [he,hi] at h
    | some u =>
      have htu : t=u := by simpa [he,hi] using h
      subst u
      obtain ⟨g,hg,hh⟩ := Option.map_eq_some_iff.mp he
      exact ⟨t,g.prefix.decode,by simp [packedRule,hg,hh],Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi)⟩

theorem checkWitness_sound {a : Array RW} {ts : List Nat} {s : RW}
    (h : checkWitness a ts s = true) :
    F368.BoundedExcursion.RowSafe a.toList packedRule (ts.length-1) s := by
  induction ts generalizing s with
  | nil => simp [checkWitness] at h
  | cons i js ih =>
    cases js with
    | nil => exact checkDAt_sound h
    | cons j js =>
      simp only [checkWitness,Bool.and_eq_true] at h
      have hlen : (i::j::js).length-1 = ((j::js).length-1)+1 := by simp
      rw [hlen]
      refine ⟨checkDAt_sound h.1,?_⟩
      have hp := h.2
      split at hp
      · contradiction
      · rename_i t ht
        obtain ⟨v,hv,hz⟩ := checkP_rule ht
        exact ⟨t,v,hv,hz,ih hp⟩

#print axioms checkWitness_sound
end F368.Grammar.RunPacked
