import Raw54FARQuick

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.FARSlot
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay
open BB6.Agent8Raw54.FARChoice BB6.Agent8Raw54.FARQuick

/-- For left moves, enumerate actual predecessor DFA nodes instead of
    scanning all possible source DFA nodes for every predecessor. -/
def slotCheck {d : Nat} (C : Data d) (p : PartialMachine) (q : Fin 6) (a : Bool) : Bool :=
  match p (q,a) with
  | some (some mv) =>
    if mv.right then (List.finRange d).all fun l =>
      decide (C.edge a (some (l,q)) (some (C.push l mv.write,mv.next)))
    else (List.finRange d).all fun j => [false,true].all fun b =>
      (nodes d).all fun v =>
        if C.edge b (some (j,mv.next)) v then
          subsetMask (C.mask mv.write v) (C.mask a (some (C.push j b,q)))
        else true
  | _ => (List.finRange d).all fun l => decide (C.edge a (some (l,q)) none)

theorem slotCheck_fastRule {d : Nat} (C : Data d) (p : PartialMachine) (q : Fin 6) (a : Bool)
    (h : slotCheck C p q a = true) (l : Fin d) : C.fastRule p l q a = true := by
  unfold slotCheck at h
  unfold Data.fastRule
  split at h <;> rename_i mv he
  · rw [he]
    split at h
    · rename_i hr
      simp only [hr,ite_true]
      exact List.all_eq_true.mp h l (List.mem_finRange l)
    · rename_i hr
      simp only [hr,ite_false]
      apply List.all_eq_true.mpr
      intro j hj
      apply List.all_eq_true.mpr
      intro b hb
      by_cases hp : C.push j b = l
      · simpa only [hp,ite_true] using List.all_eq_true.mp (List.all_eq_true.mp h j hj) b hb
      · simp [hp]
  · split
    · rename_i mv hm
      exact False.elim (he mv hm)
    · exact List.all_eq_true.mp h l (List.mem_finRange l)

def slotEnvelopeCheck (e : Envelope) : Bool :=
  baseCheck e.data && (List.finRange 6).all (fun q => [false,true].all fun a =>
    (List.range 25).all fun i =>
      if (e.allowed[slotIndex (q,a)]?.getD 0).testBit i then
        slotCheck e.data (choiceTable i) q a
      else true)

theorem slotEnvelopeCheck_sound (e : Envelope) (h : slotEnvelopeCheck e = true) : e.check = true := by
  have hh := (Bool.and_eq_true _ _).mp h
  apply quickEnvelopeCheck_sound
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨hh.1,?_⟩
  apply List.all_eq_true.mpr
  intro q hq
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro i hi
  have hv := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hh.2 q hq) a ha) i hi
  by_cases hc : (e.allowed[slotIndex (q,a)]?.getD 0).testBit i = true
  · simp only [hc,ite_true] at hv ⊢
    exact List.all_eq_true.mpr (fun l _ => slotCheck_fastRule _ _ _ _ hv l)
  · simp [hc]

#print axioms slotCheck_fastRule
#print axioms slotEnvelopeCheck_sound
end BB6.Agent8Raw54.FARSlot
