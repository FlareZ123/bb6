import Raw54FARChoice

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.FARQuick
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay BB6.Agent8Raw54.FARChoice

theorem code_surj {d i : Nat} (hi : i < 6*d+1) :
    ∃ s : Node (Fin d), nodeCode s = i := by
  by_cases he : i = 6*d
  · exact ⟨none,he.symm⟩
  · have hd : i/6 < d := by omega
    refine ⟨some (⟨i/6,hd⟩,⟨i%6,by omega⟩),?_⟩
    simp [nodeCode]; omega

/-- Exact zero-suffix fixedpoint, using one intersection per source node.
    The bound on zmask rules out non-node witnesses in the intersection. -/
def baseCheck {d : Nat} (C : Data d) : Bool :=
  decide (C.push C.start false = C.start ∧ C.zero none ∧
    (∀ a, C.edge a none none) ∧ ¬ C.zero (some (C.start,0)) ∧ C.zmask < 2^(6*d+1)) &&
  (nodes d).all (fun s => decide ((C.mask false s &&& C.zmask) ≠ 0) == C.zmask.testBit (nodeCode s))

theorem baseCheck_sound {d : Nat} (C : Data d) (h : baseCheck C = true) :
    C.push C.start false = C.start ∧ C.zero none ∧
      (∀ s, C.zero s ↔ ∃ t, C.edge false s t ∧ C.zero t) ∧
      (∀ a, C.edge a none none) ∧ ¬ C.zero (some (C.start,0)) := by
  have h' := (Bool.and_eq_true _ _).mp h
  have hb := of_decide_eq_true h'.1
  refine ⟨hb.1,hb.2.1,?_,hb.2.2.1,hb.2.2.2.1⟩
  intro s
  have he := List.all_eq_true.mp h'.2 s (mem_nodes s)
  have heq : decide ((C.mask false s &&& C.zmask) ≠ 0) = C.zmask.testBit (nodeCode s) := beq_iff_eq.mp he
  constructor
  · intro hz
    have hnz : (C.mask false s &&& C.zmask) ≠ 0 := by
      apply of_decide_eq_true
      exact heq.trans hz
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hnz
    have hh : (C.mask false s).testBit i = true ∧ C.zmask.testBit i = true := by
      simpa only [Nat.testBit_and,Bool.and_eq_true] using hi
    have hil : i < 6*d+1 := by
      apply Classical.byContradiction
      intro hn
      have hpow : 2^(6*d+1) ≤ (2:Nat)^i := Nat.pow_le_pow_right (by decide) (by omega)
      have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb.2.2.2.2 hpow)
      rw [hf] at hh
      exact Bool.noConfusion hh.2
    obtain ⟨t,ht⟩ := code_surj hil
    refine ⟨t,?_,?_⟩
    · simpa [Data.edge,Data.mask,ht] using hh.1
    · simpa [Data.zero,ht] using hh.2
  · rintro ⟨t,ht,hz⟩
    have hm : (C.mask false s).testBit (nodeCode t) = true := by simpa [Data.edge,Data.mask] using ht
    have ht' : (C.mask false s &&& C.zmask).testBit (nodeCode t) = true := by
      rw [Nat.testBit_and,hm]
      exact hz
    have hnz : (C.mask false s &&& C.zmask) ≠ 0 := by
      intro hzero
      simp [hzero] at ht'
    exact heq.symm.trans (decide_eq_true hnz)

def quickValid {d : Nat} (C : Data d) (p : PartialMachine) : Bool :=
  baseCheck C && (List.finRange d).all (fun l => (List.finRange 6).all (fun q => [false,true].all (C.fastRule p l q)))

theorem quickValid_sound {d : Nat} (C : Data d) (p : PartialMachine) (h : quickValid C p = true) : C.valid p := by
  have h' := (Bool.and_eq_true _ _).mp h
  have hb := baseCheck_sound C h'.1
  refine ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2,?_⟩
  intro l q a
  exact C.fastRule_sound p l q a (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h'.2 l (List.mem_finRange l)) q (List.mem_finRange q)) a
    (by cases a <;> simp))

theorem farSoundQuick {d : Nat} (p : PartialMachine) (rev : Bool) (C : Data d)
    (h : quickValid C (if rev then reflectPartial p else p) = true) :
    ∀ m, compatible p m → NeverHalts m := by
  intro m hm
  cases rev
  · exact C.sound p (quickValid_sound C p h) m hm
  · exact reflectNever m (C.sound (reflectPartial p) (quickValid_sound C _ h) _ (reflectCompatible p m hm))

/-- The same proof-carrying envelope, with the cheaper base verification. -/
def quickEnvelopeCheck (e : Envelope) : Bool :=
  baseCheck e.data && (List.finRange 6).all (fun q => [false,true].all fun a =>
    (List.range 25).all fun i =>
      if (e.allowed[slotIndex (q,a)]?.getD 0).testBit i then
        (List.finRange e.dim).all fun l => e.data.fastRule (choiceTable i) l q a
      else true)

theorem quickEnvelopeCheck_sound (e : Envelope) (h : quickEnvelopeCheck e = true) : e.check = true := by
  have h' := (Bool.and_eq_true _ _).mp h
  have hb := baseCheck_sound e.data h'.1
  exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hb,h'.2⟩

#print axioms baseCheck_sound
#print axioms quickValid_sound
#print axioms farSoundQuick
#print axioms quickEnvelopeCheck_sound
end BB6.Agent8Raw54.FARQuick
