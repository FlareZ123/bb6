import Raw44C304Suffix
set_option maxHeartbeats 0
namespace BB6.Agent30Raw44C304
open BB6Coverage Agent31Pump Agent35.CrossingHistory

def BitsEq (a b : Bits) : Prop := ∀ i, a.getD i false = b.getD i false

theorem bitsRefl (a : Bits) : BitsEq a a := fun _ => rfl
theorem bitsSymm {a b : Bits} (h : BitsEq a b) : BitsEq b a := fun i => (h i).symm
theorem bitsTrans {a b c : Bits} (h : BitsEq a b) (h' : BitsEq b c) : BitsEq a c :=
  fun i => (h i).trans (h' i)

theorem bitsCons {a b : Bits} (h : BitsEq a b) (x : Bool) : BitsEq (x::a) (x::b) := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h i

theorem bitsTail {a b : Bits} (h : BitsEq a b) : BitsEq a.tail b.tail := by
  intro i
  have H := h (i+1)
  cases a <;> cases b <;> exact H

theorem bitsHead {a b : Bits} (h : BitsEq a b) : a.headD false = b.headD false := by
  have H := h 0
  cases a <;> cases b <;> exact H

theorem bitsAppend {a b : Bits} (h : BitsEq a b) (w : Bits) :
    BitsEq (w++a) (w++b) := by
  induction w with
  | nil => exact h
  | cons x w ih => exact bitsCons ih x

theorem emptyZeros (k : Nat) : BitsEq [] (zeros k) := by
  induction k with
  | zero => exact bitsRefl _
  | succ k ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem bitsPad (a : Bits) (k : Nat) : BitsEq a (a++zeros k) := by
  simpa only [List.append_nil] using bitsAppend (emptyZeros k) a

def PadEq (z z' : Z0) : Prop := z.q=z'.q ∧ BitsEq z.l z'.l ∧ BitsEq z.r z'.r

theorem padRefl (z : Z0) : PadEq z z := ⟨rfl,bitsRefl _,bitsRefl _⟩
theorem padSymm {z z' : Z0} (h : PadEq z z') : PadEq z' z :=
  ⟨h.1.symm,bitsSymm h.2.1,bitsSymm h.2.2⟩
theorem padTrans {z z' z'' : Z0} (h : PadEq z z') (h' : PadEq z' z'') : PadEq z z'' :=
  ⟨h.1.trans h'.1,bitsTrans h.2.1 h'.2.1,bitsTrans h.2.2 h'.2.2⟩

theorem padMove (mv : Move) {z z' : Z0} (h : PadEq z z') :
    PadEq (move0 mv z) (move0 mv z') := by
  obtain ⟨hq,hl,hr⟩ := h
  cases hd : mv.right with
  | false =>
    simp only [move0,hd,Bool.false_eq_true,ite_false]
    exact ⟨rfl,bitsTail hl,bitsCons hr _⟩
  | true =>
    simp only [move0,hd,ite_true]
    rw [bitsHead hr]
    exact ⟨rfl,bitsCons (bitsCons (bitsTail hl) _) _,bitsTail hr⟩

theorem padStep {p : PartialMachine} {z z' w : Z0} (h : PadEq z z')
    (hs : step0 p z = some w) : ∃ w', step0 p z' = some w' ∧ PadEq w w' := by
  have he : (p (z.q,z.l.headD false)).bind id = (p (z'.q,z'.l.headD false)).bind id := by
    rw [h.1,bitsHead h.2.1]
  unfold step0 at hs ⊢
  cases ht : (p (z.q,z.l.headD false)).bind id with
  | none => simp only [ht,Option.map_none] at hs; contradiction
  | some mv =>
    have hw : move0 mv z = w := by simpa only [ht,Option.map_some,Option.some.injEq] using hs
    subst w
    refine ⟨move0 mv z',?_,padMove mv h⟩
    rw [← he,ht]
    rfl

theorem padRun {p : PartialMachine} {z z' w : Z0} (h : PadEq z z') {n : Nat}
    (hs : run0 p n z = some w) : ∃ w', run0 p n z' = some w' ∧ PadEq w w' := by
  induction n generalizing z z' with
  | zero =>
    have hw : z=w := by simpa [run0] using hs
    subst w
    exact ⟨z',rfl,h⟩
  | succ n ih =>
    cases ht : step0 p z with
    | none => simp [run0,ht] at hs
    | some t =>
      obtain ⟨t',ht',he⟩ := padStep h ht
      have hs' : run0 p n t = some w := by simpa [run0,ht] using hs
      obtain ⟨w',hw',hpad⟩ := ih he hs'
      exact ⟨w',by simpa [run0,ht'] using hw',hpad⟩

theorem rootPad (S : Bits) (k : Nat) : PadEq (BRoot S) (BRoot (S++zeros k)) :=
  ⟨rfl,bitsRefl _,bitsAppend (bitsPad S k) _⟩

/-- A suffix language closed under the U-history transduction, with arbitrary finite
    right blank padding, suffices to construct arbitrarily long genuine live prefixes. -/
theorem suffixClosedLive (Good : Bits → Prop)
    (first : Good (word "0011100000111001111"))
    (closed : ∀ S, Good S → ∃ k O, HistRun table U (S++zeros k) O ∧ Good (K++O))
    (j : Nat) : ∃ t z S, j ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some z ∧
        PadEq (BRoot S) z ∧ Good S := by
  induction j with
  | zero => exact ⟨372,_,_,by omega,rootEntry,padRefl _,first⟩
  | succ j ih =>
    obtain ⟨t,z,S,ht,hr,hp,hg⟩ := ih
    obtain ⟨k,O,hist,hgo⟩ := closed S hg
    obtain ⟨n,hn,hs⟩ := suffixStep hist
    obtain ⟨z',hr',hp'⟩ := padRun (padTrans (padSymm (rootPad S k)) hp) hs
    exact ⟨t+n,z',K++O,by omega,join0 hr hr',hp',hgo⟩

open Agent50Zipper
/-- Conditional only: the missing mathematical obligation is an inductive Good. -/
theorem suffixClosedNever (Good : Bits → Prop)
    (first : Good (word "0011100000111001111"))
    (closed : ∀ S, Good S → ∃ k O, HistRun table U (S++zeros k) O ∧ Good (K++O))
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,z,S,ht,hr,hp,hg⟩ := suffixClosedLive Good first closed n
  have hz : (zrun table t Agent31Pump.start).map project = some z :=
    (run_project table t Agent31Pump.start).trans hr
  cases h : zrun table t Agent31Pump.start with
  | none => simp [h] at hz
  | some z' =>
    have H := zrun_sound table m hm t Agent31Pump.start z' h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms padRun
#print axioms suffixClosedLive
#print axioms suffixClosedNever
end BB6.Agent30Raw44C304
