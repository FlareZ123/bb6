import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6.CorrelatedMacro
open BB6Coverage BB6Coverage.Agent31Pump

/-- Two finite stacks describe the same infinite blank-padded stack. -/
def StackEq (a b : List Bool) : Prop :=
  ∀ i : Nat, a[i]?.getD false = b[i]?.getD false

theorem stack_refl (a : List Bool) : StackEq a a := fun _ => rfl
theorem stack_symm {a b : List Bool} (h : StackEq a b) : StackEq b a :=
  fun i => (h i).symm
theorem stack_trans {a b c : List Bool} (h : StackEq a b) (g : StackEq b c) :
    StackEq a c := fun i => (h i).trans (g i)

theorem stack_head {a b : List Bool} (h : StackEq a b) :
    a.headD false = b.headD false := by
  have hh := h 0
  cases a <;> cases b <;> simpa using hh

theorem stack_tail {a b : List Bool} (h : StackEq a b) :
    StackEq a.tail b.tail := by
  intro i
  have hh := h (i+1)
  cases a <;> cases b <;> simpa using hh

theorem stack_cons (v : Bool) {a b : List Bool} (h : StackEq a b) :
    StackEq (v::a) (v::b) := by
  intro i
  cases i with
  | zero => rfl
  | succ i => simpa using h i

theorem stack_append (u : List Bool) {a b : List Bool} (h : StackEq a b) :
    StackEq (u++a) (u++b) := by
  induction u with
  | nil => exact h
  | cons v u ih => exact stack_cons v ih

theorem stack_blank (n : Nat) : StackEq [] (List.replicate n false) := by
  intro i
  simp only [List.getElem?_nil,List.getElem?_replicate,Option.getD_none]
  split <;> rfl

theorem stack_pad (a : List Bool) (n : Nat) :
    StackEq a (a++List.replicate n false) := by
  simpa using stack_append a (stack_blank n)

def ZEq (a b : Z0) : Prop :=
  a.q = b.q ∧ StackEq a.l b.l ∧ StackEq a.r b.r

theorem z_refl (a : Z0) : ZEq a a := ⟨rfl,stack_refl _,stack_refl _⟩
theorem z_symm {a b : Z0} (h : ZEq a b) : ZEq b a :=
  ⟨h.1.symm,stack_symm h.2.1,stack_symm h.2.2⟩
theorem z_trans {a b c : Z0} (h : ZEq a b) (g : ZEq b c) : ZEq a c :=
  ⟨h.1.trans g.1,stack_trans h.2.1 g.2.1,stack_trans h.2.2 g.2.2⟩

theorem move_congr (mv : Move) {a b : Z0} (h : ZEq a b) :
    ZEq (move0 mv a) (move0 mv b) := by
  cases hd : mv.right
  · simp only [move0,hd,Bool.false_eq_true,if_false]
    exact ⟨rfl,stack_tail h.2.1,stack_cons _ h.2.2⟩
  · simp only [move0,hd,if_true]
    have he := stack_head h.2.2
    rw [he]
    exact ⟨rfl,stack_cons _ (stack_cons _ (stack_tail h.2.1)),stack_tail h.2.2⟩

theorem step_congr (p : PartialMachine) {a b c : Z0}
    (h : ZEq a b) (hs : step0 p a = some c) :
    ∃ d, step0 p b = some d ∧ ZEq c d := by
  have he : (a.q,a.l.headD false) = (b.q,b.l.headD false) := by
    rw [h.1,stack_head h.2.1]
  unfold step0 at hs ⊢
  rw [← he]
  cases hm : (p (a.q,a.l.headD false)).bind id with
  | none => rw [hm] at hs; contradiction
  | some mv =>
    rw [hm] at hs
    simp only [Option.map_some,Option.some.injEq] at hs
    subst c
    exact ⟨_,rfl,move_congr mv h⟩

theorem run_congr (p : PartialMachine) (n : Nat) {a b c : Z0}
    (h : ZEq a b) (hr : run0 p n a = some c) :
    ∃ d, run0 p n b = some d ∧ ZEq c d := by
  induction n generalizing a b c with
  | zero =>
    simp only [run0,Option.some.injEq] at hr
    subst c
    exact ⟨b,rfl,h⟩
  | succ n ih =>
    simp only [run0] at hr ⊢
    cases hs : step0 p a with
    | none => simp [hs] at hr
    | some x =>
      rw [hs] at hr
      obtain ⟨y,hy,hxy⟩ := step_congr p h hs
      obtain ⟨d,hd,hcd⟩ := ih hxy hr
      exact ⟨d,by rw [hy]; exact hd,hcd⟩

/-- Append arbitrary, entirely unvisited tails to a finite local window. -/
def extend (z : Z0) (L R : List Bool) : Z0 :=
  ⟨z.q,z.l++L,z.r++R⟩

/-- Unlike step0, this interpreter refuses to read any unspecified cell.
A successful prefix trace is valid under arbitrary tail extensions. -/
def stepP (p : PartialMachine) (z : Z0) : Option Z0 :=
  match z.l with
  | [] => none
  | b::l =>
    match (p (z.q,b)).bind id with
    | none => none
    | some mv =>
      if mv.right then
        match z.r with
        | [] => none
        | a::r => some ⟨mv.next,a::mv.write::l,r⟩
      else some ⟨mv.next,l,mv.write::z.r⟩

def runP (p : PartialMachine) : Nat → Z0 → Option Z0
  | 0,z => some z
  | n+1,z => (stepP p z).bind (runP p n)

theorem stepP_sound (p : PartialMachine) {a b : Z0}
    (h : stepP p a = some b) (L R : List Bool) :
    step0 p (extend a L R) = some (extend b L R) := by
  rcases a with ⟨q,l,r⟩
  cases l with
  | nil => simp [stepP] at h
  | cons v l =>
    cases hm : (p (q,v)).bind id with
    | none => simp [stepP,hm] at h
    | some mv =>
      cases hd : mv.right
      · simp [stepP,hm,hd] at h
        subst b
        simp [step0,extend,move0,hm,hd]
      · cases r with
        | nil => simp [stepP,hm,hd] at h
        | cons a r =>
          simp [stepP,hm,hd] at h
          subst b
          simp [step0,extend,move0,hm,hd]

theorem runP_sound (p : PartialMachine) (n : Nat) {a b : Z0}
    (h : runP p n a = some b) (L R : List Bool) :
    run0 p n (extend a L R) = some (extend b L R) := by
  induction n generalizing a with
  | zero =>
    simp only [runP,Option.some.injEq] at h
    subst a
    rfl
  | succ n ih =>
    simp only [runP] at h
    cases hs : stepP p a with
    | none => simp [hs] at h
    | some c =>
      rw [hs] at h
      simp only [run0,stepP_sound p hs L R,Option.bind_some]
      exact ih h

structure Macro where
  li : List Bool
  ri : List Bool
  lf : List Bool
  rf : List Bool
  cost : Nat
  safe : Bool
  deriving DecidableEq, Repr

def Macro.valid (p : PartialMachine) (c : Macro) : Bool :=
  !c.safe || (0 < c.cost && runP p c.cost ⟨0,c.li,c.ri⟩ == some ⟨0,c.lf,c.rf⟩)

theorem Macro.sound (p : PartialMachine) (c : Macro)
    (h : c.valid p = true) (hs : c.safe = true) (L R : List Bool) :
    0 < c.cost ∧ run0 p c.cost ⟨0,c.li++L,c.ri++R⟩ =
      some ⟨0,c.lf++L,c.rf++R⟩ := by
  have hh : (decide (0 < c.cost) && (runP p c.cost ⟨0,c.li,c.ri⟩ == some ⟨0,c.lf,c.rf⟩)) = true := by
    simpa [Macro.valid,hs] using h
  have hv := Bool.and_eq_true_iff.mp hh
  exact ⟨of_decide_eq_true hv.1,runP_sound p _ (eq_of_beq hv.2) L R⟩

inductive Tree where
  | leaf (c : Macro)
  | left (zero one : Tree)
  | right (zero one : Tree)
  deriving Repr

def Tree.depth : Tree → Nat
  | .leaf _ => 0
  | .left z o | .right z o => 1 + max z.depth o.depth

def Tree.leaves : Tree → List Macro
  | .leaf c => [c]
  | .left z o | .right z o => z.leaves ++ o.leaves

/-- Check the exact prefixes, not just a list of example traces.
Every internal node partitions on one more cell of one stack. -/
def Tree.valid (p : PartialMachine) : Tree → List Bool → List Bool → Bool
  | .leaf c, l,r => (c.li == l) && (c.ri == r) && c.valid p
  | .left z o,l,r => z.valid p (l++[false]) r && o.valid p (l++[true]) r
  | .right z o,l,r => z.valid p l (r++[false]) && o.valid p l (r++[true])

theorem Tree.select (p : PartialMachine) (t : Tree) (l r L R : List Bool)
    (hv : t.valid p l r = true) (hl : t.depth ≤ L.length) (hr : t.depth ≤ R.length) :
    ∃ c ∈ t.leaves, c.valid p = true ∧
      ∃ L' R', l++L = c.li++L' ∧ r++R = c.ri++R' := by
  induction t generalizing l r L R with
  | leaf c =>
    simp only [Tree.valid,Bool.and_eq_true_iff,beq_iff_eq] at hv
    exact ⟨c,by simp [Tree.leaves],hv.2,L,R,by rw [hv.1.1],by rw [hv.1.2]⟩
  | left z o iz io =>
    simp only [Tree.valid,Bool.and_eq_true_iff] at hv
    simp only [Tree.depth] at hl hr
    cases L with
    | nil => simp at hl
    | cons b L =>
      cases b
      · obtain ⟨c,hc,hv,L',R',he,hf⟩ := iz (l++[false]) r L R hv.1 (by simp at hl; omega) (by omega)
        exact ⟨c,List.mem_append_left _ hc,hv,L',R',by simpa [List.append_assoc] using he,hf⟩
      · obtain ⟨c,hc,hv,L',R',he,hf⟩ := io (l++[true]) r L R hv.2 (by simp at hl; omega) (by omega)
        exact ⟨c,List.mem_append_right _ hc,hv,L',R',by simpa [List.append_assoc] using he,hf⟩
  | right z o iz io =>
    simp only [Tree.valid,Bool.and_eq_true_iff] at hv
    simp only [Tree.depth] at hl hr
    cases R with
    | nil => simp at hr
    | cons b R =>
      cases b
      · obtain ⟨c,hc,hv,L',R',he,hf⟩ := iz l (r++[false]) L R hv.1 (by omega) (by simp at hr; omega)
        exact ⟨c,List.mem_append_left _ hc,hv,L',R',he,by simpa [List.append_assoc] using hf⟩
      · obtain ⟨c,hc,hv,L',R',he,hf⟩ := io l (r++[true]) L R hv.2 (by omega) (by simp at hr; omega)
        exact ⟨c,List.mem_append_right _ hc,hv,L',R',he,by simpa [List.append_assoc] using hf⟩

#print axioms runP_sound
#print axioms Tree.select
#print axioms run_congr
end BB6.CorrelatedMacro
