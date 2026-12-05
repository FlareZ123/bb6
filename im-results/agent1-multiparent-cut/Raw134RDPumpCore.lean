import Raw134LdLateCore
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent1Raw134RDPump
open BB6Coverage.Agent31Pump

def EqPad (a b : List Bool) : Prop := ∀ i, a.getD i false = b.getD i false
def EqZ (a b : Z0) : Prop := a.q=b.q ∧ EqPad a.l b.l ∧ EqPad a.r b.r

theorem pad_get (a : List Bool) (k i : Nat) :
    (a ++ List.replicate k false).getD i false = a.getD i false := by
  induction a generalizing i with
  | nil =>
    simp only [List.nil_append,List.getD_eq_getElem?_getD,List.getElem?_replicate,List.getElem?_nil]
    split <;> rfl
  | cons h t ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem eqPad_of_eq {a b : List Bool} (k l : Nat)
    (h : a ++ List.replicate k false = b ++ List.replicate l false) : EqPad a b := by
  intro i
  rw [← pad_get a k i,← pad_get b l i,h]

theorem eqZ_refl (a : Z0) : EqZ a a := ⟨rfl,fun _ => rfl,fun _ => rfl⟩
theorem eqZ_symm {a b : Z0} (h : EqZ a b) : EqZ b a :=
  ⟨h.1.symm,fun i => (h.2.1 i).symm,fun i => (h.2.2 i).symm⟩
theorem eqZ_trans {a b c : Z0} (h : EqZ a b) (g : EqZ b c) : EqZ a c :=
  ⟨h.1.trans g.1,fun i => (h.2.1 i).trans (g.2.1 i),fun i => (h.2.2 i).trans (g.2.2 i)⟩

theorem eqPad_tail {a b : List Bool} (h : EqPad a b) : EqPad a.tail b.tail := by
  intro i
  cases a <;> cases b <;> exact h (i+1)

theorem eqPad_cons {a b : List Bool} (h : EqPad a b) (c : Bool) : EqPad (c::a) (c::b) := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h i

theorem eqPad_head {a b : List Bool} (h : EqPad a b) : a.headD false = b.headD false := by
  simpa only [List.headD_eq_getD] using h 0

theorem eqZ_move {a b : Z0} (h : EqZ a b) (m : Move) : EqZ (move0 m a) (move0 m b) := by
  cases hm : m.right with
  | false =>
    simpa only [move0,hm,Bool.false_eq_true,ite_false,EqZ] using
      (show m.next=m.next ∧ EqPad a.l.tail b.l.tail ∧ EqPad (m.write::a.r) (m.write::b.r) from
        ⟨rfl,eqPad_tail h.2.1,eqPad_cons h.2.2 _⟩)
  | true =>
    have hh := eqPad_head h.2.2
    simpa only [move0,hm,ite_true,EqZ,hh] using
      (show m.next=m.next ∧ EqPad (b.r.headD false::m.write::a.l.tail) (b.r.headD false::m.write::b.l.tail) ∧ EqPad a.r.tail b.r.tail from
        ⟨rfl,eqPad_cons (eqPad_cons (eqPad_tail h.2.1) _) _,eqPad_tail h.2.2⟩)

theorem step_transport (p : PartialMachine) {a b c : Z0} (h : EqZ a b)
    (hs : step0 p a = some c) : ∃ d, step0 p b = some d ∧ EqZ c d := by
  unfold step0 at hs ⊢
  have he : (a.q,a.l.headD false)=(b.q,b.l.headD false) := by rw [h.1,eqPad_head h.2.1]
  rw [← he]
  cases ht : (p (a.q,a.l.headD false)).bind id with
  | none =>
    simp only [ht,Option.map_none] at hs
    contradiction
  | some mv =>
    have hc : move0 mv a = c := by simpa only [ht,Option.map_some,Option.some.injEq] using hs
    exact ⟨move0 mv b,rfl,hc ▸ eqZ_move h mv⟩

theorem run_transport (p : PartialMachine) (k : Nat) {a b c : Z0}
    (h : EqZ a b) (hr : run0 p k a = some c) :
    ∃ d, run0 p k b = some d ∧ EqZ c d := by
  induction k generalizing a b with
  | zero =>
    have ha : a=c := Option.some.inj hr
    subst c
    exact ⟨b,rfl,h⟩
  | succ k ih =>
    cases hs : step0 p a with
    | none => simp [run0,hs] at hr
    | some t =>
      obtain ⟨u,hu,htu⟩ := step_transport p h hs
      have ht : run0 p k t = some c := by simpa [run0,hs] using hr
      obtain ⟨d,hd,hed⟩ := ih htu ht
      exact ⟨d,by simpa [run0,hu] using hd,hed⟩

def Reach (p : PartialMachine) (k : Nat) (a b : Z0) : Prop :=
  ∃ c, run0 p k a = some c ∧ EqZ c b

theorem lift {p : PartialMachine} {k : Nat} {a b c d : Z0}
    (ha : EqZ a b) (hr : run0 p k b = some c) (hd : EqZ c d) :
    Reach p k a d := by
  obtain ⟨v,hv,he⟩ := run_transport p k (eqZ_symm ha) hr
  exact ⟨v,hv,eqZ_trans (eqZ_symm he) hd⟩

theorem reach_join {p : PartialMachine} {k l : Nat} {a b c : Z0}
    (h : Reach p k a b) (g : Reach p l b c) : Reach p (k+l) a c := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hf⟩ := g
  obtain ⟨w,hw,hg⟩ := run_transport p l (eqZ_symm he) hv
  exact ⟨w,join0 hu hw,eqZ_trans (eqZ_symm hg) hf⟩

theorem rotLeft (u v tail : List Bool) (n : Nat) :
    u ++ (rep (v++u) n ++ tail) = rep (u++v) n ++ (u++tail) := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep,List.append_assoc]
    exact congrArg (fun x => u ++ (v ++ x)) ih

theorem rotLeftNil (u v : List Bool) (n : Nat) :
    u ++ rep (v++u) n = rep (u++v) n ++ u := by
  simpa only [List.append_nil] using rotLeft u v [] n

open Lean in
macro "w" s:str : term => do
  let xs := s.getString.toList.map (fun c => if c == '1' then mkIdent `true else mkIdent `false)
  `([$[$xs.toArray],*])
end BB6Coverage.Agent1Raw134RDPump
