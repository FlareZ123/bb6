import FiniteCertificateCore
namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller

/-- Finite lists represent semi-infinite words padded by implicit zeroes. -/
def WordEq (a b : List Bool) : Prop := ∀ n : Nat, a.getD n false = b.getD n false
def ZEq (a b : Z0) : Prop := a.q=b.q ∧ WordEq a.l b.l ∧ WordEq a.r b.r

theorem word_refl (a : List Bool) : WordEq a a := fun _ => rfl
theorem word_symm {a b : List Bool} (h : WordEq a b) : WordEq b a := fun n => (h n).symm
theorem word_trans {a b c : List Bool} (h : WordEq a b) (g : WordEq b c) : WordEq a c := fun n => (h n).trans (g n)
theorem word_head {a b : List Bool} (h : WordEq a b) : a.headD false=b.headD false := by
  cases a <;> cases b <;> exact h 0
theorem word_tail {a b : List Bool} (h : WordEq a b) : WordEq a.tail b.tail := by
  intro n; have e := h (n+1)
  cases a <;> cases b <;> exact e
theorem word_cons (x : Bool) {a b : List Bool} (h : WordEq a b) : WordEq (x::a) (x::b) := by
  intro n; cases n with
  | zero => rfl
  | succ n => exact h n

theorem word_append_zeros (a : List Bool) (n : Nat) : WordEq a (a++List.replicate n false) := by
  induction a with
  | nil => intro i; simp [List.getD_eq_getElem?_getD]; induction n generalizing i with
    | zero => rfl
    | succ n ih => cases i with
      | zero => rfl
      | succ i => exact ih i
  | cons b a ih => exact word_cons b ih

theorem zeq_refl (a : Z0) : ZEq a a := ⟨rfl,word_refl _,word_refl _⟩
theorem zeq_symm {a b : Z0} (h : ZEq a b) : ZEq b a := ⟨h.1.symm,word_symm h.2.1,word_symm h.2.2⟩
theorem zeq_trans {a b c : Z0} (h : ZEq a b) (g : ZEq b c) : ZEq a c := ⟨h.1.trans g.1,word_trans h.2.1 g.2.1,word_trans h.2.2 g.2.2⟩
theorem zeq_pad (a : Z0) (l r : Nat) : ZEq a ⟨a.q,a.l++List.replicate l false,a.r++List.replicate r false⟩ := ⟨rfl,word_append_zeros _ _,word_append_zeros _ _⟩

theorem move0_eq (mv : Move) {a b : Z0} (h : ZEq a b) : ZEq (move0 mv a) (move0 mv b) := by
  obtain ⟨_,hl,hr⟩ := h
  cases hd : mv.right
  · simp only [move0,hd,Bool.false_eq_true,ite_false]
    exact ⟨rfl,word_tail hl,word_cons mv.write hr⟩
  · simp only [move0,hd,ite_true]
    rw [word_head hr]
    exact ⟨rfl,word_cons _ (word_cons _ (word_tail hl)),word_tail hr⟩

theorem step0_eq (p : PartialMachine) {a b a' : Z0} (h : ZEq a b)
    (hs : step0 p a = some a') : ∃ b', step0 p b=some b' ∧ ZEq a' b' := by
  have hv : p (a.q,a.l.headD false)=p (b.q,b.l.headD false) := by rw [h.1,word_head h.2.1]
  unfold step0 at hs ⊢
  rw [← hv]
  cases hmv : (p (a.q,a.l.headD false)).bind id with
  | none => rw [hmv] at hs; contradiction
  | some mv =>
    simp only [hmv,Option.map_some,Option.some.injEq] at hs
    subst a'
    exact ⟨move0 mv b,rfl,move0_eq mv h⟩

theorem run0_eq (p : PartialMachine) (n : Nat) {a b a' : Z0} (h : ZEq a b)
    (hs : run0 p n a=some a') : ∃ b', run0 p n b=some b' ∧ ZEq a' b' := by
  induction n generalizing a b with
  | zero => have e : a=a' := Option.some.inj hs; subst a'; exact ⟨b,rfl,h⟩
  | succ n ih =>
    cases ha : step0 p a with
    | none => simp [run0,ha] at hs
    | some t =>
      have ht : run0 p n t=some a' := by simpa [run0,ha] using hs
      obtain ⟨u,hu,he⟩ := step0_eq p h ha
      obtain ⟨v,hv,hv'⟩ := ih he ht
      exact ⟨v,by simpa [run0,hu] using hv,hv'⟩

/-- Reachability modulo explicit zero padding; permits composing certificates
whose finite tape windows use different trailing-zero conventions. -/
def EqExec (a b : Z0) : Prop := ∃ n z, 0<n ∧ run0 table n a=some z ∧ ZEq z b

theorem exec_eq {a b : Z0} (h : Exec a b) : EqExec a b := by
  obtain ⟨n,hp,hr⟩ := h; exact ⟨n,b,hp,hr,zeq_refl _⟩
theorem eqExec_compose {a b c : Z0} (h : EqExec a b) (g : EqExec b c) : EqExec a c := by
  obtain ⟨n,t,hn,ht,he⟩ := h
  obtain ⟨m,u,hm,hu,he'⟩ := g
  obtain ⟨v,hv,hv'⟩ := run0_eq table m (zeq_symm he) hu
  exact ⟨n+m,v,by omega,join0 ht hv,zeq_trans (zeq_symm hv') he'⟩
theorem eqExec_padding {a b a' b' : Z0} (ha : ZEq a a') (hb : ZEq b b') (h : EqExec a b) : EqExec a' b' := by
  obtain ⟨n,t,hn,ht,he⟩ := h
  obtain ⟨u,hu,he'⟩ := run0_eq table n ha ht
  exact ⟨n,u,hn,hu,zeq_trans (zeq_symm he') (zeq_trans he hb)⟩

#print axioms eqExec_compose
#print axioms eqExec_padding
end BB6.Agent50F344Finite
