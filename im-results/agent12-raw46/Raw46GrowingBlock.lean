import WeightedTNF
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Generated.Raw46GrowingBlock
open BB6Coverage BB6.Agent13BlankDelay

/-- The two exact eight-slot source cylinders. The other four slots are
unassigned, not assumed to be nonhalting. -/
def sourceTable (e : Fin 6) : PartialMachine := fun s =>
  if s = (e,true) then some (some ⟨false,true,1⟩)
  else match s.1.val, s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true  => some (some ⟨true,true,e⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true  => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true  => some (some ⟨false,false,2⟩)
  | _,_ => none

abbrev sourceTableE := sourceTable 4
abbrev sourceTableF := sourceTable 5

structure Acts (e : Fin 6) (m : Machine) : Prop where
  a0 : m (0,false) = some ⟨true,true,1⟩
  b0 : m (1,false) = some ⟨true,true,2⟩
  b1 : m (1,true) = some ⟨true,true,e⟩
  c0 : m (2,false) = some ⟨false,true,3⟩
  c1 : m (2,true) = some ⟨false,true,0⟩
  d0 : m (3,false) = some ⟨true,false,3⟩
  d1 : m (3,true) = some ⟨false,false,2⟩
  e1 : m (e,true) = some ⟨false,true,1⟩

theorem acts_of_compatible (e : Fin 6) (he : e = 4 ∨ e = 5)
    (m : Machine) (hm : compatible (sourceTable e) m) : Acts e m := by
  rcases he with rfl | rfl <;>
    exact ⟨hm _ _ (by decide), hm _ _ (by decide), hm _ _ (by decide),
      hm _ _ (by decide), hm _ _ (by decide), hm _ _ (by decide),
      hm _ _ (by decide), hm _ _ (by decide)⟩

def aCfg (h : Int) (k : Nat) : Config :=
  ⟨0,h,fun x => decide (h < x ∧ x ≤ h+2*(k:Int))⟩

def bCfg (h : Int) (k i : Nat) : Config :=
  ⟨1,h+2*(i:Int)+1,fun x => decide
    (x=h ∨ (h<x ∧ x<h+2*(i:Int)+1 ∧ (x-h)%2=1) ∨
      (h+2*(i:Int)+1≤x ∧ x≤h+2*(k:Int)))⟩

def eCfg (e : Fin 6) (h : Int) (k i : Nat) : Config :=
  ⟨e,h+2*(i:Int)+2,(bCfg h k i).tape⟩

def cCfg (h : Int) (k j : Nat) : Config :=
  ⟨2,h+2*(j:Int),fun x => decide
    (x=h ∨ (h<x ∧ x<h+2*(j:Int) ∧ (x-h)%2=1) ∨
      (h+2*(j:Int)+2≤x ∧ x≤h+2*(k:Int)+3))⟩

def dPlus (h : Int) (k j : Nat) : Config :=
  ⟨3,h+2*(j:Int)+1,(cCfg h k j).tape⟩

def dAt (h : Int) (k j : Nat) : Config :=
  ⟨3,h+2*(j:Int),fun x =>
    decide (x=h+2*(j:Int)+1) || (cCfg h k j).tape x⟩

def dMinus (h : Int) (k j : Nat) : Config :=
  ⟨3,h+2*(j:Int)-1,fun x =>
    decide (x=h+2*(j:Int)) || (dAt h k j).tape x⟩

private theorem config_ext {c d : Config}
    (hs : c.state=d.state) (hh : c.head=d.head)
    (ht : ∀ x, c.tape x=d.tape x) : c=d := by
  cases c with
  | mk q h t =>
    cases d with
    | mk q' h' t' =>
      dsimp at hs hh ht
      subst q'
      subst h'
      have hT : t=t' := funext ht
      subst t'
      rfl

private theorem bool_ext {a b : Bool} (h : a=true ↔ b=true) : a=b := by
  cases a <;> cases b <;> simp_all

private theorem step_to (m : Machine) (c d : Config) (mv : Move)
    (ha : m (readSlot c) = some mv)
    (hs : mv.next=d.state)
    (hh : c.head + (if mv.right then 1 else -1)=d.head)
    (ht : ∀ x, (if x=c.head then mv.write else c.tape x)=d.tape x) :
    rawStep m c=some d := by
  unfold rawStep
  rw [ha]
  change some (applyMove c mv) = some d
  exact congrArg some (config_ext hs hh ht)

theorem a_step {e : Fin 6} {m : Machine} (a : Acts e m) (h : Int) (k : Nat) :
    rawStep m (aCfg h k) = some (bCfg h k 0) := by
  apply step_to m _ _ ⟨true,true,1⟩
  · have hr : readSlot (aCfg h k) = (0,false) := by
      simp [readSlot,aCfg]
    rw [hr]; exact a.a0
  · rfl
  · simp [aCfg,bCfg]
  · intro x
    apply bool_ext
    by_cases hx : x=h <;> simp [aCfg,bCfg,hx] <;> omega

theorem b_step {e : Fin 6} {m : Machine} (a : Acts e m)
    (h : Int) (k i : Nat) (hi : i<k) :
    rawStep m (bCfg h k i) = some (eCfg e h k i) := by
  apply step_to m _ _ ⟨true,true,e⟩
  · have hr : readSlot (bCfg h k i) = (1,true) := by
      simp [readSlot,bCfg] <;> omega
    rw [hr]; exact a.b1
  · rfl
  · simp [bCfg,eCfg] <;> omega
  · intro x
    apply bool_ext
    by_cases hx : x=h+2*(i:Int)+1 <;> simp [bCfg,eCfg,hx] <;> omega

theorem e_step {e : Fin 6} {m : Machine} (a : Acts e m)
    (h : Int) (k i : Nat) (hi : i<k) :
    rawStep m (eCfg e h k i) = some (bCfg h k (i+1)) := by
  apply step_to m _ _ ⟨false,true,1⟩
  · have hr : readSlot (eCfg e h k i) = (e,true) := by
      simp [readSlot,eCfg,bCfg] <;> omega
    rw [hr]; exact a.e1
  · rfl
  · simp [bCfg,eCfg] <;> omega
  · intro x
    apply bool_ext
    by_cases hx : x=h+2*(i:Int)+2 <;> simp [bCfg,eCfg,hx] <;> omega

theorem b_last {e : Fin 6} {m : Machine} (a : Acts e m) (h : Int) (k : Nat) :
    rawStep m (bCfg h k k) = some (cCfg h k (k+1)) := by
  apply step_to m _ _ ⟨true,true,2⟩
  · have hr : readSlot (bCfg h k k) = (1,false) := by
      simp [readSlot,bCfg] <;> omega
    rw [hr]; exact a.b0
  · rfl
  · simp [bCfg,cCfg] <;> omega
  · intro x
    apply bool_ext
    by_cases hx : x=h+2*(k:Int)+1 <;> simp [bCfg,cCfg,hx] <;> omega

theorem c_step {e : Fin 6} {m : Machine} (a : Acts e m)
    (h : Int) (k j : Nat) (hj : 0<j) :
    rawStep m (cCfg h k j) = some (dPlus h k j) := by
  apply step_to m _ _ ⟨false,true,3⟩
  · have hr : readSlot (cCfg h k j) = (2,false) := by
      simp [readSlot,cCfg] <;> omega
    rw [hr]; exact a.c0
  · rfl
  · simp [cCfg,dPlus]
  · intro x
    apply bool_ext
    by_cases hx : x=h+2*(j:Int) <;> simp [cCfg,dPlus,hx] <;> omega

theorem dplus_step {e : Fin 6} {m : Machine} (a : Acts e m)
    (h : Int) (k j : Nat) :
    rawStep m (dPlus h k j) = some (dAt h k j) := by
  apply step_to m _ _ ⟨true,false,3⟩
  · have hr : readSlot (dPlus h k j) = (3,false) := by
      simp [readSlot,dPlus,cCfg] <;> omega
    rw [hr]; exact a.d0
  · rfl
  · simp [dPlus,dAt] <;> omega
  · intro x
    apply bool_ext
    by_cases hx : x=h+2*(j:Int)+1 <;> simp [dPlus,dAt,cCfg,hx] <;> omega

theorem dat_step {e : Fin 6} {m : Machine} (a : Acts e m)
    (h : Int) (k j : Nat) (hj : 0<j) :
    rawStep m (dAt h k j) = some (dMinus h k j) := by
  apply step_to m _ _ ⟨true,false,3⟩
  · have hr : readSlot (dAt h k j) = (3,false) := by
      simp [readSlot,dAt,cCfg] <;> omega
    rw [hr]; exact a.d0
  · rfl
  · simp [dAt,dMinus] <;> omega
  · intro x
    apply bool_ext
    by_cases hx : x=h+2*(j:Int) <;> simp [dAt,dMinus,cCfg,hx] <;> omega

theorem dminus_step {e : Fin 6} {m : Machine} (a : Acts e m)
    (h : Int) (k j : Nat) (hj : 0<j) (hj' : j≤k+1) :
    rawStep m (dMinus h k j) = some (cCfg h k (j-1)) := by
  apply step_to m _ _ ⟨false,false,2⟩
  · have hr : readSlot (dMinus h k j) = (3,true) := by
      simp [readSlot,dMinus,dAt,cCfg] <;> omega
    rw [hr]; exact a.d1
  · rfl
  · simp [dMinus,cCfg] <;> omega
  · intro x
    apply bool_ext
    by_cases hx : x=h+2*(j:Int)-1 <;> simp [dMinus,dAt,cCfg,hx] <;> omega

theorem c_last {e : Fin 6} {m : Machine} (a : Acts e m) (h : Int) (k : Nat) :
    rawStep m (cCfg h k 0) = some (aCfg (h+1) (k+1)) := by
  apply step_to m _ _ ⟨false,true,0⟩
  · have hr : readSlot (cCfg h k 0) = (2,true) := by
      simp [readSlot,cCfg]
    rw [hr]; exact a.c1
  · rfl
  · simp [cCfg,aCfg]
  · intro x
    apply bool_ext
    by_cases hx : x=h <;> simp [cCfg,aCfg,hx] <;> omega

private theorem run_compose (m : Machine) (c : Config) (n k : Nat) :
    run m (n+k) c=(run m n c).bind (fun d => run m k d) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.add_succ,run,ih]
    simp [run,Option.bind_assoc]

theorem forward {e : Fin 6} {m : Machine} (a : Acts e m)
    (h : Int) (k i : Nat) (hi : i≤k) :
    run m (2*i) (bCfg h k 0)=some (bCfg h k i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 2*(i+1)=2*i+2 by omega, run_compose, ih (by omega)]
    simp [run,b_step a h k i (by omega),e_step a h k i (by omega)]

theorem backward {e : Fin 6} {m : Machine} (a : Acts e m)
    (h : Int) (k j : Nat) (hj : j≤k+1) :
    run m (4*j) (cCfg h k j)=some (cCfg h k 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 4*(j+1)=4+4*j by omega, run_compose]
    have hfour : run m 4 (cCfg h k (j+1)) = some (cCfg h k j) := by
      simp [run,c_step a h k (j+1) (by omega),dplus_step a h k (j+1),
        dat_step a h k (j+1) (by omega),dminus_step a h k (j+1) (by omega) hj]
    rw [hfour]
    exact ih (by omega)

theorem return_block {e : Fin 6} {m : Machine} (a : Acts e m)
    (h : Int) (k : Nat) :
    run m (6*k+7) (aCfg h k)=some (aCfg (h+1) (k+1)) := by
  have h1 : run m 1 (aCfg h k)=some (bCfg h k 0) := by
    simpa [run] using a_step a h k
  have h2 := forward a h k k (Nat.le_refl k)
  have h3 : run m 1 (bCfg h k k)=some (cCfg h k (k+1)) := by
    simpa [run] using b_last a h k
  have h4 := backward a h k (k+1) (Nat.le_refl (k+1))
  have h5 : run m 1 (cCfg h k 0)=some (aCfg (h+1) (k+1)) := by
    simpa [run] using c_last a h k
  rw [show 6*k+7=1+2*k+1+4*(k+1)+1 by omega]
  simp only [run_compose, h1, h2, h3, h4, h5, Option.bind_some]

def returnTime : Nat → Nat
  | 0 => 0
  | k+1 => returnTime k + (6*k+7)

theorem returnTime_ge (k : Nat) : k≤returnTime k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [returnTime]; omega

theorem blank_eq : blank=aCfg 0 0 := by
  apply config_ext
  · rfl
  · rfl
  · intro x
    apply bool_ext
    simp [blank,aCfg] <;> omega

theorem blank_returns {e : Fin 6} {m : Machine} (a : Acts e m) (k : Nat) :
    run m (returnTime k) blank=some (aCfg (k:Int) k) := by
  induction k with
  | zero => simpa [returnTime,run] using congrArg some blank_eq
  | succ k ih =>
    rw [returnTime,run_compose,ih]
    simpa using return_block a (k:Int) k

theorem never {e : Fin 6} (he : e=4 ∨ e=5) (m : Machine)
    (hm : compatible (sourceTable e) m) : NeverHalts m := by
  have a := acts_of_compatible e he m hm
  intro n
  cases h : run m n blank with
  | some c => rfl
  | none =>
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (returnTime_ge n)
    have hn : run m (returnTime n) blank = none := by
      rw [hj]
      exact run_none_add m blank n j h
    rw [blank_returns a n] at hn
    contradiction

theorem safeE (m : Machine) (hm : compatible sourceTableE m) : WeightedBound 7014 m :=
  weighted_never 7014 m (never (e:=4) (Or.inl rfl) m hm)

theorem safeF (m : Machine) (hm : compatible sourceTableF m) : WeightedBound 7014 m :=
  weighted_never 7014 m (never (e:=5) (Or.inr rfl) m hm)

/-- Joint source-cylinder verdict for the axiom audit. -/
theorem both_safe :
    (∀ m, compatible sourceTableE m → WeightedBound 7014 m) ∧
    (∀ m, compatible sourceTableF m → WeightedBound 7014 m) :=
  ⟨safeE, safeF⟩

#print axioms both_safe
#print axioms return_block
#print axioms blank_returns
#print axioms safeE
#print axioms safeF
end BB6Generated.Raw46GrowingBlock
