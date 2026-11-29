import SweepPumping
set_option maxRecDepth 100000

namespace BB6.Agent24Raw45Pad
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- Infinite, zero-padded semantics for the finite zipper sides. -/
def cell (xs : List Bool) : Nat → Bool
  | 0 => xs.headD false
  | n+1 => cell xs.tail n

def SideEq (a b : List Bool) : Prop := ∀ n, cell a n = cell b n

theorem sideRefl (a : List Bool) : SideEq a a := fun _ => rfl
theorem sideSymm {a b : List Bool} (h : SideEq a b) : SideEq b a :=
  fun n => (h n).symm
theorem sideTrans {a b c : List Bool} (h : SideEq a b) (g : SideEq b c) : SideEq a c :=
  fun n => (h n).trans (g n)

theorem sideHead {a b : List Bool} (h : SideEq a b) :
    a.headD false = b.headD false := h 0
theorem sideTail {a b : List Bool} (h : SideEq a b) : SideEq a.tail b.tail :=
  fun n => h (n+1)

theorem sideCons {a b : List Bool} {x y : Bool} (hxy : x = y) (h : SideEq a b) :
    SideEq (x::a) (y::b) := by
  intro n
  cases n with
  | zero => exact hxy
  | succ n => exact h n

theorem sideAppend (xs : List Bool) {a b : List Bool} (h : SideEq a b) :
    SideEq (xs++a) (xs++b) := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact sideCons rfl ih

theorem zeroEq : SideEq [] [false] := by
  intro n
  cases n <;> rfl

theorem padFalse (xs : List Bool) : SideEq xs (xs++[false]) := by
  simpa only [List.append_nil] using sideAppend xs zeroEq

theorem padFalseTwice (xs : List Bool) : SideEq xs (xs++[false,false]) := by
  have h := sideTrans (padFalse xs) (padFalse (xs++[false]))
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

def Same (a b : Z0) : Prop :=
  a.q = b.q ∧ SideEq a.l b.l ∧ SideEq a.r b.r

theorem sameRefl (a : Z0) : Same a a := ⟨rfl,sideRefl a.l,sideRefl a.r⟩
theorem sameSymm {a b : Z0} (h : Same a b) : Same b a :=
  ⟨h.1.symm,sideSymm h.2.1,sideSymm h.2.2⟩
theorem sameTrans {a b c : Z0} (h : Same a b) (g : Same b c) : Same a c :=
  ⟨h.1.trans g.1,sideTrans h.2.1 g.2.1,sideTrans h.2.2 g.2.2⟩

theorem moveCongr (mv : Move) {a b : Z0} (h : Same a b) :
    Same (move0 mv a) (move0 mv b) := by
  rcases a with ⟨qa,la,ra⟩
  rcases b with ⟨qb,lb,rb⟩
  obtain ⟨_,hl,hr⟩ := h
  cases hd : mv.right
  · simpa [move0,hd] using
      (show Same ⟨mv.next,la.tail,mv.write::ra⟩ ⟨mv.next,lb.tail,mv.write::rb⟩ from
        ⟨rfl,sideTail hl,sideCons rfl hr⟩)
  · simpa [move0,hd] using
      (show Same ⟨mv.next,ra.headD false::mv.write::la.tail,ra.tail⟩
                 ⟨mv.next,rb.headD false::mv.write::lb.tail,rb.tail⟩ from
        ⟨rfl,sideCons (sideHead hr) (sideCons rfl (sideTail hl)),sideTail hr⟩)

theorem stepTransport {p : PartialMachine} {a b a' : Z0}
    (h : Same a b) (ha : step0 p a = some a') :
    ∃ b', step0 p b = some b' ∧ Same a' b' := by
  have hh := sideHead h.2.1
  have hp : p (a.q,a.l.headD false) = p (b.q,b.l.headD false) := by
    rw [h.1,hh]
  cases hv : (p (a.q,a.l.headD false)).bind id with
  | none =>
    unfold step0 at ha
    rw [hv] at ha
    contradiction
  | some mv =>
    have hvb : (p (b.q,b.l.headD false)).bind id = some mv := by
      rw [← hp,hv]
    have ha0 : step0 p a = some (move0 mv a) := by
      unfold step0
      rw [hv]
      rfl
    have hb0 : step0 p b = some (move0 mv b) := by
      unfold step0
      rw [hvb]
      rfl
    have e : move0 mv a = a' := Option.some.inj (ha0.symm.trans ha)
    refine ⟨move0 mv b,hb0,?_⟩
    rw [← e]
    exact moveCongr mv h

theorem runTransport {p : PartialMachine} (n : Nat) {a b a' : Z0}
    (h : Same a b) (ha : run0 p n a = some a') :
    ∃ b', run0 p n b = some b' ∧ Same a' b' := by
  induction n generalizing a b a' with
  | zero =>
    have e : a = a' := Option.some.inj ha
    exact ⟨b,rfl,e ▸ h⟩
  | succ n ih =>
    cases hs : step0 p a with
    | none => simp [run0,hs] at ha
    | some aa =>
      have hra : run0 p n aa = some a' := by simpa [run0,hs] using ha
      obtain ⟨bb,hb,hab⟩ := stepTransport h hs
      obtain ⟨b',hrb,hh⟩ := ih hab hra
      exact ⟨b',by simpa [run0,hb] using hrb,hh⟩

/-- Exact primitive reachability with harmless trailing-zero padding. -/
def Reach (p : PartialMachine) (n : Nat) (a b : Z0) : Prop :=
  ∃ c, run0 p n a = some c ∧ Same c b

theorem exactReach {p : PartialMachine} {n : Nat} {a b : Z0}
    (h : run0 p n a = some b) : Reach p n a b := ⟨b,h,sameRefl b⟩

theorem reachRefl (p : PartialMachine) (a : Z0) : Reach p 0 a a :=
  exactReach rfl

theorem outCongr {p : PartialMachine} {n : Nat} {a b b' : Z0}
    (h : Reach p n a b) (e : Same b b') : Reach p n a b' := by
  obtain ⟨c,hc,ec⟩ := h
  exact ⟨c,hc,sameTrans ec e⟩

theorem inCongr {p : PartialMachine} {n : Nat} {a a' b : Z0}
    (h : Reach p n a b) (e : Same a a') : Reach p n a' b := by
  obtain ⟨c,hc,ec⟩ := h
  obtain ⟨c',hc',ecc⟩ := runTransport n e hc
  exact ⟨c',hc',sameTrans (sameSymm ecc) ec⟩

theorem joinR {p : PartialMachine} {n k : Nat} {a b c : Z0}
    (h : Reach p n a b) (g : Reach p k b c) : Reach p (n+k) a c := by
  obtain ⟨u,hu,eu⟩ := h
  obtain ⟨v,hv,ev⟩ := inCongr g (sameSymm eu)
  exact ⟨v,join0 hu hv,ev⟩

/-- A framed binary counter traversed entirely via padded primitive reachability. -/
def cost (resetCost : Nat → Nat) (putCost : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2*cost resetCost putCost n+resetCost n+putCost

theorem counter (p : PartialMachine) (A : Nat → List Bool → Z0) (Z I : List Bool)
    (resetCost : Nat → Nat) (putCost : Nat)
    (reset : ∀ n R, Reach p (resetCost n) (A n (Z++R)) (A 0 (rep Z n++I++R)))
    (put : ∀ n R, Reach p putCost (A n (I++R)) (A (n+1) R))
    (n : Nat) (R : List Bool) :
    Reach p (cost resetCost putCost n) (A 0 (rep Z n++R)) (A n R) := by
  induction n generalizing R with
  | zero => exact reachRefl p (A 0 R)
  | succ n ih =>
    have h1 := ih (Z++R)
    have e : rep Z (n+1)++R = rep Z n++(Z++R) := by
      rw [← List.append_assoc,rep_snoc];rfl
    rw [← e] at h1
    have h2 := reset n R
    have h3 : Reach p (cost resetCost putCost n) (A 0 (rep Z n++I++R)) (A n (I++R)) := by
      simpa only [List.append_assoc] using ih (I++R)
    have h4 := put n R
    have H := joinR (joinR (joinR h1 h2) h3) h4
    have t : cost resetCost putCost n+resetCost n+cost resetCost putCost n+putCost =
        cost resetCost putCost (n+1) := by simp only [cost];omega
    simpa only [t] using H

/-- Count when the lowest digit is already in its carry-ready state. -/
def skipCost (resetCost : Nat → Nat) (putCost : Nat) : Nat → Nat
  | 0 => putCost
  | n+1 => skipCost resetCost putCost n + resetCost (n+1) +
      cost resetCost putCost (n+1) + putCost

theorem counterZero (p : PartialMachine) (A : Nat → List Bool → Z0) (Z I : List Bool)
    (resetCost : Nat → Nat) (putCost : Nat)
    (reset : ∀ n R, Reach p (resetCost n) (A n (Z++R)) (A 0 (rep Z n++I++R)))
    (put : ∀ n R, Reach p putCost (A n (I++R)) (A (n+1) R))
    (n : Nat) (R : List Bool) :
    Reach p (skipCost resetCost putCost n) (A 0 (I++(rep Z n++R))) (A (n+1) R) := by
  induction n generalizing R with
  | zero => exact put 0 R
  | succ n ih =>
    have h1 := ih (Z++R)
    have e : rep Z (n+1)++R = rep Z n++(Z++R) := by
      rw [← List.append_assoc,rep_snoc];rfl
    rw [← e] at h1
    have h2 := reset (n+1) R
    have h3 := counter p A Z I resetCost putCost reset put (n+1) (I++R)
    have h3' : Reach p (cost resetCost putCost (n+1)) (A 0 (rep Z (n+1)++I++R)) (A (n+1) (I++R)) := by
      simpa only [List.append_assoc] using h3
    have h4 := put (n+1) R
    exact joinR (joinR (joinR h1 h2) h3') h4

theorem never_of_growth (p : PartialMachine) (family : Nat → Z0)
    (entry : Nat) (epoch : Nat → Nat)
    (first : Reach p entry ⟨0,[],[]⟩ (family 0))
    (positive : ∀ k, 0 < epoch k)
    (growth : ∀ k, Reach p (epoch k) (family k) (family (k+1)))
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t, k ≤ t ∧ Reach p t ⟨0,[],[]⟩ (family k) := by
    intro k
    induction k with
    | zero => exact ⟨entry,by omega,first⟩
    | succ k ih =>
      obtain ⟨t,ht,hr⟩ := ih
      have hp := positive k
      exact ⟨t+epoch k,by omega,joinR hr (growth k)⟩
  intro n
  obtain ⟨t,ht,hr⟩ := arbitrary n
  obtain ⟨c,hc,_⟩ := hr
  have hz : (zrun p t BB6Coverage.Agent31Pump.start).map project = some c :=
    (run_project p t BB6Coverage.Agent31Pump.start).trans hc
  cases he : zrun p t BB6Coverage.Agent31Pump.start with
  | none => simp [he] at hz
  | some z =>
    have H := zrun_sound p m hm t BB6Coverage.Agent31Pump.start z he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases h : run m n blank with
    | none => simp [h] at H
    | some _ => rfl

#print axioms runTransport
#print axioms counter
#print axioms counterZero
#print axioms never_of_growth
end BB6.Agent24Raw45Pad
