import SweepPumping
namespace BB6.Agent32Raw30OneREOneRFUnary
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def table (v : Bool) : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨true,true,3⟩)
  | 5,true => some (some (if v then ⟨false,true,3⟩ else ⟨true,true,0⟩))
  | _,_ => none

def o (n : Nat) := rep [true] n
def z (n : Nat) := rep [false] n
theorem rep_add (P : List Bool) (a b : Nat) : rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega,rep,rep,ih,List.append_assoc]
theorem o_add (a b : Nat) : o (a+b)=o a++o b := rep_add _ _ _
theorem z_add (a b : Nat) : z (a+b)=z a++z b := rep_add _ _ _
def F (n : Nat) (R : List Bool) : Z0 := ⟨5,false::(o n++[false]),R⟩
def G (n : Nat) : Z0 := ⟨5,true::(o n++[false]),[]⟩

theorem sweepOne (v : Bool) (L R : List Bool) :
    run0 (table v) 3 ⟨1,true::(true::L),R⟩ =
      some ⟨1,true::L,false::R⟩ := by cases v <;> rfl
theorem sweep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (3*n) ⟨1,true::(o n++L),R⟩ =
      some ⟨1,true::L,z n++R⟩ := by
  have h := sweepL (table v) 1 [true] [] [true] [false] 3 (sweepOne v) n L R
  simpa only [o,z,List.nil_append,List.cons_append] using h

theorem enter (v : Bool) (n : Nat) (Y : List Bool) :
    run0 (table v) 2 (F n (false::Y)) =
      some ⟨1,true::(o n++[false]),true::Y⟩ := by cases v <;> rfl
theorem enterEmpty (v : Bool) (n : Nat) :
    run0 (table v) 2 (F n []) =
      some ⟨1,true::(o n++[false]),[true]⟩ := by cases v <;> rfl
theorem resetEnd (v : Bool) (X : List Bool) :
    run0 (table v) 10 ⟨1,[true,false],z 6++X⟩ = some (F 6 X) := by cases v <;> rfl
theorem reset (v : Bool) (k : Nat) (Y : List Bool) :
    run0 (table v) (2+3*(6+k)+10) (F (6+k) (false::Y)) =
      some (F 6 (z k++true::Y)) := by
  have h := join0 (enter v (6+k) Y) (sweep v (6+k) [false] (true::Y))
  rw [z_add,List.append_assoc] at h
  exact join0 h (resetEnd v (z k++true::Y))
theorem resetEmpty (v : Bool) (k : Nat) :
    run0 (table v) (2+3*(6+k)+10) (F (6+k) []) =
      some (F 6 (z k++[true])) := by
  have h := join0 (enterEmpty v (6+k)) (sweep v (6+k) [false] [true])
  rw [z_add,List.append_assoc] at h
  exact join0 h (resetEnd v (z k++[true]))

theorem one (v : Bool) (n : Nat) (Y : List Bool) :
    run0 (table v) 9 (F n (true::(z 6++Y))) = some (F (7+n) Y) := by
  rw [F,F,o_add]
  cases v <;> rfl
theorem final (v : Bool) (n : Nat) :
    run0 (table v) 9 (F n (true::(z 5++[true]))) = some (G (7+n)) := by
  rw [F,G,o_add]
  cases v <;> rfl
theorem short (v : Bool) (n : Nat) :
    run0 (table v) 6 (F n [true,false,false,true]) = some (F (6+n) []) := by
  rw [F,F,o_add]
  cases v <;> rfl
theorem growth38 (n : Nat) :
    run0 (table false) 8 (G n) = some (F (6+n) []) := by
  rw [G,F,o_add]
  rfl
theorem growth46 (n : Nat) :
    run0 (table true) 5 (G n) = some (F (3+n) []) := by
  rw [G,F,o_add]
  rfl

def Q : List Bool := z 7
theorem qrep (k : Nat) : rep Q k = z (7*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep,ih,show 7*(k+1)=7+7*k by omega,z_add]
    rfl

def C (k : Nat) (R : List Bool) : Z0 := F (6+7*k) R
def Reach (v : Bool) (a b : Z0) : Prop := ∃ t : Nat, run0 (table v) t a = some b
theorem Reach.trans {v : Bool} {a b c : Z0} (h : Reach v a b) (g : Reach v b c) : Reach v a c := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := g
  exact ⟨t+u,join0 ht hu⟩
theorem Reach.refl (v : Bool) (a : Z0) : Reach v a a := ⟨0,rfl⟩

theorem consumeOne (v : Bool) (k : Nat) (Y : List Bool) :
    Reach v (C k (true::(z 6++Y))) (C (k+1) Y) := by
  refine ⟨9,?_⟩
  have h := one v (6+7*k) Y
  rw [show 7+(6+7*k)=6+7*(k+1) by omega] at h
  exact h

theorem fill (v : Bool) (k : Nat) :
    ∀ Y : List Bool, Reach v (C 0 (rep Q k++Y)) (C k Y) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro Y
    cases k with
    | zero => exact Reach.refl v _
    | succ k =>
      have h := ih k (by omega) (Q++Y)
      have hr := reset v (7*k) (z 6++Y)
      rw [← qrep] at hr
      have h0 : Reach v (C k (Q++Y)) (C 0 (rep Q k++true::(z 6++Y))) := by
        exact ⟨2+3*(6+7*k)+10,hr⟩
      have h1 := ih k (by omega) (true::(z 6++Y))
      have h2 := consumeOne v k Y
      have h3 := h.trans (h0.trans (h1.trans h2))
      rw [← List.append_assoc,rep_snoc Q k] at h3
      simpa only [rep,List.append_assoc] using h3

theorem endLong (v : Bool) (k : Nat) :
    Reach v (C 0 (rep Q k++(z 6++[true]))) (G (13+7*k)) := by
  have h := fill v k (z 6++[true])
  have hr := reset v (7*k) (z 5++[true])
  rw [← qrep] at hr
  have h0 : Reach v (C k (z 6++[true])) (C 0 (rep Q k++true::(z 5++[true]))) := ⟨_,hr⟩
  have h1 := fill v k (true::(z 5++[true]))
  have h2 := final v (6+7*k)
  rw [show 7+(6+7*k)=13+7*k by omega] at h2
  exact h.trans (h0.trans (h1.trans ⟨9,h2⟩))

theorem endShort (v : Bool) (k : Nat) :
    Reach v (C 0 (rep Q k++(z 3++[true]))) (F (12+7*k) []) := by
  have h := fill v k (z 3++[true])
  have hr := reset v (7*k) (z 2++[true])
  rw [← qrep] at hr
  have h0 : Reach v (C k (z 3++[true])) (C 0 (rep Q k++true::(z 2++[true]))) := ⟨_,hr⟩
  have h1 := fill v k (true::(z 2++[true]))
  have h2 := short v (6+7*k)
  rw [show 6+(6+7*k)=12+7*k by omega] at h2
  exact h.trans (h0.trans (h1.trans ⟨6,h2⟩))

def S (k : Nat) : Z0 := F (12+7*k) []
theorem epoch38 (k : Nat) :
    ∃ t : Nat, 0<t ∧ run0 (table false) t (S k) = some (S (k+1)) := by
  have h := resetEmpty false (7*k+6)
  rw [z_add,← qrep] at h
  have h0 : run0 (table false) (2+3*(6+(7*k+6))+10) (S k) =
      some (C 0 (rep Q k++(z 6++[true]))) := by
    rw [show 6+(7*k+6)=12+7*k by omega] at h ⊢
    simpa only [S,C,Nat.mul_zero,Nat.add_zero,List.append_assoc] using h
  obtain ⟨t,ht⟩ := endLong false k
  have h1 := growth38 (13+7*k)
  rw [show 6+(13+7*k)=12+7*(k+1) by omega] at h1
  exact ⟨_,by omega,join0 (join0 h0 ht) h1⟩

theorem epoch46 (k : Nat) :
    ∃ t : Nat, 0<t ∧ run0 (table true) t (S k) = some (S (k+1)) := by
  have h := resetEmpty true (7*k+6)
  rw [z_add,← qrep] at h
  have h0 : run0 (table true) (2+3*(6+(7*k+6))+10) (S k) =
      some (C 0 (rep Q k++(z 6++[true]))) := by
    rw [show 6+(7*k+6)=12+7*k by omega] at h ⊢
    simpa only [S,C,Nat.mul_zero,Nat.add_zero,List.append_assoc] using h
  obtain ⟨t,ht⟩ := endLong true k
  have h1 := growth46 (13+7*k)
  rw [show 3+(13+7*k)=6+(7*(k+1)+3) by omega] at h1
  have h2 := resetEmpty true (7*(k+1)+3)
  rw [z_add,← qrep] at h2
  obtain ⟨u,hu⟩ := endShort true (k+1)
  have h3 := join0 (join0 (join0 h0 ht) h1) h2
  refine ⟨(2+3*(6+(7*k+6))+10)+t+5+(2+3*(6+(7*(k+1)+3))+10)+u,by omega,?_⟩
  exact join0 (by simpa only [C,Nat.mul_zero,Nat.add_zero,List.append_assoc] using h3) hu

theorem seed38 : run0 (table false) 42 ⟨0,[],[]⟩ = some (S 0) := by rfl
theorem seed46 : run0 (table true) 114 ⟨0,[],[]⟩ = some (S 0) := by rfl
theorem prefixes (v : Bool) (n : Nat) :
    ∃ t : Nat, n ≤ t ∧ run0 (table v) t ⟨0,[],[]⟩ = some (S n) := by
  induction n with
  | zero =>
    cases v
    · exact ⟨42,by decide,seed38⟩
    · exact ⟨114,by decide,seed46⟩
  | succ n ih =>
    obtain ⟨t,ht,h⟩ := ih
    have ep : ∃ u : Nat, 0<u ∧ run0 (table v) u (S n) = some (S (n+1)) := by
      cases v
      · exact epoch38 n
      · exact epoch46 n
    obtain ⟨u,hu,g⟩ := ep
    exact ⟨t+u,by omega,join0 h g⟩

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro a
  obtain ⟨t,ha,hr⟩ := prefixes v a
  have hz : (zrun (table v) t BB6Coverage.Agent31Pump.start).map project = some (S a) :=
    (run_project (table v) t BB6Coverage.Agent31Pump.start).trans hr
  cases e : zrun (table v) t BB6Coverage.Agent31Pump.start with
  | none => simp [e] at hz
  | some w =>
    have H := zrun_sound (table v) m hm t BB6Coverage.Agent31Pump.start w e
    rw [start_embed] at H
    rw [show t=a+(t-a) by omega,run_append] at H
    cases he : run m a blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms never
namespace R38
def table : PartialMachine := BB6.Agent32Raw30OneREOneRFUnary.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneREOneRFUnary.never false m hm
#print axioms never
end R38
namespace R46
def table : PartialMachine := BB6.Agent32Raw30OneREOneRFUnary.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneREOneRFUnary.never true m hm
#print axioms never
end R46
end BB6.Agent32Raw30OneREOneRFUnary
