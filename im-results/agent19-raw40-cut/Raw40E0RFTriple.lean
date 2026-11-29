import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E0RFTriple
open BB6Coverage BB6Coverage.Agent31Pump

/-- false: leaf 2588 (B1=0LF); true: leaf 2590 (B1=1RB). -/
def table (v : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (if v then ⟨true,true,1⟩ else ⟨false,false,5⟩))
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

abbrev U (n : Nat) := List.replicate n true
abbrev V (n : Nat) := List.replicate n false
def digit (b : Bool) : List Bool := [b,b,b]
def sentinel : List Bool := [false,false,true,true,true]
def enc : List Bool → List Bool
  | [] => sentinel
  | b::bs => digit b ++ enc bs

def home (xs : List Bool) : Z0 := ⟨4,[false],[false,false]++enc xs⟩
def scan (v : Bool) (n : Nat) (w : List Bool) : Z0 :=
  if v then ⟨1,w.headD false::(U (2+3*n)++[false]),w.tail⟩
  else ⟨0,false::(U (1+3*n)++[false]),w⟩
def entryCost (v : Bool) : Nat := if v then 29 else 33
def startCost (v : Bool) : Nat := if v then 5 else 4
def carryCost (v : Bool) : Nat := if v then 3 else 9
def zeroCost (v : Bool) : Nat := if v then 5 else 6
def overflowCost (v : Bool) : Nat := if v then 12 else 19

theorem enc_zeros (n : Nat) (xs : List Bool) :
    enc (List.replicate n false++xs) = V (3*n)++enc xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,enc,ih,digit]
    simp only [V,show 3*(n+1)=3+3*n by omega,← List.replicate_append_replicate,List.append_assoc]
    rfl

theorem entry (v : Bool) : run0 (table v) (entryCost v) ⟨0,[],[]⟩ = some (home []) := by
  cases v <;> rfl

theorem startScan (v : Bool) (xs : List Bool) :
    run0 (table v) (startCost v) (home xs) = some (scan v 0 (enc xs)) := by
  cases v <;> cases xs with
  | nil => rfl
  | cons b bs => cases b <;> rfl

theorem scanOne (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (carryCost v) (scan v n (digit true++R)) =
    some (scan v (n+1) R) := by
  have h1 : 1+3*(n+1)=3+(1+3*n) := by omega
  have h2 : 2+3*(n+1)=3+(2+3*n) := by omega
  cases v <;> simp only [U,scan, Bool.false_eq_true,ite_false,ite_true,h1,h2,← List.replicate_append_replicate,List.append_assoc] <;> cases R <;> rfl

theorem scanZero (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (zeroCost v) (scan v n (digit false++R)) =
    some ⟨0,U (2+3*n)++[false],digit true++R⟩ := by
  have h : 2+3*n=1+(1+3*n) := by omega
  cases v <;> simp only [U,scan,Bool.false_eq_true,ite_false,ite_true,h,← List.replicate_append_replicate,List.append_assoc] <;> rfl

theorem overflow (v : Bool) (n : Nat) :
    run0 (table v) (overflowCost v) (scan v n sentinel) =
    some ⟨0,U (7+3*n)++[false],[true,true,true]⟩ := by
  cases v with
  | false =>
    rw [show 7+3*n=6+(1+3*n) by omega]
    simp only [U,scan,Bool.false_eq_true,ite_false,← List.replicate_append_replicate,List.append_assoc]
    rfl
  | true =>
    rw [show 7+3*n=5+(2+3*n) by omega]
    simp only [U,scan,ite_true,← List.replicate_append_replicate,List.append_assoc]
    rfl

theorem cleanE (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) n ⟨4,U n++[false],R⟩ = some ⟨4,[false],V n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h : run0 (table v) 1 ⟨4,true::(U n++[false]),R⟩ =
        some ⟨4,U n++[false],false::R⟩ := by rfl
    have H := join0 h (ih (false::R))
    have e : V (n+1)++R = V n++false::R := by
      simp only [V,← List.replicate_append_replicate,List.append_assoc]; rfl
    rw [e,show n+1=1+n by omega]
    have eL : U (1+n) = true::U n := by
      simp only [U,← List.replicate_append_replicate]; rfl
    rw [eL]
    simpa only [U,List.replicate_succ,List.cons_append] using H

theorem cleanA (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (n+1) ⟨0,true::(U n++[false]),R⟩ =
    some ⟨4,[false],V (n+1)++R⟩ := by
  have h : run0 (table v) 1 ⟨0,true::(U n++[false]),R⟩ =
      some ⟨4,U n++[false],false::R⟩ := by rfl
  have H := join0 h (cleanE v n (false::R))
  have e : V (n+1)++R = V n++false::R := by
    simp only [V,← List.replicate_append_replicate,List.append_assoc]; rfl
  rw [e,show n+1=1+n by omega]
  exact H

theorem resume (v : Bool) (xs : List Bool) (n : Nat) :
    ∃ t ys, 0<t ∧ run0 (table v) t (scan v n (enc xs)) = some (home ys) := by
  induction xs generalizing n with
  | nil =>
    have h := overflow v n
    have h' : U (7+3*n)++[false] = true::(U (6+3*n)++[false]) := by
      simp only [U,show 7+3*n=1+(6+3*n) by omega,← List.replicate_append_replicate,List.append_assoc]
      rfl
    rw [h'] at h
    have H := join0 h (cleanA v (6+3*n) [true,true,true])
    refine ⟨overflowCost v+(6+3*n+1),List.replicate (n+1) false,by omega,?_⟩
    have eq : V (6+3*n+1)++[true,true,true] = [false,false]++enc (List.replicate (n+1) false) := by
      have he := enc_zeros (n+1) []
      rw [List.append_nil] at he
      rw [he]
      simp only [V,enc,sentinel,show 6+3*n+1=2+(3*(n+1)+2) by omega,← List.replicate_append_replicate,List.append_assoc]
      rfl
    rw [eq] at H
    exact H
  | cons b xs ih =>
    cases b with
    | false =>
      have h := scanZero v n (enc xs)
      have h' : U (2+3*n)++[false] = true::(U (1+3*n)++[false]) := by
        simp only [U,show 2+3*n=1+(1+3*n) by omega,← List.replicate_append_replicate,List.append_assoc]
        rfl
      rw [h'] at h
      have H := join0 h (cleanA v (1+3*n) (digit true++enc xs))
      refine ⟨zeroCost v+(1+3*n+1),List.replicate n false++true::xs,by omega,?_⟩
      have eq : V (1+3*n+1)++(digit true++enc xs) = [false,false]++enc (List.replicate n false++true::xs) := by
        rw [enc_zeros]
        simp only [V,enc,show 1+3*n+1=2+3*n by omega,← List.replicate_append_replicate,List.append_assoc]
        rfl
      rw [eq] at H
      exact H
    | true =>
      have h := scanOne v n (enc xs)
      obtain ⟨t,ys,ht,hr⟩ := ih (n+1)
      exact ⟨carryCost v+t,ys,by omega,join0 h hr⟩

theorem arbitrary (v : Bool) (k : Nat) : ∃ t w, k≤t ∧ run0 (table v) t ⟨0,[],[]⟩ = some (home w) := by
  induction k with
  | zero => exact ⟨entryCost v,[],by omega,entry v⟩
  | succ k ih =>
    obtain ⟨t,w,ht,hr⟩ := ih
    obtain ⟨d,u,hd,hs⟩ := resume v w 0
    exact ⟨t+(startCost v+d),u,by omega,join0 hr (join0 (startScan v w) hs)⟩

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,w,ht,hr⟩ := arbitrary v n
  have hproj : (BB6Coverage.Agent50Zipper.zrun (table v) t start).map project = some (home w) :=
    (run_project (table v) t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun (table v) t start with
  | none => simp [h] at hproj
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound (table v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl


namespace M2588
def table := E0RFTriple.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := E0RFTriple.never false m hm
#print axioms never
end M2588
namespace M2590
def table := E0RFTriple.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := E0RFTriple.never true m hm
#print axioms never
end M2590
#print axioms arbitrary
end BB6.Agent19Raw40.E0RFTriple
