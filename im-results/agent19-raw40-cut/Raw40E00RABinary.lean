import SweepPumping
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E00RABinary
open BB6Coverage BB6Coverage.Agent31Pump

def P : List Bool := [false,true,true,true]
def O : List Bool := [true,true,true,true,true]
def Z : List Bool := [false,false,false,false,false]
def Z4 : List Bool := [false,false,false,false]
def D1 : List Bool := [false,false,true,true,true]
def cfg (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,R.headD false::L,R.tail⟩
def home (R : List Bool) : Z0 := cfg 0 [false] (P++R)

inductive Digits : List Bool → Prop where
  | nil : Digits []
  | d0 {R} : Digits R → Digits (Z++R)
  | d1 {R} : Digits R → Digits (D1++R)

structure Rules (p : PartialMachine) (c : Nat) : Prop where
  entry : run0 p 8 ⟨0,[],[]⟩ = some (home [])
  carryOne : ∀ L R, run0 p c (cfg 0 L (P++[false]++R)) = some (cfg 0 (O++L) R)
  carryNil : ∀ L, run0 p c (cfg 0 L P) = some (cfg 0 (O++L) [])
  fill : ∀ L R, run0 p 7 (cfg 0 L (Z4++R)) = some ⟨4,L,P++R⟩
  fillNil : ∀ L, run0 p 7 (cfg 0 L []) = some ⟨4,L,P⟩
  erase : ∀ L R, run0 p 5 ⟨4,O++L,R⟩ = some ⟨4,L,Z++R⟩
  finish : ∀ R, run0 p 1 ⟨4,[false],R⟩ = some (cfg 0 [false] R)
  reset : ∀ R, run0 p 8 (cfg 0 [false] (Z++R)) = some (cfg 0 [false] (P++[false]++R))

theorem zero_comm (n : Nat) : [false]++rep Z n = rep Z n++[false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [false]++(Z++rep Z n) = (Z++rep Z n)++[false]
    calc
      _ = Z++([false]++rep Z n) := rfl
      _ = Z++(rep Z n++[false]) := by rw [ih]
      _ = _ := by rw [List.append_assoc]

theorem restore (p : PartialMachine) (c : Nat) (h : Rules p c) (n : Nat) (R : List Bool) :
    run0 p (5*(n+1)+1+8) ⟨4,rep O (n+1)++[false],P++R⟩ =
      some (home (rep Z n++D1++R)) := by
  have h1 := sweepL p 4 [] [] O Z 5 h.erase (n+1) [false] (P++R)
  simp only [List.nil_append] at h1
  have h2 := join0 h1 (h.finish _)
  have h2' : run0 p (5*(n+1)+1) ⟨4,rep O (n+1)++[false],P++R⟩ =
      some (cfg 0 [false] (Z++(rep Z n++P++R))) := by
    simpa only [rep,List.append_assoc] using h2
  have h3 := join0 h2' (h.reset (rep Z n++P++R))
  have hw : P++[false]++(rep Z n++P++R) = P++(rep Z n++D1++R) := by
    calc
      _ = P++(([false]++rep Z n)++(P++R)) := by simp only [List.append_assoc]
      _ = P++((rep Z n++[false])++(P++R)) := by rw [zero_comm]
      _ = _ := by simp only [List.append_assoc]; rfl
  simpa only [home,hw] using h3

theorem carry (p : PartialMachine) (c : Nat) (h : Rules p c) (n : Nat)
    {R : List Bool} (hd : Digits R) :
    ∃ t S, 0<t ∧ Digits S ∧
      run0 p t (cfg 0 (rep O n++[false]) (P++R)) = some (home (rep Z n++S)) := by
  induction hd generalizing n with
  | nil =>
    have h1 := h.carryNil (rep O n++[false])
    have h2 := h.fillNil (O++(rep O n++[false]))
    have H := join0 h1 h2
    have H' : run0 p (c+7) (cfg 0 (rep O n++[false]) (P++[])) =
        some ⟨4,rep O (n+1)++[false],P++[]⟩ := by
      simpa only [rep,List.append_assoc,List.append_nil] using H
    exact ⟨_,D1,by omega,Digits.d1 Digits.nil,by simpa only [List.append_nil] using join0 H' (restore p c h n [])⟩
  | @d0 R hr ih =>
    have h1 := h.carryOne (rep O n++[false]) (Z4++R)
    have h2 := h.fill (O++(rep O n++[false])) R
    have H := join0 h1 h2
    have H' : run0 p (c+7) (cfg 0 (rep O n++[false]) (P++(Z++R))) =
        some ⟨4,rep O (n+1)++[false],P++R⟩ := by
      simpa only [rep,List.append_assoc,Z,Z4] using H
    exact ⟨_,D1++R,by omega,Digits.d1 hr,by simpa only [List.append_assoc] using join0 H' (restore p c h n R)⟩
  | @d1 R hr ih =>
    obtain ⟨t,S,ht,hS,h2⟩ := ih (n+1)
    have h1 := h.carryOne (rep O n++[false]) (P++R)
    have h1' : run0 p c (cfg 0 (rep O n++[false]) (P++(D1++R))) =
        some (cfg 0 (rep O (n+1)++[false]) (P++R)) := by
      simpa only [rep,List.append_assoc,D1,P] using h1
    refine ⟨c+t,Z++S,by omega,Digits.d0 hS,?_⟩
    have H := join0 h1' h2
    have he : rep Z (n+1) = rep Z n++Z := (rep_snoc Z n).symm
    rw [he] at H
    simpa only [List.append_assoc] using H

theorem live (p : PartialMachine) (c : Nat) (h : Rules p c) (k : Nat) :
    ∃ t R, k≤t ∧ Digits R ∧ run0 p t ⟨0,[],[]⟩ = some (home R) := by
  induction k with
  | zero => exact ⟨8,[],by decide,Digits.nil,h.entry⟩
  | succ k ih =>
    obtain ⟨t,R,ht,hd,hr⟩ := ih
    obtain ⟨u,S,hu,hs,h2⟩ := carry p c h 0 hd
    have h2' : run0 p u (home R) = some (home S) := by
      simpa only [rep,List.nil_append,home] using h2
    exact ⟨t+u,S,by omega,hs,join0 hr h2'⟩

theorem neverRules (p : PartialMachine) (c : Nat) (h : Rules p c)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,R,ht,_,hr⟩ := live p c h n
  have hz : (BB6Coverage.Agent50Zipper.zrun p t start).map project = some (home R) :=
    (run_project p t start).trans hr
  cases he : BB6Coverage.Agent50Zipper.zrun p t start with
  | none => simp [he] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound p m hm t start z he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases hh : run m n blank with
    | none => simp [hh] at H
    | some z => rfl

namespace M1598
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,true,5⟩)
  | _,_ => none

theorem rules : Rules table 7 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · intro L R; cases R <;> rfl
  · intro L; rfl
  · intro L R; rfl
  · intro L; rfl
  · intro L R; rfl
  · intro R; cases R <;> rfl
  · intro R; rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  neverRules table 7 rules m hm
#print axioms never
end M1598

namespace M2611
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,true,3⟩)
  | _,_ => none

theorem rules : Rules table 7 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · intro L R; cases R <;> rfl
  · intro L; rfl
  · intro L R; rfl
  · intro L; rfl
  · intro L R; rfl
  · intro R; cases R <;> rfl
  · intro R; rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  neverRules table 7 rules m hm
#print axioms never
end M2611

namespace M2740
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none

theorem rules : Rules table 5 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · intro L R; cases R <;> rfl
  · intro L; rfl
  · intro L R; rfl
  · intro L; rfl
  · intro L R; rfl
  · intro R; cases R <;> rfl
  · intro R; rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  neverRules table 5 rules m hm
#print axioms never
end M2740

namespace M2845
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,true,5⟩)
  | _,_ => none

theorem rules : Rules table 5 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · intro L R; cases R <;> rfl
  · intro L; rfl
  · intro L R; rfl
  · intro L; rfl
  · intro L R; rfl
  · intro R; cases R <;> rfl
  · intro R; rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  neverRules table 5 rules m hm
#print axioms never
end M2845

end BB6.Agent19Raw40.E00RABinary
