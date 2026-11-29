import SweepPumping

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent19Raw40.E00RABase4
open BB6Coverage BB6Coverage.Agent31Pump

def D0 : List Bool := [true,true,true,true]
def D1 : List Bool := [false,true,true,true]
def D2 : List Bool := [true,false,true,true]
def D3 : List Bool := [false,false,true,true]

-- Z0.l includes the scanned cell; Z0.r excludes it.
def cfg (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,R.headD false::L,R.tail⟩
def home (R : List Bool) : Z0 := cfg 0 [false] R

inductive Digits : List Bool → Prop where
  | nil : Digits []
  | d0 {R} : Digits R → Digits (D0++R)
  | d1 {R} : Digits R → Digits (D1++R)
  | d2 {R} : Digits R → Digits (D2++R)
  | d3 {R} : Digits R → Digits (D3++R)

structure Rules (p : PartialMachine) (d1cost : Nat) : Prop where
  entry : run0 p 8 ⟨0,[],[]⟩ = some (home D1)
  d0 : ∀ L R, run0 p 1 (cfg 0 L (D0++R)) = some ⟨4,L,D1++R⟩
  d1 : ∀ L R, run0 p d1cost (cfg 0 L (D1++R)) = some ⟨4,L,D2++R⟩
  d2 : ∀ L R, run0 p 1 (cfg 0 L (D2++R)) = some ⟨4,L,D3++R⟩
  d3 : ∀ L R, run0 p 4 (cfg 0 L (D3++R)) = some (cfg 0 (D0++L) R)
  extend : ∀ L, run0 p 7 (cfg 0 L []) = some ⟨4,L,D1⟩
  leftOne : ∀ L R, run0 p 4 ⟨4,D0++L,R⟩ = some ⟨4,L,D0++R⟩
  finish : ∀ R, run0 p 1 ⟨4,[false],R⟩ = some (home R)

theorem drain (p : PartialMachine) (c : Nat) (h : Rules p c) (n : Nat) (R : List Bool) :
    run0 p (4*n+1) ⟨4,rep D0 n++[false],R⟩ = some (home (rep D0 n++R)) := by
  have h1 := sweepL p 4 [] [] D0 D0 4 h.leftOne n [false] R
  simp only [List.nil_append] at h1
  exact join0 h1 (h.finish _)

theorem carry (p : PartialMachine) (c : Nat) (h : Rules p c) (n : Nat)
    {R : List Bool} (hd : Digits R) :
    ∃ t S, 0<t ∧ Digits S ∧
      run0 p t (cfg 0 (rep D0 n++[false]) R) = some (home (rep D0 n++S)) := by
  induction hd generalizing n with
  | nil =>
    exact ⟨_,D1,by omega,Digits.d1 Digits.nil,
      join0 (h.extend _) (drain p c h n D1)⟩
  | @d0 R hr ih =>
    exact ⟨_,D1++R,by omega,Digits.d1 hr,
      join0 (h.d0 _ R) (drain p c h n _)⟩
  | @d1 R hr ih =>
    exact ⟨_,D2++R,by omega,Digits.d2 hr,
      join0 (h.d1 _ R) (drain p c h n _)⟩
  | @d2 R hr ih =>
    exact ⟨_,D3++R,by omega,Digits.d3 hr,
      join0 (h.d2 _ R) (drain p c h n _)⟩
  | @d3 R hr ih =>
    obtain ⟨t,S,ht,hS,h2⟩ := ih (n+1)
    have h1 := h.d3 (rep D0 n++[false]) R
    have h1' : run0 p 4 (cfg 0 (rep D0 n++[false]) (D3++R)) =
        some (cfg 0 (rep D0 (n+1)++[false]) R) := by
      simpa only [rep,List.append_assoc] using h1
    refine ⟨4+t,D0++S,by omega,Digits.d0 hS,?_⟩
    have H := join0 h1' h2
    have he : rep D0 (n+1) = rep D0 n++D0 := (rep_snoc D0 n).symm
    rw [he] at H
    simpa only [List.append_assoc] using H

theorem live (p : PartialMachine) (c : Nat) (h : Rules p c) (k : Nat) :
    ∃ t R, k≤t ∧ Digits R ∧ run0 p t ⟨0,[],[]⟩ = some (home R) := by
  induction k with
  | zero => exact ⟨8,D1,by decide,Digits.d1 Digits.nil,h.entry⟩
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

namespace M253
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

theorem rules : Rules table 3 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · intro L R; rfl
  · intro L R; rfl
  · intro L R; rfl
  · intro L R; cases R <;> rfl
  · intro L; rfl
  · intro L R; rfl
  · intro R; cases R <;> rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  neverRules table 3 rules m hm
#print axioms never
end M253

namespace M1520
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

theorem rules : Rules table 5 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · intro L R; rfl
  · intro L R; rfl
  · intro L R; rfl
  · intro L R; cases R <;> rfl
  · intro L; rfl
  · intro L R; rfl
  · intro R; cases R <;> rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  neverRules table 5 rules m hm
#print axioms never
end M1520

namespace M2423
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

theorem rules : Rules table 5 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · intro L R; rfl
  · intro L R; rfl
  · intro L R; rfl
  · intro L R; cases R <;> rfl
  · intro L; rfl
  · intro L R; rfl
  · intro R; cases R <;> rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  neverRules table 5 rules m hm
#print axioms never
end M2423

end BB6.Agent19Raw40.E00RABase4
