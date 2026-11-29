import SweepPumping
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E00RAQuaternary
open BB6Coverage BB6Coverage.Agent31Pump

def P : List Bool := [false,true,true,true]
def O : List Bool := [true,true,true,true]
def Z : List Bool := [false,false,false,false]
def D1 : List Bool := [true,false,false,false]
def cfg (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,R.headD false::L,R.tail⟩
def home (R : List Bool) : Z0 := cfg 0 [false] (P++R)

inductive Digits : List Bool → Prop where
  | nil : Digits []
  | single : Digits [true]
  | d0 {R} : Digits R → Digits (Z++R)
  | d1 {R} : Digits R → Digits (D1++R)
  | d2 {R} : Digits R → Digits (P++R)
  | d3 {R} : Digits R → Digits (O++R)

structure Rules (p : PartialMachine) : Prop where
  entry : run0 p 8 ⟨0,[],[]⟩ = some (home [])
  forward : ∀ L R, run0 p 4 (cfg 0 L (P++R)) = some (cfg 5 (O++L) R)
  carry : ∀ L R, run0 p 4 (cfg 5 L (O++R)) = some (cfg 5 (O++L) R)
  d0 : ∀ L R, run0 p 5 (cfg 5 (O++L) (Z++R)) = some ⟨4,L,Z++D1++R⟩
  d2 : ∀ L R, run0 p 5 (cfg 5 (O++L) (P++R)) = some ⟨4,L,Z++O++R⟩
  extend : ∀ L, run0 p 5 (cfg 5 (O++L) []) = some ⟨4,L,Z++[true]⟩
  d1 : ∀ L R, run0 p 7 (cfg 5 L (D1++R)) = some ⟨4,L,P++R⟩
  single : ∀ L, run0 p 7 (cfg 5 L [true]) = some ⟨4,L,P⟩
  erase : ∀ L R, run0 p 4 ⟨4,O++L,R⟩ = some ⟨4,L,Z++R⟩
  finish : ∀ R, run0 p 1 ⟨4,[false],R⟩ = some (cfg 0 [false] R)
  reset : ∀ R, run0 p 8 (cfg 0 [false] (Z++R)) = some (home R)

theorem drain (p : PartialMachine) (h : Rules p) (n : Nat) (R : List Bool) :
    run0 p (4*n+1+8) ⟨4,rep O n++[false],Z++R⟩ =
      some (home (rep Z n++R)) := by
  have h1 := sweepL p 4 [] [] O Z 4 h.erase n [false] (Z++R)
  simp only [List.nil_append] at h1
  have h2 := join0 h1 (h.finish _)
  have h2' : run0 p (4*n+1) ⟨4,rep O n++[false],Z++R⟩ =
      some (cfg 0 [false] (Z++(rep Z n++R))) := by
    simpa only [← List.append_assoc,rep_snoc Z n,List.append_assoc] using h2
  exact join0 h2' (h.reset _)

theorem restore (p : PartialMachine) (h : Rules p) (n : Nat) (R : List Bool) :
    run0 p (4+(4*n+1+8)) ⟨4,rep O (n+1)++[false],R⟩ =
      some (home (rep Z n++R)) := by
  have h1 := h.erase (rep O n++[false]) R
  have H := join0 h1 (drain p h n R)
  simpa only [rep,List.append_assoc] using H

theorem increment (p : PartialMachine) (h : Rules p) (n : Nat)
    {R : List Bool} (hd : Digits R) :
    ∃ t S, 0<t ∧ Digits S ∧
      run0 p t (cfg 5 (rep O (n+1)++[false]) R) = some (home (rep Z n++S)) := by
  induction hd generalizing n with
  | nil =>
    have H := join0 (h.extend (rep O n++[false])) (drain p h n [true])
    refine ⟨5+(4*n+1+8),[true],by omega,Digits.single,?_⟩
    simpa only [rep,List.append_assoc] using H
  | single =>
    exact ⟨7+(4+(4*n+1+8)),P,by omega,Digits.d2 Digits.nil,
      join0 (h.single _) (restore p h n P)⟩
  | @d0 R hr ih =>
    have H := join0 (h.d0 (rep O n++[false]) R) (drain p h n (D1++R))
    refine ⟨5+(4*n+1+8),D1++R,by omega,Digits.d1 hr,?_⟩
    simpa only [rep,List.append_assoc] using H
  | @d1 R hr ih =>
    exact ⟨7+(4+(4*n+1+8)),P++R,by omega,Digits.d2 hr,
      join0 (h.d1 _ R) (restore p h n (P++R))⟩
  | @d2 R hr ih =>
    have H := join0 (h.d2 (rep O n++[false]) R) (drain p h n (O++R))
    refine ⟨5+(4*n+1+8),O++R,by omega,Digits.d3 hr,?_⟩
    simpa only [rep,List.append_assoc] using H
  | @d3 R hr ih =>
    obtain ⟨t,S,ht,hS,h2⟩ := ih (n+1)
    have h1 := h.carry (rep O (n+1)++[false]) R
    have h1' : run0 p 4 (cfg 5 (rep O (n+1)++[false]) (O++R)) =
        some (cfg 5 (rep O ((n+1)+1)++[false]) R) := by
      simpa only [rep,List.append_assoc] using h1
    refine ⟨4+t,Z++S,by omega,Digits.d0 hS,?_⟩
    have H := join0 h1' h2
    have he : rep Z (n+1) = rep Z n++Z := (rep_snoc Z n).symm
    rw [he] at H
    simpa only [List.append_assoc] using H

theorem live (p : PartialMachine) (h : Rules p) (k : Nat) :
    ∃ t R, k≤t ∧ Digits R ∧ run0 p t ⟨0,[],[]⟩ = some (home R) := by
  induction k with
  | zero => exact ⟨8,[],by decide,Digits.nil,h.entry⟩
  | succ k ih =>
    obtain ⟨t,R,ht,hd,hr⟩ := ih
    obtain ⟨u,S,hu,hs,h2⟩ := increment p h 0 hd
    have h2' : run0 p u (cfg 5 (O++[false]) R) = some (home S) := by
      simpa only [rep,List.nil_append,List.append_nil] using h2
    exact ⟨t+(4+u),S,by omega,hs,join0 hr (join0 (h.forward [false] R) h2')⟩

theorem neverRules (p : PartialMachine) (h : Rules p)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,R,ht,_,hr⟩ := live p h n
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

namespace M2718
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
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none

theorem rules : Rules table := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · intro L R; cases R <;> rfl
  · intro L R; cases R <;> rfl
  · intro L R; rfl
  · intro L R; rfl
  · intro L; rfl
  · intro L R; rfl
  · intro L; rfl
  · intro L R; rfl
  · intro R; cases R <;> rfl
  · intro R; rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  neverRules table rules m hm
#print axioms never
end M2718

namespace M2734
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,0⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none

theorem rules : Rules table := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · intro L R; cases R <;> rfl
  · intro L R; cases R <;> rfl
  · intro L R; rfl
  · intro L R; rfl
  · intro L; rfl
  · intro L R; rfl
  · intro L; rfl
  · intro L R; rfl
  · intro R; cases R <;> rfl
  · intro R; rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  neverRules table rules m hm
#print axioms never
end M2734

namespace M2735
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
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none

theorem rules : Rules table := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · intro L R; cases R <;> rfl
  · intro L R; cases R <;> rfl
  · intro L R; rfl
  · intro L R; rfl
  · intro L; rfl
  · intro L R; rfl
  · intro L; rfl
  · intro L R; rfl
  · intro R; cases R <;> rfl
  · intro R; rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  neverRules table rules m hm
#print axioms never
end M2735

end BB6.Agent19Raw40.E00RAQuaternary
