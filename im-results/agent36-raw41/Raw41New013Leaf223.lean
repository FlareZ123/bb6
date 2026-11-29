import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6.Agent36Raw41Child013Leaf223
open BB6Coverage BB6Coverage.Agent31Pump
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,true,1⟩)
  | 5,false => some (some ⟨false,false,1⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def T : List Bool := [true,true,true,false]
def Q : List Bool := [false,false,false,true]
def S : List Bool := [false,true,false,false,true]
def W : List Bool := [false,false,true]
def frameL : List Bool := [false,true,true,false]
def C (n : Nat) : Z0 := ⟨2,frameL++rep T n++[true],[]⟩

theorem enter (L : List Bool) :
    run0 table 12 ⟨2,frameL++L,[]⟩ =
      some ⟨1,L,S⟩ := by rfl

theorem left_one (L R : List Bool) :
    run0 table 4 ⟨1,T++L,R⟩ = some ⟨1,L,Q++R⟩ := by rfl

theorem bridge (R : List Bool) :
    run0 table 3 ⟨1,[true],R⟩ = some ⟨2,[false,true],[true]++R⟩ := by rfl

theorem right_one (L R : List Bool) :
    run0 table 4 ⟨2,[false]++L,[true]++Q++R⟩ =
      some ⟨2,[false]++T++L,[true]++R⟩ := by rfl

theorem mid (L : List Bool) :
    run0 table 3 ⟨2,[false]++L,[true]++S⟩ = some ⟨1,T++L,W⟩ := by rfl

theorem last (L : List Bool) :
    run0 table 7 ⟨2,[false]++L,[true]++W⟩ = some ⟨2,frameL++T++L,[]⟩ := by rfl

/-- The two special end markers S and W distinguish this variant from leaf10. -/
theorem grow (n : Nat) :
    run0 table (16*n+36) (C n) = some (C (n+2)) := by
  have h0 : run0 table 12 (C n) =
      some ⟨1,rep T n++[true],S⟩ := by
    simpa only [C,List.append_assoc] using enter (rep T n++[true])
  have h1 := sweepL table 1 [] [] T Q 4 (by
    intro L R; simpa only [List.nil_append] using left_one L R) n [true] S
  have h1' : run0 table (4*n) ⟨1,rep T n++[true],S⟩ =
      some ⟨1,[true],rep Q n++S⟩ := by
    simpa only [List.nil_append] using h1
  have h2 := bridge (rep Q n++S)
  have h3 := sweepR table 2 [false] [true] Q T 4 right_one n [true] S
  have h3' : run0 table (4*n) ⟨2,[false,true],[true]++rep Q n++S⟩ =
      some ⟨2,[false]++rep T n++[true],[true]++S⟩ := by
    simpa only [List.cons_append,List.nil_append] using h3
  have h4 : run0 table 3 ⟨2,[false]++rep T n++[true],[true]++S⟩ =
      some ⟨1,rep T (n+1)++[true],W⟩ := by
    simpa only [rep,List.append_assoc] using mid (rep T n++[true])
  have h5 := sweepL table 1 [] [] T Q 4 (by
    intro L R; simpa only [List.nil_append] using left_one L R) (n+1) [true] W
  have h5' : run0 table (4*(n+1)) ⟨1,rep T (n+1)++[true],W⟩ =
      some ⟨1,[true],rep Q (n+1)++W⟩ := by
    simpa only [List.nil_append] using h5
  have h6 := bridge (rep Q (n+1)++W)
  have h7 := sweepR table 2 [false] [true] Q T 4 right_one (n+1) [true] W
  have h7' : run0 table (4*(n+1)) ⟨2,[false,true],[true]++rep Q (n+1)++W⟩ =
      some ⟨2,[false]++rep T (n+1)++[true],[true]++W⟩ := by
    simpa only [List.cons_append,List.nil_append] using h7
  have h8 : run0 table 7 ⟨2,[false]++rep T (n+1)++[true],[true]++W⟩ =
      some (C (n+2)) := by
    simpa only [C,rep,List.append_assoc] using last (rep T (n+1)++[true])
  rw [show 16*n+36 = 12+4*n+3+4*n+3+4*(n+1)+3+4*(n+1)+7 by omega]
  exact join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h0 h1') h2) h3') h4) h5') h6) h7') h8

def family (k : Nat) := C (2*k+1)

theorem growth (k : Nat) :
    run0 table (32*k+52) (family k) = some (family (k+1)) := by
  simpa only [family,show 2*k+1+2 = 2*(k+1)+1 by omega,
    show 16*(2*k+1)+36 = 32*k+52 by omega] using grow (2*k+1)

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table family 22 (fun k => 32*k+52) _ _ growth m hm
  · rfl
  · intro n; omega

#print axioms grow
#print axioms never
end BB6.Agent36Raw41Child013Leaf223
