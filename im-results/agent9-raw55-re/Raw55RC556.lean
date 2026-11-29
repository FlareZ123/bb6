import SweepPumping
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55RC.M556
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨true,true,2⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨true,true,5⟩)
  | _,_ => none

abbrev O (n : Nat) := rep [true] n

theorem o_succ (n : Nat) : O (n+1) = true::O n := rfl

theorem o_snoc (n : Nat) : O n ++ [true] = O (n+1) := rep_snoc [true] n

theorem o_add (n k : Nat) : O (n+k) = O n ++ O k := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega,o_succ,o_succ,ih]
    rfl

theorem leftB (n : Nat) (L R : List Bool) :
    run0 table n ⟨1,O n ++ L,R⟩ = some ⟨1,L,O n ++ R⟩ := by
  simpa only [Nat.one_mul,List.cons_append,List.nil_append] using
    sweepL table 1 [] [] [true] [true] 1 (by intro L R; rfl) n L R

theorem rightF (n : Nat) (L R : List Bool) :
    run0 table n ⟨5,true::L,O n ++ R⟩ = some ⟨5,true::O n ++ L,R⟩ := by
  simpa only [Nat.one_mul,List.cons_append,List.nil_append] using
    sweepR table 5 [true] [] [true] [true] 1 (by intro L R; rfl) n L R

theorem endF (n : Nat) (L R : List Bool) :
    run0 table (n+2) ⟨5,true::L,O n ++ false::R⟩ =
      some ⟨0,O (n+1) ++ L,true::R⟩ := by
  have h1 := rightF n L (false::R)
  have h2 : run0 table 2 ⟨5,true::O n ++ L,false::R⟩ =
      some ⟨0,O (n+1)++L,true::R⟩ := rfl
  exact join0 h1 h2

theorem endFEmpty (n : Nat) (L : List Bool) :
    run0 table (n+2) ⟨5,true::L,O n⟩ = some ⟨0,O (n+1)++L,[true]⟩ := by
  have h1 := rightF n L []
  rw [List.append_nil] at h1
  have h2 : run0 table 2 ⟨5,true::O n ++ L,[]⟩ = some ⟨0,O (n+1)++L,[true]⟩ := rfl
  exact join0 h1 h2

def A (n j : Nat) : Z0 := ⟨0,O (2*n) ++ false::O j,O j⟩

/-- Transfer one pair of ones out of the active block and add one to both
    side blocks. The terminal case n=1 is treated separately. -/
theorem inner (n j : Nat) :
    run0 table (4*(n+2)+1) (A (n+2) j) = some (A (n+1) (j+1)) := by
  have h1 : run0 table 1 (A (n+2) j) =
      some ⟨1,O (2*n+3)++false::O j,false::O j⟩ := rfl
  have h2 := leftB (2*n+3) (false::O j) (false::O j)
  have h3 : run0 table 2 ⟨1,false::O j,O (2*n+3)++false::O j⟩ =
      some ⟨5,true::false::O (j+1),O (2*n+1)++false::O j⟩ := rfl
  have h4 := endF (2*n+1) (false::O (j+1)) (O j)
  have H := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 1+(2*n+3)+2+(2*n+1+2)=4*(n+2)+1 by omega] at H
  change _ = some (⟨0,O (2*(n+1))++false::O (j+1),O (j+1)⟩ : Z0)
  rw [show 2*(n+1)=2*n+1+1 by omega]
  exact H

theorem terminal (j : Nat) :
    run0 table (3*j+14) (A 1 j) = some (A (j+1) 1) := by
  have h1 : run0 table 6 (A 1 j) =
      some ⟨1,O (j+3),O j⟩ := by rfl
  have h2 := leftB (j+3) [] (O j)
  rw [List.append_nil,← o_add] at h2
  have h3 : run0 table 2 ⟨1,[],O (j+3+j)⟩ =
      some ⟨5,true::false::[true],O (2*j+1)⟩ := by
    rw [show j+3+j=2*j+1+2 by omega]
    rfl
  have h4 := endFEmpty (2*j+1) (false::[true])
  have H := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 6+(j+3)+2+(2*j+1+2)=3*j+14 by omega] at H
  change _ = some (⟨0,O (2*(j+1))++false::[true],[true]⟩ : Z0)
  rw [show 2*(j+1)=2*j+1+1 by omega]
  exact H

/-- Nested sweep: finitely many inner transfers followed by the terminal
    sweep give a positive-cost return with an increased active block. -/
theorem advance (n j : Nat) :
    ∃ t, 0 < t ∧ run0 table t (A (n+1) j) = some (A (n+j+1) 1) := by
  induction n generalizing j with
  | zero => exact ⟨3*j+14,by omega,by simpa only [Nat.zero_add] using terminal j⟩
  | succ n ih =>
    obtain ⟨t,ht,h⟩ := ih (j+1)
    refine ⟨4*(n+2)+1+t,by omega,?_⟩
    have H := join0 (inner n j) h
    rw [show n+(j+1)+1=n+1+j+1 by omega] at H
    exact H

def family (n : Nat) : Z0 := A (n+5) 1

theorem first : run0 table 125 ⟨0,[],[]⟩ = some (family 0) := rfl

theorem family_advance (n : Nat) :
    ∃ t, 0 < t ∧ run0 table t (family n) = some (family (n+1)) := by
  obtain ⟨t,ht,h⟩ := advance (n+4) 1
  refine ⟨t,ht,?_⟩
  simpa only [family,show n+4+1=n+5 by omega,show n+4+1+1=n+1+5 by omega] using h

noncomputable def cost (n : Nat) : Nat := Classical.choose (family_advance n)
theorem cost_pos (n : Nat) : 0 < cost n := (Classical.choose_spec (family_advance n)).1
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) :=
  (Classical.choose_spec (family_advance n)).2

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 125 cost first cost_pos growth m hm

#print axioms growth
#print axioms first
#print axioms never
end BB6.Agent9Raw55RC.M556
