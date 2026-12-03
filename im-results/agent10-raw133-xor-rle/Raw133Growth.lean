import HardRootChecks
import SweepPumping
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent10Raw133Growth
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump

/-- B1=1RD residuals, differing at C1. F0 is unassigned. -/
def table (alt : Bool) : PartialMachine := forgetHaltRows (literal [
  some ⟨true,true,1⟩, some ⟨false,false,5⟩,
  some ⟨true,true,2⟩, some ⟨true,true,3⟩,
  some ⟨false,true,3⟩, some (if alt then ⟨true,true,2⟩ else ⟨false,false,3⟩),
  some ⟨true,false,4⟩, some ⟨true,true,1⟩,
  some ⟨false,false,0⟩, some ⟨false,false,1⟩,
  none, some ⟨true,false,0⟩])

def ones (n : Nat) : List Bool := rep [true] n

theorem ones_succ (n : Nat) : ones (n+1) = true :: ones n := rfl

theorem ones_snoc (n : Nat) (L : List Bool) :
    ones n ++ true :: L = ones (n+1) ++ L := by
  calc
    _ = (ones n ++ [true]) ++ L := by simp only [List.append_assoc]; rfl
    _ = ([true] ++ ones n) ++ L := by
      exact congrArg (fun x : List Bool => x ++ L) (rep_snoc [true] n)
    _ = _ := rfl

theorem rep_two (n : Nat) : rep [true,true] n = ones (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    change true :: true :: rep [true,true] n = ones (2*n+2)
    rw [ih]
    rfl

private theorem left_one (alt : Bool) (L R : List Bool) :
    run0 (table alt) 3 ⟨1,true::L,false::R⟩ = some ⟨1,L,false::true::R⟩ := by
  cases alt <;> rfl

private theorem left_many (alt : Bool) (n : Nat) (L R : List Bool) :
    run0 (table alt) (3*n) ⟨1,ones n ++ L,false::R⟩ =
      some ⟨1,L,false::(ones n ++ R)⟩ := by
  simpa only [ones,List.nil_append,List.cons_append] using
    sweepL (table alt) 1 [] [false] [true] [true] 3 (left_one alt) n L R

private theorem right_one (alt : Bool) (L R : List Bool) :
    run0 (table alt) 2 ⟨3,true::L,true::true::R⟩ = some ⟨3,true::true::true::L,R⟩ := by
  cases alt <;> rfl

private theorem right_many (alt : Bool) (n : Nat) (L R : List Bool) :
    run0 (table alt) (2*n) ⟨3,true::L,ones (2*n) ++ R⟩ =
      some ⟨3,true::(ones (2*n) ++ L),R⟩ := by
  simpa only [rep_two,List.nil_append,List.cons_append] using
    sweepR (table alt) 3 [true] [] [true,true] [true,true] 2 (right_one alt) n L R

/-- The two large excursions, exact for every n and arbitrary unvisited tails. -/
theorem double_sweep (alt : Bool) (n : Nat) (L R : List Bool) :
    run0 (table alt) (16*n+33)
      ⟨0,false::(ones (2*n+1) ++ false::L),true::false::true::false::true::R⟩ =
    some ⟨3,ones (2*n+5) ++ false::true::true::L,R⟩ := by
  have h0 : run0 (table alt) 1
      ⟨0,false::(ones (2*n+1) ++ false::L),true::false::true::false::true::R⟩ =
      some ⟨1,ones (2*n+3) ++ false::L,false::true::false::true::R⟩ := by
    cases alt <;> rfl
  have h1 : run0 (table alt) (3*(2*n+3))
      ⟨1,ones (2*n+3) ++ false::L,false::true::false::true::R⟩ =
      some ⟨1,false::L,false::(ones (2*n+4) ++ false::true::R)⟩ := by
    simpa only [ones_snoc] using left_many alt (2*n+3) (false::L) (true::false::true::R)
  have h2 : run0 (table alt) 2
      ⟨1,false::L,false::(ones (2*n+4) ++ false::true::R)⟩ =
      some ⟨3,true::false::true::L,ones (2*n+3) ++ false::true::R⟩ := by
    cases alt <;> rfl
  have h3 : run0 (table alt) (2*(n+1))
      ⟨3,true::false::true::L,ones (2*n+3) ++ false::true::R⟩ =
      some ⟨3,true::(ones (2*n+2) ++ false::true::L),true::false::true::R⟩ := by
    simpa only [ones_snoc, show 2*(n+1) = 2*n+2 by omega] using right_many alt (n+1) (false::true::L) (true::false::true::R)
  have h4 : run0 (table alt) 2
      ⟨3,true::(ones (2*n+2) ++ false::true::L),true::false::true::R⟩ =
      some ⟨3,false::(ones (2*n+4) ++ false::true::L),true::R⟩ := by
    cases alt <;> rfl
  have h5 : run0 (table alt) 2
      ⟨3,false::(ones (2*n+4) ++ false::true::L),true::R⟩ =
      some ⟨1,ones (2*n+3) ++ false::true::L,false::true::true::R⟩ := by
    cases alt <;> rfl
  have h6 : run0 (table alt) (3*(2*n+3))
      ⟨1,ones (2*n+3) ++ false::true::L,false::true::true::R⟩ =
      some ⟨1,false::true::L,false::(ones (2*n+5) ++ R)⟩ := by
    simpa only [ones_snoc] using left_many alt (2*n+3) (false::true::L) (true::true::R)
  have h7 : run0 (table alt) 2
      ⟨1,false::true::L,false::(ones (2*n+5) ++ R)⟩ =
      some ⟨3,true::false::true::true::L,ones (2*n+4) ++ R⟩ := by
    cases alt <;> rfl
  have h8 : run0 (table alt) (2*(n+2))
      ⟨3,true::false::true::true::L,ones (2*n+4) ++ R⟩ =
      some ⟨3,ones (2*n+5) ++ false::true::true::L,R⟩ :=
    right_many alt (n+2) (false::true::true::L) R
  have h := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6) h7) h8
  have hc : 1+3*(2*n+3)+2+2*(n+1)+2+2+3*(2*n+3)+2+2*(n+2) = 16*n+33 := by omega
  rw [hc] at h
  exact h

def longRight : List Bool := [false,true,false,true,false,true,false,true,false,false,true]
def fixedRight : List Bool := [true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true]

def bridgeCost (alt : Bool) : Nat := if alt then 18 else 22

/-- Only the 18/22-step bridge depends on C1. The left tail is not queried. -/
private theorem bridge (alt : Bool) (L : List Bool) :
    run0 (table alt) (bridgeCost alt) ⟨3,true::L,longRight⟩ =
    some ⟨0,[false,true,true,false,true,true,true,false,true,true,true] ++ L,[true,false,false,true]⟩ := by
  cases alt <;> rfl

/-- Three fixed excursions share a single arbitrary tail. -/
private theorem fixed_tail (alt : Bool) (L : List Bool) :
    run0 (table alt) 241 ⟨0,[false,true,true,false,true,true,true,false] ++ L,[true,false,false,true]⟩ =
    some ⟨0,[false,true,true,true,true] ++ L,fixedRight⟩ := by
  cases alt <;> rfl

/-- One complete return: leading odd run grows by ten, second run by two. -/
theorem return_general (alt : Bool) (n : Nat) (L : List Bool) :
    run0 (table alt) (16*n+33+bridgeCost alt+241)
      ⟨0,false::(ones (2*n+1) ++ false::L),fixedRight⟩ =
    some ⟨0,false::(ones (2*n+11) ++ false::true::true::L),fixedRight⟩ := by
  have h1 : run0 (table alt) (16*n+33)
      ⟨0,false::(ones (2*n+1) ++ false::L),fixedRight⟩ =
      some ⟨3,true::(ones (2*n+4) ++ false::true::true::L),longRight⟩ :=
    double_sweep alt n L longRight
  have h2 : run0 (table alt) (bridgeCost alt)
      ⟨3,true::(ones (2*n+4) ++ false::true::true::L),longRight⟩ =
      some ⟨0,[false,true,true,false,true,true,true,false] ++
        (ones (2*n+7) ++ false::true::true::L),[true,false,false,true]⟩ :=
    bridge alt (ones (2*n+4) ++ false::true::true::L)
  have h3 : run0 (table alt) 241
      ⟨0,[false,true,true,false,true,true,true,false] ++
        (ones (2*n+7) ++ false::true::true::L),[true,false,false,true]⟩ =
      some ⟨0,false::(ones (2*n+11) ++ false::true::true::L),fixedRight⟩ :=
    fixed_tail alt (ones (2*n+7) ++ false::true::true::L)
  exact join0 (join0 h1 h2) h3

def family (j : Nat) : Z0 :=
  ⟨0,false::(ones (10*j+7) ++ false::(ones (2*j+3) ++ false::(ones 11 ++ [false,true]))),fixedRight⟩

def entry (alt : Bool) : Nat := if alt then 856 else 866
def cost (alt : Bool) (j : Nat) : Nat := 80*j + (if alt then 340 else 344)

theorem first (alt : Bool) :
    run0 (table alt) (entry alt) ⟨0,[],[]⟩ = some (family 0) := by
  cases alt <;> decide +kernel

theorem growth (alt : Bool) (j : Nat) :
    run0 (table alt) (cost alt j) (family j) = some (family (j+1)) := by
  have h := return_general alt (5*j+3) (ones (2*j+3) ++ false::(ones 11 ++ [false,true]))
  have h1 : 2*(5*j+3)+1 = 10*j+7 := by omega
  have h2 : 2*(5*j+3)+11 = 10*(j+1)+7 := by omega
  have h3 : 2*j+5 = 2*(j+1)+3 := by omega
  have h4 : 16*(5*j+3)+33+bridgeCost alt+241 = cost alt j := by
    cases alt <;> simp [bridgeCost,cost] <;> omega
  rw [h1,h2,h4] at h
  change run0 (table alt) (cost alt j) (family j) = some
    ⟨0,false::(ones (10*(j+1)+7) ++ false::(ones (2*j+5) ++ false::(ones 11 ++ [false,true]))),fixedRight⟩ at h
  rw [h3] at h
  exact h

theorem never (alt : Bool) (m : Machine) (hm : compatible (table alt) m) : NeverHalts m :=
  never_of_growth (table alt) family (entry alt) (cost alt) (first alt)
    (fun j => by cases alt <;> simp [cost] <;> omega) (growth alt) m hm

theorem cover (alt : Bool) (B : Nat) : Cover (WeightedBound B) (table alt) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never alt m hm)

#print axioms double_sweep
#print axioms growth
#print axioms cover
end BB6.Agent10Raw133Growth
