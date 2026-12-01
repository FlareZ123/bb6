import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneLCZeroLBGrowth
open BB6Coverage BB6Coverage.Agent31Pump

/-- Raw30 with C1=1LC, D1=0LB. Only six slots assigned.
    The proof excludes ALL compatible completions of the remaining six slots. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,1⟩)
  | _,_ => none

def C (L R : List Bool) : Z0 := ⟨2,L,R⟩
def O (n : Nat) : List Bool := rep [true] n

theorem leftOne (L R : List Bool) :
    run0 table 1 (C (true::L) R) = some (C L (true::R)) := by rfl

theorem rightFirst (R : List Bool) :
    run0 table 3 (C [] (true::R)) = some (C [false,true] R) := by rfl

theorem rightOne (L R : List Bool) :
    run0 table 3 (C (false::L) (true::R)) = some (C (false::true::L) R) := by rfl

theorem rightEnd (L : List Bool) :
    run0 table 3 (C (false::L) []) = some (C (true::true::L) []) := by rfl

theorem sweepLeft (n : Nat) :
    run0 table n (C (O n) []) = some (C [] (O n)) := by
  have hs := sweepL table 2 [] [] [true] [true] 1 (by intro L R; rfl) n [] []
  simpa only [C,O,List.append_nil,List.nil_append,Nat.one_mul] using hs

theorem sweepRight (n : Nat) :
    run0 table (3*n) (C [false,true] (O n)) =
      some (C (false::O (n+1)) []) := by
  have hs := sweepR table 2 [false] [] [true] [true] 3
    (by intro L R; rfl) n [true] []
  simp only [List.append_nil,List.nil_append] at hs
  rw [List.append_assoc [false] (rep [true] n) [true], rep_snoc [true] n] at hs
  exact hs

/-- Exact all-n growth, no bounded simulation extrapolation. -/
theorem epoch (n : Nat) :
    run0 table (4*n+7) (C (O (n+1)) []) = some (C (O (n+3)) []) := by
  have h := join0 (sweepLeft (n+1)) (rightFirst (O n))
  have h := join0 h (sweepRight n)
  have h := join0 h (rightEnd (O (n+1)))
  rw [show (n+1)+3+3*n+3=4*n+7 by omega] at h
  exact h

def family (n : Nat) : Z0 := C (O (2*n+4)) []

theorem entry : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (n : Nat) :
    run0 table (8*n+19) (family n) = some (family (n+1)) := by
  have h := epoch (2*n+3)
  rw [show 4*(2*n+3)+7=8*n+19 by omega,
      show 2*n+3+1=2*n+4 by omega,
      show 2*n+3+3=2*(n+1)+4 by omega] at h
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 5 (fun n => 8*n+19) entry
    (by intro n; omega) growth m hm

#print axioms epoch
#print axioms never
end BB6.Agent32Raw30OneLCZeroLBGrowth
