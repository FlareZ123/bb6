import H215ResidualOdd
namespace H215

/-- A residual unary cell followed by one alternating pair is transferred
    into a new right corridor, without looking at either tail. -/
theorem one_marker (l r : Tape) :
    run 3 (B1 (pre [true,false,true] l) r) =
    some (B1 l (pre [false,true,false] r)) := rfl

theorem one_zero_marker (l r : Tape) :
    run 5 (B1 (pre [true,false,false] l) r) =
    some (B1 l (pre [false,true,false] r)) := rfl

def pushCorridor (k q a : Nat) (w : Tape) : Tape :=
    V (k+a+1) (cons false (Z q w))

theorem marker_corridor_align (k a : Nat) (w : Tape) :
    pre [false,true,false] (V (k+a) (cons false w)) =
    cons false (V (k+a+1) (cons false w)) := by
  have h := Vadd 1 (k+a) (cons false w)
  rw [show 1+(k+a)=k+a+1 by omega] at h
  exact congrArg (cons false) h

theorem one_block (k q a : Nat) (l w : Tape) :
    run ((6*(k+a)+9)*q+2*k+3)
      (B1 (P k (J q (pre [true,false,true] l))) (V a (cons false w))) =
    some (B1 l (cons false (pushCorridor k q a w))) := by
  have h₁ := b_drain_general_iter k a q (pre [true,false,true] l) w
  have h₂ := b_sweep k (pre [true,false,true] l) (V a (cons false (Z q w)))
  rw [Vadd] at h₂
  have h₃ := one_marker l (V (k+a) (cons false (Z q w)))
  rw [marker_corridor_align] at h₃
  exact chain (chain h₁ h₂) h₃

theorem one_zero_block (k q a : Nat) (l w : Tape) :
    run ((6*(k+a)+9)*q+2*k+5)
      (B1 (P k (J q (pre [true,false,false] l))) (V a (cons false w))) =
    some (B1 l (cons false (pushCorridor k q a w))) := by
  have h₁ := b_drain_general_iter k a q (pre [true,false,false] l) w
  have h₂ := b_sweep k (pre [true,false,false] l) (V a (cons false (Z q w)))
  rw [Vadd] at h₂
  have h₃ := one_zero_marker l (V (k+a) (cons false (Z q w)))
  rw [marker_corridor_align] at h₃
  exact chain (chain h₁ h₂) h₃

abbrev OneBlock := Nat × Nat

def oneBlocks : List OneBlock → Tape → Tape
  | [], l => l
  | (k,q)::bs,l => P k (J q (pre [true,false,true] (oneBlocks bs l)))

def oneBlocksRight : List OneBlock → Nat → Tape → Tape
  | [],a,w => V a (cons false w)
  | (k,q)::bs,a,w => oneBlocksRight bs 0 (pushCorridor k q a w)

def oneBlocksCost : List OneBlock → Nat → Nat
  | [],_ => 0
  | (k,q)::bs,a => (6*(k+a)+9)*q+2*k+3+oneBlocksCost bs 0

/-- Arbitrary finite chains of one-unary/alternating boundaries are processed
    as a right-corridor stack. No bounded word enumeration is needed. -/
theorem one_blocks_run (bs : List OneBlock) (a : Nat) (l w : Tape) :
    run (oneBlocksCost bs a) (B1 (oneBlocks bs l) (V a (cons false w))) =
    some (B1 l (oneBlocksRight bs a w)) := by
  induction bs generalizing a w with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨k,q⟩
    exact chain (one_block k q a (oneBlocks bs l) w)
      (ih 0 (pushCorridor k q a w))

theorem one_blocks_section (bs : List OneBlock) (l : Tape) :
    run (10+oneBlocksCost bs 0)
      (A0 (pre [true,true] (oneBlocks bs l)) (cons true blank)) =
    some (B1 l (oneBlocksRight bs 0 (Z 1 blank))) := by
  have h := entry (oneBlocks bs l)
  change run 10 (A0 (pre [true,true] (oneBlocks bs l)) (cons true blank)) =
    some (B1 (oneBlocks bs l) (V 0 (cons false (Z 1 blank)))) at h
  exact chain h (one_blocks_run bs 0 l (Z 1 blank))

theorem one_blocks_residual_section (bs : List OneBlock) (l : Tape) :
    run (22+oneBlocksCost bs 2)
      (A0 (pre [true,true] (oneBlocks bs l)) (cons true (Z 1 blank))) =
    some (B1 l (oneBlocksRight bs 2 (Z 1 blank))) :=
  chain (residual_entry (oneBlocks bs l)) (one_blocks_run bs 2 l (Z 1 blank))

def oneBlocksLength : List OneBlock → Nat
  | [] => 0
  | (k,q)::bs => 2*k+3*q+3+oneBlocksLength bs

def oneRightLength : List OneBlock → Nat → Nat
  | [],a => 2*a+1
  | (k,q)::bs,a => 2*(k+a+1)+1+3*q+oneRightLength bs 0

/-- Nominal length is transferred, not lost, by the one-unary chain. -/
theorem one_blocks_mass (bs : List OneBlock) (a : Nat) :
    oneRightLength bs a = oneBlocksLength bs+2*a+1 := by
  induction bs generalizing a with
  | nil => simp [oneRightLength,oneBlocksLength]
  | cons b bs ih =>
    rcases b with ⟨k,q⟩
    simp only [oneRightLength,oneBlocksLength,ih]
    omega

theorem lift_one_blocks_run {c : BB6Coverage.Config} (bs : List OneBlock) (a : Nat) (l w : Tape)
    (hc : relative c = B1 (oneBlocks bs l) (V a (cons false w))) :
    ∃ c', BB6Coverage.run table (oneBlocksCost bs a) c = some c' ∧
      relative c' = B1 l (oneBlocksRight bs a w) := by
  apply lift_run
  rw [hc]
  exact one_blocks_run bs a l w

#print axioms one_marker
#print axioms one_zero_marker
#print axioms one_block
#print axioms one_zero_block
#print axioms one_blocks_run
#print axioms one_blocks_section
#print axioms one_blocks_residual_section
#print axioms one_blocks_mass
#print axioms lift_one_blocks_run
end H215
