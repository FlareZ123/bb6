import H1142ShortPhases

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

/-- A local defect turnaround. Both tails are entirely arbitrary. The cap
uses k forward blocks and returns to the common backward pumping frame. -/
structure TurnCap (k c : Nat) (V U : List Bool) : Prop where
  run : ∀ (i : Phase) (L R : List Bool),
    rightRun c ⟨i,2,false::(rep out6 k ++ L),fwdFrame ++ V ++ R⟩ =
      some ⟨i,2,back6 ++ bits "0101" ++ L,backFrame ++ U ++ R⟩

/-- A boundary-phase cap, split from the phase-independent interior. -/
structure PhaseCap (i j : Phase) (q z : Q) (P B O : List Bool)
    (s f : Nat) : Prop where
  start : ∀ R : List Bool,
    rightRun s ⟨i,q,[],P ++ R⟩ =
      some ⟨i,2,false::B,fwdFrame ++ R⟩
  finish : ∀ R : List Bool,
    rightRun f ⟨i,2,bits "0101" ++ B,backFrame ++ R⟩ =
      some ⟨j,z,[],O ++ R⟩

theorem turn_rep_add (w : List Bool) (k n : Nat) :
    rep w (k+n) = rep w k ++ rep w n := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    rw [Nat.succ_add, rep, rep, ih, List.append_assoc]

/-- All six phases share a single arbitrary-length proof. Each turnaround
row is independent of the boundary phase and can be used with each cap.
This is a conditional cylinder rewrite, not a survival invariant. -/
theorem excursion_of_cap {i j : Phase} {q z : Q} {P B O V U : List Bool}
    {s f k c : Nat} (phase : PhaseCap i j q z P B O s f)
    (turn : TurnCap k c V U) (n : Nat) (R : List Bool) :
    rightRun (s+18*(k+n)+c+84*(n+1)+f)
        ⟨i,q,[],P ++ rep alt6 (k+n) ++ V ++ R⟩ =
      some ⟨j,z,[],O ++ rep alt6 (n+1) ++ U ++ R⟩ := by
  have h := phase.start (rep alt6 (k+n) ++ (V ++ R))
  have g := sweepForward_many i (k+n) B (V ++ R)
  have hg := joinRight h g
  rw [turn_rep_add out6 k n] at hg
  have ht := turn.run i (rep out6 n ++ B) R
  simp only [List.append_assoc] at hg ht
  have hgt := joinRight hg ht
  have hl : back6 ++ (bits "0101" ++ (rep out6 n ++ B)) =
      rep back6 (n+1) ++ (bits "0101" ++ B) := by
    rw [← List.append_assoc (bits "0101") (rep out6 n) B, phase2_rotate]
    simp only [rep,List.append_assoc]
  rw [hl] at hgt
  have hb := sweepBackward_many i (n+1) (bits "0101" ++ B) (U ++ R)
  simp only [List.append_assoc] at hgt hb
  have hgb := joinRight hgt hb
  have hf := phase.finish (rep alt6 (n+1) ++ (U ++ R))
  simp only [List.append_assoc] at hgb hf
  simpa only [List.append_assoc] using joinRight hgb hf

theorem phaseCap2 : PhaseCap 2 3 3 0 (bits "01010101") (bits "1") (bits "000010010010101") 10 84 := by
  constructor <;> intro R <;> rfl

theorem phaseCap12 : PhaseCap 12 13 0 3 (bits "00001010101") (bits "1001") (bits "000010010101010101") 15 157 := by
  constructor <;> intro R <;> rfl

theorem phaseCap18 : PhaseCap 18 19 4 3 (bits "100001010101") (bits "10010") (bits "1000010010101010101") 16 158 := by
  constructor <;> intro R <;> rfl

theorem phaseCap29 : PhaseCap 29 30 3 4 (bits "101010101") (bits "10") (bits "1000010010010101") 11 85 := by
  constructor <;> intro R <;> rfl

theorem phaseCap39 : PhaseCap 39 40 1 4 (bits "0001010101") (bits "100") (bits "00010010101010101") 14 156 := by
  constructor <;> intro R <;> rfl

theorem phaseCap48 : PhaseCap 48 49 4 1 (bits "1010101") (bits "") (bits "00010010010101") 9 83 := by
  constructor <;> intro R <;> rfl

theorem turn_0010 : TurnCap 2 73 (bits "0010") (bits "101") := by
  constructor
  intro i L R
  rfl

theorem turn_00000 : TurnCap 2 81 (bits "00000") (bits "1011") := by
  constructor
  intro i L R
  rfl

theorem turn_00110010 : TurnCap 2 119 (bits "00110010") (bits "1010101") := by
  constructor
  intro i L R
  rfl

theorem turn_01101000 : TurnCap 2 151 (bits "01101000") (bits "1010101") := by
  constructor
  intro i L R
  rfl

theorem turn_000010010 : TurnCap 2 127 (bits "000010010") (bits "10110101") := by
  constructor
  intro i L R
  rfl

theorem turn_000110000 : TurnCap 2 119 (bits "000110000") (bits "10110101") := by
  constructor
  intro i L R
  rfl

theorem turn_001100000 : TurnCap 2 127 (bits "001100000") (bits "10101011") := by
  constructor
  intro i L R
  rfl

theorem turn_0000100000 : TurnCap 2 135 (bits "0000100000") (bits "101101011") := by
  constructor
  intro i L R
  rfl

theorem turn_0101110000 : TurnCap 1 83 (bits "0101110000") (bits "101") := by
  constructor
  intro i L R
  rfl

theorem turn_1000010000 : TurnCap 1 87 (bits "1000010000") (bits "101") := by
  constructor
  intro i L R
  rfl

theorem turn_1010110000 : TurnCap 1 79 (bits "1010110000") (bits "101") := by
  constructor
  intro i L R
  rfl

theorem turn_01101110000 : TurnCap 2 189 (bits "01101110000") (bits "1010101101") := by
  constructor
  intro i L R
  rfl

theorem turn_10010010000 : TurnCap 2 191 (bits "10010010000") (bits "1010101101") := by
  constructor
  intro i L R
  rfl

theorem turn_000100101000 : TurnCap 2 215 (bits "000100101000") (bits "10101010101") := by
  constructor
  intro i L R
  rfl

theorem turn_000110010000 : TurnCap 2 147 (bits "000110010000") (bits "10110010101") := by
  constructor
  intro i L R
  rfl

theorem turn_001100110010 : TurnCap 2 165 (bits "001100110010") (bits "10101010101") := by
  constructor
  intro i L R
  rfl

theorem turn_001101101000 : TurnCap 2 197 (bits "001101101000") (bits "10101010101") := by
  constructor
  intro i L R
  rfl

theorem turn_011010010010 : TurnCap 2 197 (bits "011010010010") (bits "10101010101") := by
  constructor
  intro i L R
  rfl

theorem turn_0000100110010 : TurnCap 2 173 (bits "0000100110010") (bits "101101010101") := by
  constructor
  intro i L R
  rfl

theorem turn_0000101101000 : TurnCap 2 205 (bits "0000101101000") (bits "101101010101") := by
  constructor
  intro i L R
  rfl

theorem turn_0001100010010 : TurnCap 2 165 (bits "0001100010010") (bits "101101010101") := by
  constructor
  intro i L R
  rfl

theorem turn_0001100110000 : TurnCap 2 157 (bits "0001100110000") (bits "101101010101") := by
  constructor
  intro i L R
  rfl

theorem turn_0011000010010 : TurnCap 2 173 (bits "0011000010010") (bits "101010110101") := by
  constructor
  intro i L R
  rfl

theorem turn_0011000110000 : TurnCap 2 165 (bits "0011000110000") (bits "101010110101") := by
  constructor
  intro i L R
  rfl

theorem turn_0011001100000 : TurnCap 2 173 (bits "0011001100000") (bits "101010101011") := by
  constructor
  intro i L R
  rfl

theorem turn_0101110010000 : TurnCap 1 111 (bits "0101110010000") (bits "010101") := by
  constructor
  intro i L R
  rfl

theorem turn_0110100100000 : TurnCap 2 205 (bits "0110100100000") (bits "101010101011") := by
  constructor
  intro i L R
  rfl

theorem turn_1000010010000 : TurnCap 1 115 (bits "1000010010000") (bits "010101") := by
  constructor
  intro i L R
  rfl

theorem turn_1010110010000 : TurnCap 1 107 (bits "1010110010000") (bits "010101") := by
  constructor
  intro i L R
  rfl

#print axioms excursion_of_cap
#print axioms phaseCap2
#print axioms phaseCap12
#print axioms phaseCap18
#print axioms phaseCap29
#print axioms phaseCap39
#print axioms phaseCap48
#print axioms turn_0010
#print axioms turn_00000
#print axioms turn_00110010
#print axioms turn_01101000
#print axioms turn_000010010
#print axioms turn_000110000
#print axioms turn_001100000
#print axioms turn_0000100000
#print axioms turn_0101110000
#print axioms turn_1000010000
#print axioms turn_1010110000
#print axioms turn_01101110000
#print axioms turn_10010010000
#print axioms turn_000100101000
#print axioms turn_000110010000
#print axioms turn_001100110010
#print axioms turn_001101101000
#print axioms turn_011010010010
#print axioms turn_0000100110010
#print axioms turn_0000101101000
#print axioms turn_0001100010010
#print axioms turn_0001100110000
#print axioms turn_0011000010010
#print axioms turn_0011000110000
#print axioms turn_0011001100000
#print axioms turn_0101110010000
#print axioms turn_0110100100000
#print axioms turn_1000010010000
#print axioms turn_1010110010000
end BB6.Agent6H1142.Interaction
