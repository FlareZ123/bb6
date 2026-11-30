import H1142Phase2

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

/-- These interior sweeps do not cross the boundary, hence are phase-independent. -/
theorem sweepForward (i : Phase) (L R : List Bool) :
    rightRun 18 ⟨i,2,false::L,fwdFrame ++ alt6 ++ R⟩ =
    some ⟨i,2,false::(out6 ++ L),fwdFrame ++ R⟩ := by rfl

theorem sweepForward_many (i : Phase) (n : Nat) (L R : List Bool) :
    rightRun (18*n) ⟨i,2,false::L,fwdFrame ++ rep alt6 n ++ R⟩ =
    some ⟨i,2,false::(rep out6 n ++ L),fwdFrame ++ R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := sweepForward i L (rep alt6 n ++ R)
    have g := ih (out6 ++ L)
    rw [Nat.mul_succ,Nat.add_comm (18*n) 18]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep out6 n) out6 L,rep_snoc out6 n] using joinRight h g

theorem turn157 (i : Phase) (L R : List Bool) :
    rightRun 157 ⟨i,2,bits "010010110" ++ L,backFrame ++ R⟩ =
    some ⟨i,2,L,backFrame ++ alt6 ++ bits "101" ++ R⟩ := by rfl

theorem sweepBackward (i : Phase) (L R : List Bool) :
    rightRun 84 ⟨i,2,back6 ++ L,backFrame ++ R⟩ =
    some ⟨i,2,L,backFrame ++ alt6 ++ R⟩ := by rfl

theorem sweepBackward_many (i : Phase) (n : Nat) (L R : List Bool) :
    rightRun (84*n) ⟨i,2,rep back6 n ++ L,backFrame ++ R⟩ =
    some ⟨i,2,L,backFrame ++ rep alt6 n ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := sweepBackward i (rep back6 n ++ L) R
    have g := ih (alt6 ++ R)
    rw [Nat.mul_succ,Nat.add_comm (84*n) 84]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep alt6 n) alt6 R,rep_snoc alt6 n] using joinRight h g

theorem phase29_start (R : List Bool) :
    rightRun 11 ⟨29,3,[],bits "101010101" ++ R⟩ =
    some ⟨29,2,bits "010",fwdFrame ++ R⟩ := by rfl

theorem phase29_finish (R : List Bool) :
    rightRun 85 ⟨29,2,bits "010110",backFrame ++ R⟩ =
    some ⟨30,4,[],bits "1000010010010101" ++ R⟩ := by rfl

/-- The second aligned double-zero excursion, translated by one cell. -/
theorem phase29_complete (n : Nat) (R : List Bool) :
    rightRun (289+102*n) ⟨29,3,[],bits "101010101" ++ rep alt6 (n+2) ++ bits "0010" ++ R⟩ =
    some ⟨30,4,[],bits "1000010010010101" ++ rep alt6 n ++ alt6 ++ bits "101" ++ R⟩ := by
  have h := phase29_start (rep alt6 (n+2) ++ bits "0010" ++ R)
  have g := sweepForward_many 29 (n+2) [true,false] (bits "0010" ++ R)
  have h' : rightRun 11 ⟨29,3,[],bits "101010101" ++ rep alt6 (n+2) ++ (bits "0010" ++ R)⟩ = some ⟨29,2,[false,true,false],fwdFrame ++ rep alt6 (n+2) ++ (bits "0010" ++ R)⟩ := by
    simpa only [List.append_assoc,show bits "010" = [false,true,false] by rfl] using h
  have hg := joinRight h' g
  have ht := turn157 29 (bits "0101" ++ rep out6 n ++ [true,false]) R
  have he : (false::(rep out6 (n+2) ++ [true,false])) = bits "010010110" ++ (bits "0101" ++ rep out6 n ++ [true,false]) := by
    simp only [rep,List.append_assoc]; rfl
  have hf : fwdFrame ++ (bits "0010" ++ R) = backFrame ++ R := by rfl
  rw [he,hf] at hg
  have hgt := joinRight hg ht
  have hl : bits "0101" ++ rep out6 n ++ [true,false] = rep back6 n ++ bits "010110" := by
    rw [phase2_rotate,List.append_assoc]; rfl
  rw [hl] at hgt
  have hb := sweepBackward_many 29 n (bits "010110") (alt6 ++ bits "101" ++ R)
  have hgb := joinRight hgt hb
  have hz := phase29_finish (rep alt6 n ++ alt6 ++ bits "101" ++ R)
  simp only [List.append_assoc] at hgb hz
  have H := joinRight hgb hz
  simpa only [List.append_assoc,show 11 + 18*(n+2) + 157 + 84*n + 85 = 289+102*n by omega] using H

#print axioms phase29_complete
end BB6.Agent6H1142.Interaction
