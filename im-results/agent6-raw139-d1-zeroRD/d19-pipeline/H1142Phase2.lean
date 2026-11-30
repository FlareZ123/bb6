import H1142RightDriver

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

def bits (s : String) : List Bool := s.toList.map (· == '1')
def alt6 := bits "010101"
def out6 := bits "100101"
def back6 := bits "010110"
def fwdFrame := bits "000001"
def backFrame := bits "0000010010"

theorem rightRun_add (n m : Nat) (s : RightState) :
    rightRun (n+m) s = (rightRun n s).bind (rightRun m) := by
  induction n generalizing s with
  | zero => simp [rightRun]
  | succ n ih =>
    rw [show n+1+m=n+m+1 by omega]
    simp only [rightRun]
    cases rightStep s <;> simp [ih]

theorem joinRight {n m : Nat} {s t u : RightState}
    (h : rightRun n s = some t) (g : rightRun m t = some u) :
    rightRun (n+m) s = some u := by rw [rightRun_add,h]; exact g

theorem phase2_start (R : List Bool) :
    rightRun 10 ⟨2,3,[],bits "01010101" ++ R⟩ =
    some ⟨2,2,bits "01",fwdFrame ++ R⟩ := by rfl

theorem phase2_forward (L R : List Bool) :
    rightRun 18 ⟨2,2,false::L,fwdFrame ++ alt6 ++ R⟩ =
    some ⟨2,2,false::(out6 ++ L),fwdFrame ++ R⟩ := by rfl

theorem phase2_forward_many (n : Nat) (L R : List Bool) :
    rightRun (18*n) ⟨2,2,false::L,fwdFrame ++ rep alt6 n ++ R⟩ =
    some ⟨2,2,false::(rep out6 n ++ L),fwdFrame ++ R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := phase2_forward L (rep alt6 n ++ R)
    have g := ih (out6 ++ L)
    rw [Nat.mul_succ,Nat.add_comm (18*n) 18]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep out6 n) out6 L,rep_snoc out6 n] using joinRight h g

theorem phase2_turn (L R : List Bool) :
    rightRun 157 ⟨2,2,bits "010010110" ++ L,backFrame ++ R⟩ =
    some ⟨2,2,L,backFrame ++ alt6 ++ bits "101" ++ R⟩ := by rfl

theorem phase2_backward (L R : List Bool) :
    rightRun 84 ⟨2,2,back6 ++ L,backFrame ++ R⟩ =
    some ⟨2,2,L,backFrame ++ alt6 ++ R⟩ := by rfl

theorem phase2_backward_many (n : Nat) (L R : List Bool) :
    rightRun (84*n) ⟨2,2,rep back6 n ++ L,backFrame ++ R⟩ =
    some ⟨2,2,L,backFrame ++ rep alt6 n ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := phase2_backward (rep back6 n ++ L) R
    have g := ih (alt6 ++ R)
    rw [Nat.mul_succ,Nat.add_comm (84*n) 84]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep alt6 n) alt6 R,rep_snoc alt6 n] using joinRight h g

theorem phase2_finish (R : List Bool) :
    rightRun 84 ⟨2,2,bits "01011",backFrame ++ R⟩ =
    some ⟨3,0,[],bits "000010010010101" ++ R⟩ := by rfl

theorem phase2_rotate (n : Nat) :
    bits "0101" ++ rep out6 n = rep back6 n ++ bits "0101" := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,← List.append_assoc,show bits "0101" ++ out6 = back6 ++ bits "0101" by rfl,List.append_assoc,ih]
    rfl

/-- Complete phase 2 excursion on an arbitrary long alternating prefix and
    its first aligned double-zero defect. No assumption on the untouched tail. -/
theorem phase2_complete (n : Nat) (R : List Bool) :
    rightRun (287+102*n) ⟨2,3,[],bits "01010101" ++ rep alt6 (n+2) ++ bits "0010" ++ R⟩ =
    some ⟨3,0,[],bits "000010010010101" ++ rep alt6 n ++ alt6 ++ bits "101" ++ R⟩ := by
  have h := phase2_start (rep alt6 (n+2) ++ bits "0010" ++ R)
  have g := phase2_forward_many (n+2) [true] (bits "0010" ++ R)
  have h' : rightRun 10 ⟨2,3,[],bits "01010101" ++ rep alt6 (n+2) ++ (bits "0010" ++ R)⟩ = some ⟨2,2,[false,true],fwdFrame ++ rep alt6 (n+2) ++ (bits "0010" ++ R)⟩ := by
    simpa only [List.append_assoc,show bits "01" = [false,true] by rfl] using h
  have hg := joinRight h' g
  have ht := phase2_turn (bits "0101" ++ rep out6 n ++ [true]) R
  have he : (false::(rep out6 (n+2) ++ [true])) = bits "010010110" ++ (bits "0101" ++ rep out6 n ++ [true]) := by
    simp only [rep,List.append_assoc]
    rfl
  have hf : fwdFrame ++ (bits "0010" ++ R) = backFrame ++ R := by rfl
  rw [he,hf] at hg
  have hgt := joinRight hg ht
  have hl : bits "0101" ++ rep out6 n ++ [true] = rep back6 n ++ bits "01011" := by
    rw [phase2_rotate,List.append_assoc]; rfl
  rw [hl] at hgt
  have hb := phase2_backward_many n (bits "01011") (alt6 ++ bits "101" ++ R)
  have hgb := joinRight hgt hb
  have hz := phase2_finish (rep alt6 n ++ alt6 ++ bits "101" ++ R)
  simp only [List.append_assoc] at hgb hz
  have H := joinRight hgb hz
  simpa only [List.append_assoc,show 10 + 18*(n+2) + 157 + 84*n + 84 = 287+102*n by omega] using H

#print axioms phase2_complete
end BB6.Agent6H1142.Interaction
