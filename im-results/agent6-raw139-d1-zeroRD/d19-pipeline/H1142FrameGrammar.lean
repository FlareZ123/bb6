import H1142ShortPhases

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

/-! An interior four-zero frame supports an unbounded token transducer.
    The boundary phase is arbitrary and neither untouched tail is queried. -/

def frame4 := bits "0000"
def frame5 := bits "00001"

theorem tokenStart (i : Phase) (L R : List Bool) :
    rightRun 8 ⟨i,2,bits "01" ++ L,frame4 ++ R⟩ =
      some ⟨i,3,bits "001011" ++ L,R⟩ := by rfl

theorem tokenD_ones (i : Phase) (n : Nat) (L R : List Bool) :
    rightRun n ⟨i,3,L,rep [true] n ++ R⟩ =
      some ⟨i,3,rep [false] n ++ L,R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h : rightRun 1 ⟨i,3,L,[true] ++ (rep [true] n ++ R)⟩ =
        some ⟨i,3,[false] ++ L,rep [true] n ++ R⟩ := by rfl
    have g := ih ([false] ++ L)
    have H := joinRight h g
    rw [Nat.add_comm 1 n] at H
    simpa only [rep,List.append_assoc,← List.append_assoc (rep [false] n) [false] L,rep_snoc [false] n] using H

theorem tokenEndLong (i : Phase) (L R : List Bool) :
    rightRun 10 ⟨i,3,L,bits "010101" ++ R⟩ =
      some ⟨i,2,bits "01" ++ L,frame4 ++ R⟩ := by rfl

theorem tokenEndShort (i : Phase) (L R : List Bool) :
    rightRun 6 ⟨i,3,L,bits "011010" ++ R⟩ =
      some ⟨i,2,bits "01" ++ L,frame4 ++ R⟩ := by rfl

/-- Each token consists of an arbitrary unary one-run and one of two six-bit
    suffixes. Both alternatives produce the same left-stack word. -/
abbrev PushToken := Nat × Bool

def tokenInput (t : PushToken) : List Bool :=
  rep [true] t.1 ++ bits (if t.2 then "011010" else "010101")

def tokenOutput (t : PushToken) : List Bool :=
  rep [false] t.1 ++ bits "001011"

def tokenCost (t : PushToken) : Nat :=
  (if t.2 then 14 else 18) + t.1

theorem pushToken (i : Phase) (t : PushToken) (L R : List Bool) :
    rightRun (tokenCost t) ⟨i,2,bits "01" ++ L,frame4 ++ tokenInput t ++ R⟩ =
      some ⟨i,2,bits "01" ++ tokenOutput t ++ L,frame4 ++ R⟩ := by
  rcases t with ⟨n,b⟩
  cases b
  · have h := tokenStart i L (rep [true] n ++ (bits "010101" ++ R))
    have g := tokenD_ones i n (bits "001011" ++ L) (bits "010101" ++ R)
    have hg := joinRight h g
    have f := tokenEndLong i (rep [false] n ++ (bits "001011" ++ L)) R
    have H := joinRight hg f
    simpa only [tokenInput,tokenOutput,tokenCost,Prod.fst,Prod.snd,Bool.false_eq_true,ite_false,List.append_assoc,
      show 8+n+10=18+n by omega] using H
  · have h := tokenStart i L (rep [true] n ++ (bits "011010" ++ R))
    have g := tokenD_ones i n (bits "001011" ++ L) (bits "011010" ++ R)
    have hg := joinRight h g
    have f := tokenEndShort i (rep [false] n ++ (bits "001011" ++ L)) R
    have H := joinRight hg f
    simpa only [tokenInput,tokenOutput,tokenCost,Prod.fst,Prod.snd,ite_true,List.append_assoc,
      show 8+n+6=14+n by omega] using H

def tokenInputs : List PushToken → List Bool
  | [] => []
  | t::ts => tokenInput t ++ tokenInputs ts

def tokenOutputs : List PushToken → List Bool
  | [] => []
  | t::ts => tokenOutputs ts ++ tokenOutput t

def tokenCosts : List PushToken → Nat
  | [] => 0
  | t::ts => tokenCost t + tokenCosts ts

/-- The source driver processes an arbitrary finite sequence of independently
    chosen unary lengths and suffix types, not merely a periodic block. -/
theorem pushTokenStream (i : Phase) (ts : List PushToken) (L R : List Bool) :
    rightRun (tokenCosts ts) ⟨i,2,bits "01" ++ L,frame4 ++ tokenInputs ts ++ R⟩ =
      some ⟨i,2,bits "01" ++ tokenOutputs ts ++ L,frame4 ++ R⟩ := by
  induction ts generalizing L with
  | nil => simp [tokenCosts,tokenInputs,tokenOutputs,rightRun]
  | cons t ts ih =>
    have h := pushToken i t L (tokenInputs ts ++ R)
    have g := ih (tokenOutput t ++ L)
    simp only [List.append_assoc] at h g
    simpa only [tokenCosts,tokenInputs,tokenOutputs,List.append_assoc] using joinRight h g

theorem pushFrameEntry (i : Phase) (L R : List Bool) :
    rightRun 44 ⟨i,2,false::L,fwdFrame ++ bits "00110101" ++ R⟩ =
      some ⟨i,2,bits "01" ++ (bits "000101101" ++ L),frame4 ++ R⟩ := by rfl

theorem pushFrameEndZero (i : Phase) (L R : List Bool) :
    rightRun 16 ⟨i,2,bits "01" ++ L,frame4 ++ bits "00" ++ R⟩ =
      some ⟨i,2,bits "11" ++ L,fwdFrame ++ R⟩ := by rfl

/-- Two arbitrary-token families that occur in long authentic excursions.
    The extra 16-step terminal cap handles an ending 00 instead of 01. -/
theorem pushFrameStream01 (i : Phase) (ts : List PushToken) (L R : List Bool) :
    rightRun (44+tokenCosts ts)
        ⟨i,2,false::L,fwdFrame ++ bits "00110101" ++ tokenInputs ts ++ bits "01" ++ R⟩ =
      some ⟨i,2,bits "01" ++ tokenOutputs ts ++ bits "000101101" ++ L,fwdFrame ++ R⟩ := by
  have h := pushFrameEntry i L (tokenInputs ts ++ (bits "01" ++ R))
  have g := pushTokenStream i ts (bits "000101101" ++ L) (bits "01" ++ R)
  have H := joinRight h g
  simpa only [List.append_assoc,← List.append_assoc frame4 (bits "01") R,
    show frame4 ++ bits "01" = fwdFrame by rfl] using H

theorem pushFrameStream00 (i : Phase) (ts : List PushToken) (L R : List Bool) :
    rightRun (44+tokenCosts ts+16)
        ⟨i,2,false::L,fwdFrame ++ bits "00110101" ++ tokenInputs ts ++ bits "00" ++ R⟩ =
      some ⟨i,2,bits "11" ++ tokenOutputs ts ++ bits "000101101" ++ L,fwdFrame ++ R⟩ := by
  have h := pushFrameEntry i L (tokenInputs ts ++ (bits "00" ++ R))
  have g := pushTokenStream i ts (bits "000101101" ++ L) (bits "00" ++ R)
  have hg := joinRight h g
  simp only [List.append_assoc] at hg
  have f := pushFrameEndZero i (tokenOutputs ts ++ (bits "000101101" ++ L)) R
  simp only [List.append_assoc] at f
  simpa only [List.append_assoc] using joinRight hg f

/-! The complementary leftward alternating-run transducer. -/

theorem popPairStart (i : Phase) (L R : List Bool) :
    rightRun 10 ⟨i,2,bits "10" ++ L,fwdFrame ++ R⟩ =
      some ⟨i,2,L,frame5 ++ bits "001" ++ R⟩ := by rfl

theorem popPair (i : Phase) (L R : List Bool) :
    rightRun 10 ⟨i,2,bits "10" ++ L,frame5 ++ R⟩ =
      some ⟨i,2,L,frame5 ++ bits "01" ++ R⟩ := by rfl

theorem popPairMany (i : Phase) (n : Nat) (L R : List Bool) :
    rightRun (10*n) ⟨i,2,rep (bits "10") n ++ L,frame5 ++ R⟩ =
      some ⟨i,2,L,frame5 ++ rep (bits "01") n ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := popPair i (rep (bits "10") n ++ L) R
    have g := ih (bits "01" ++ R)
    have H := joinRight h g
    rw [Nat.mul_succ,Nat.add_comm (10*n) 10]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep (bits "01") n) (bits "01") R,rep_snoc (bits "01") n] using H

theorem popEnd6 (i : Phase) (L R : List Bool) :
    rightRun 11 ⟨i,2,bits "110" ++ L,fwdFrame ++ R⟩ =
      some ⟨i,2,L,fwdFrame ++ bits "001" ++ R⟩ := by rfl

theorem popEnd5 (i : Phase) (L R : List Bool) :
    rightRun 11 ⟨i,2,bits "110" ++ L,frame5 ++ R⟩ =
      some ⟨i,2,L,fwdFrame ++ bits "01" ++ R⟩ := by rfl

theorem popAlternating (i : Phase) (n : Nat) (L R : List Bool) :
    rightRun (11+10*n)
        ⟨i,2,rep (bits "10") n ++ bits "110" ++ L,fwdFrame ++ R⟩ =
      some ⟨i,2,L,fwdFrame ++ rep (bits "01") n ++ bits "001" ++ R⟩ := by
  cases n with
  | zero => simpa [rep] using popEnd6 i L R
  | succ n =>
    have h := popPairStart i (rep (bits "10") n ++ (bits "110" ++ L)) R
    have g := popPairMany i n (bits "110" ++ L) (bits "001" ++ R)
    simp only [List.append_assoc] at h g
    have hg := joinRight h g
    have f := popEnd5 i L (rep (bits "01") n ++ (bits "001" ++ R))
    simp only [List.append_assoc] at hg f
    have H := joinRight hg f
    simpa only [rep,List.append_assoc,show 10+10*n+11=11+10*(n+1) by omega] using H

#print axioms pushTokenStream
#print axioms pushFrameStream01
#print axioms pushFrameStream00
#print axioms popAlternating
end BB6.Agent6H1142.Interaction
