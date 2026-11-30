import H1142Phase2

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.constructorNameAsVariable false
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

inductive ForwardToken where
  | a | b | c | d | e | f

def forwardInput : ForwardToken → List Bool
  | .a => bits "010100"
  | .b => bits "01000"
  | .c => bits "101100"
  | .d => bits "1010100"
  | .e => bits "101000"
  | .f => bits "0101100"

def forwardOutput : ForwardToken → List Bool
  | .a => bits "100100"
  | .b => bits "10100"
  | .c => bits "001000"
  | .d => bits "1001000"
  | .e => bits "101000"
  | .f => bits "1000100"

def forwardCost : ForwardToken → Nat
  | .a => 10 | .b => 7 | .c => 8 | .d => 11 | .e => 8 | .f => 13

theorem streamToken (i : Fin 51) (t : ForwardToken) (L R : List Bool) :
    rightRun (forwardCost t) ⟨i,2,true::L,false::(forwardInput t ++ R)⟩ =
    some ⟨i,2,true::(forwardOutput t ++ L),false::R⟩ := by
  cases t <;> rfl

def streamInputs : List ForwardToken → List Bool
  | [] => []
  | t::ts => forwardInput t ++ streamInputs ts

def streamOutputs : List ForwardToken → List Bool
  | [] => []
  | t::ts => streamOutputs ts ++ forwardOutput t

def streamCosts : List ForwardToken → Nat
  | [] => 0
  | t::ts => forwardCost t + streamCosts ts

/-- Arbitrary mixed stream, with no bound on its length and arbitrary tails. -/
theorem streamRun (i : Fin 51) (ts : List ForwardToken) (L R : List Bool) :
    rightRun (streamCosts ts) ⟨i,2,true::L,false::(streamInputs ts ++ R)⟩ =
    some ⟨i,2,true::(streamOutputs ts ++ L),false::R⟩ := by
  induction ts generalizing L with
  | nil => rfl
  | cons t ts ih =>
    have h := streamToken i t L (streamInputs ts ++ R)
    have g := ih (forwardOutput t ++ L)
    simpa only [streamCosts,streamInputs,streamOutputs,List.append_assoc] using joinRight h g

theorem streamLength (ts : List ForwardToken) :
    (streamInputs ts).length = (streamOutputs ts).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [streamInputs,streamOutputs,List.length_append,ih]
    cases t <;> simp [forwardInput,forwardOutput,bits] <;> omega

inductive StreamEnd where
  | a | b | c | d | e | f | g | h | j | k | l

def terminalInput : StreamEnd → List Bool
  | .a => bits "010101" | .b => bits "01001" | .c => bits "101101"
  | .d => bits "1010101" | .e => bits "0101101" | .f => bits "101001"
  | .g => bits "01101" | .h => bits "10101101" | .j => bits "11010101"
  | .k => bits "1101001" | .l => bits "100"

def terminalLeft : StreamEnd → List Bool
  | .a => bits "0100" | .b => bits "100" | .c => bits "01000"
  | .d => bits "01000" | .e => bits "00100" | .f => bits "1000"
  | .g => bits "0100" | .h => bits "001000" | .j => bits "010000"
  | .k => bits "10000" | .l => []

def terminalRight : StreamEnd → List Bool
  | .c | .g => bits "000"
  | .l => bits "00001"
  | _ => bits "0000"

def terminalCost : StreamEnd → Nat
  | .a => 13 | .b => 10 | .c => 10 | .d => 14 | .e => 16 | .f => 11
  | .g => 9 | .h => 17 | .j => 15 | .k => 12 | .l => 11

theorem streamEnd (i : Fin 51) (e : StreamEnd) (L R : List Bool) :
    rightRun (terminalCost e) ⟨i,2,true::L,false::(terminalInput e ++ R)⟩ =
    some ⟨i,2,terminalLeft e ++ L,terminalRight e ++ R⟩ := by
  cases e <;> rfl

/-- The newly observed event has a universally valid untouched-tail proof. -/
theorem newCap (i : Fin 51) (L R : List Bool) :
    rightRun 12 ⟨i,2,true::L,bits "01101001" ++ R⟩ =
    some ⟨i,2,bits "10000" ++ L,bits "0000" ++ R⟩ := by rfl

theorem streamEntry (i : Fin 51) (L R : List Bool) :
    rightRun 5 ⟨i,2,false::L,bits "0000" ++ R⟩ =
    some ⟨i,2,true::(bits "101" ++ L),false::R⟩ := by rfl

/-- Entry, arbitrary forward stream and one of eleven terminal caps. -/
theorem streamComplete (i : Fin 51) (ts : List ForwardToken) (e : StreamEnd) (L R : List Bool) :
    rightRun (5+streamCosts ts+terminalCost e)
      ⟨i,2,false::L,bits "0000" ++ streamInputs ts ++ terminalInput e ++ R⟩ =
    some ⟨i,2,terminalLeft e ++ streamOutputs ts ++ bits "101" ++ L,terminalRight e ++ R⟩ := by
  have h := streamEntry i L (streamInputs ts ++ (terminalInput e ++ R))
  have g := streamRun i ts (bits "101" ++ L) (terminalInput e ++ R)
  have f := streamEnd i e (streamOutputs ts ++ bits "101" ++ L) R
  simp only [List.append_assoc] at h g f
  simpa only [List.append_assoc] using joinRight (joinRight h g) f

inductive BackToken where
  | pair | triple

def backInput : BackToken → List Bool
  | .pair => bits "10" | .triple => bits "110"

def backOutput : BackToken → List Bool
  | .pair => bits "01" | .triple => bits "001"

def backCost : BackToken → Nat
  | .pair => 10 | .triple => 11

theorem popToken (i : Fin 51) (t : BackToken) (L R : List Bool) :
    rightRun (backCost t) ⟨i,2,backInput t ++ L,bits "000" ++ R⟩ =
    some ⟨i,2,L,bits "000" ++ backOutput t ++ R⟩ := by
  cases t <;> rfl

def backInputs : List BackToken → List Bool
  | [] => []
  | t::ts => backInput t ++ backInputs ts

def backOutputs : List BackToken → List Bool
  | [] => []
  | t::ts => backOutputs ts ++ backOutput t

def backCosts : List BackToken → Nat
  | [] => 0
  | t::ts => backCost t + backCosts ts

/-- Arbitrary mixed backward stream; not restricted to periodic repetitions. -/
theorem popStream (i : Fin 51) (ts : List BackToken) (L R : List Bool) :
    rightRun (backCosts ts) ⟨i,2,backInputs ts ++ L,bits "000" ++ R⟩ =
    some ⟨i,2,L,bits "000" ++ backOutputs ts ++ R⟩ := by
  induction ts generalizing R with
  | nil => rfl
  | cons t ts ih =>
    have h := popToken i t (backInputs ts ++ L) R
    have g := ih (backOutput t ++ R)
    simp only [List.append_assoc] at h g
    simpa only [backCosts,backInputs,backOutputs,List.append_assoc] using joinRight h g

#print axioms streamRun
#print axioms streamLength
#print axioms newCap
#print axioms streamComplete
#print axioms popStream
end BB6.Agent6H1142.Interaction
