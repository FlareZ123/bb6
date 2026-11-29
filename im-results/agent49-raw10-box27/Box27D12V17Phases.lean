import Box27ReturnInvariant
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D12V17Phases
open BB6Coverage BB6Coverage.Agent31Pump

def p (b : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,4⟩)
  | 2,_ => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,true,2⟩)
  | 3,true => some (some ⟨false,false,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨b,true,1⟩)
  | _,_ => none

inductive Phase | a | b | c | d | e | f

def next : Phase → Phase
  | .a => .b | .b => .c | .c => .d | .d => .e | .e => .f | .f => .a

def tail : Phase → List Bool
  | .a => [true,false,true,false,false,true,false,true,false,true]
  | .b => [true,false,true,false,true,false,true,false,true]
  | .c => [true,false,true,true,false,true,false,true]
  | .d => [true,false,true,false,false,true,false,true]
  | .e => [true,false,true,false,true,false,true]
  | .f => [true,false,true,true,false,true]

def midCost : Phase → Nat
  | .c => 90 | .f => 98 | _ => 62

def P : List Bool := [true,false,false]
def Q : List Bool := [true,false,true]
def T : List Bool := [false,false,true]
def cap : List Bool := [false,false,true,false]
def family (n : Nat) (i : Phase) : Z0 := ⟨4,[],cap++rep P 4++rep P n++tail i⟩

theorem first (b : Bool) : run0 (p b) 370 ⟨0,[],[]⟩ = some (family 0 .a) := by cases b <;> rfl

theorem start (b : Bool) (R : List Bool) : run0 (p b) 4 ⟨4,[],cap++R⟩ = some ⟨4,[false,false]++Q,R⟩ := by cases b <;> rfl

theorem rightAtom (b : Bool) (L R : List Bool) : run0 (p b) 9 ⟨4,[false,false]++L,rep P 4++P++R⟩ = some ⟨4,[false,false]++Q++L,rep P 4++R⟩ := by cases b <;> rfl

theorem middle (b : Bool) (i : Phase) (L : List Bool) : run0 (p b) (midCost i) ⟨4,[false,false]++L,rep P 4++tail i⟩ = some ⟨5,rep Q 4++L,[false,false,false]++tail (next i)⟩ := by cases b <;> cases i <;> rfl

theorem leftAtom (b : Bool) (L R : List Bool) : run0 (p b) 7 ⟨5,rep Q 4++Q++L,[false]++R⟩ = some ⟨5,rep Q 4++L,[false]++T++R⟩ := by cases b <;> rfl

theorem finish (b : Bool) (R : List Bool) : run0 (p b) 42 ⟨5,rep Q 4++Q,[false]++R⟩ = some ⟨4,[],cap++rep P 4++[true]++R⟩ := by cases b <;> rfl

theorem rotateT (n : Nat) : [true]++rep T n++[false,false] = rep P (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [true]++(T++rep T n)++[false,false] = P++rep P (n+1)
    rw [← ih]
    simp only [T,P,List.cons_append,List.nil_append,List.append_assoc]

theorem returnStep (b : Bool) (n : Nat) (i : Phase) : run0 (p b) (46+midCost i+16*n) (family n i) = some (family (n+1) (next i)) := by
  have h0 := start b (rep P 4++rep P n++tail i)
  have h1 := sweepR (p b) 4 [false,false] (rep P 4) P Q 9 (rightAtom b) n Q (tail i)
  have h2 := middle b i (rep Q n++Q)
  have h3 := sweepL (p b) 5 (rep Q 4) [false] Q T 7 (leftAtom b) n Q ([false,false]++tail (next i))
  have h4 := finish b (rep T n++[false,false]++tail (next i))
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h0 h1 h2 h3 h4
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  have rot : true::(rep T n++false::false::tail (next i)) = rep P (n+1)++tail (next i) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using congrArg (fun w => w++tail (next i)) (rotateT n)
  simpa only [family,List.append_assoc,List.cons_append,List.nil_append,rot,show 4+9*n+midCost i+7*n+42=46+midCost i+16*n by omega] using H

theorem never (b : Bool) (m : Machine) (hm : compatible (p b) m) : NeverHalts m := by
  apply never_of_return (p b) (fun z => ∃ n i, z=family n i) 370 ?_ ?_ m hm
  · exact ⟨family 0 .a,⟨0,.a,rfl⟩,first b⟩
  · intro z hz
    obtain ⟨n,i,rfl⟩ := hz
    exact ⟨_,family (n+1) (next i),by omega,⟨_,_,rfl⟩,returnStep b n i⟩

#print axioms returnStep
#print axioms never
end BB6.Agent49.Box27D12V17Phases
