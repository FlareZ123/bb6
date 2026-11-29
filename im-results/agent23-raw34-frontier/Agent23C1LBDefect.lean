import Agent23C1LBBinary2
namespace BB6.Agent23C1LBDefect
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def inner0P : PartialMachine := table [21, 20, 22, 18, 11, 15, 16, 23, 0, 7, 18, 2]
theorem inner0 (k : Nat) (R : List Bool) : run0 inner0P (8*k+11) ⟨3,[false,true,true,true,true] ++ rep [true] k ++ [false] ++ R,[]⟩ = some ⟨3,[false,true,true,true] ++ rep [true] k ++ [false,true,true] ++ R,[]⟩ := by
  have h1 : run0 inner0P 1 ⟨3,[false,true,true,true,true] ++ rep [true] k ++ [false] ++ R,[]⟩ = some ⟨2,[true,true,true,true] ++ rep [true] k ++ [false] ++ R,[true]⟩ := by rfl
  have h2 := sweepL inner0P 2 [true,true,true,true] [true] [true] [true] 7 (by intro L R; rfl) k ([false] ++ R) ([])
  have h3 : run0 inner0P 7 ⟨2,[true,true,true,true,false] ++ R,[true] ++ rep [true] k⟩ = some ⟨3,[true,false,true,true] ++ R,[true,true] ++ rep [true] k⟩ := by rfl
  have h4 := sweepR inner0P 3 [true] [true,true] [true] [true] 1 (by intro L R; rfl) k ([false,true,true] ++ R) ([])
  have h5 : run0 inner0P 3 ⟨3,[true] ++ rep [true] k ++ [false,true,true] ++ R,[true,true]⟩ = some ⟨3,[false,true,true,true] ++ rep [true] k ++ [false,true,true] ++ R,[]⟩ := by rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5
  have H := join0 (join0 (join0 (join0 (h1) h2) h3) h4) h5
  rw [show 1+7*k+7+1*k+3=8*k+11 by omega] at H
  simpa only [List.append_assoc] using H
def outer0P : PartialMachine := table [21, 20, 22, 18, 11, 15, 16, 23, 0, 7, 18, 2]
theorem outer0 (k : Nat) : run0 outer0P (16*k+49) ⟨3,[false,true,true,true,false,true,true,true,true,true] ++ rep [true] k,[]⟩ = some ⟨3,[false,true,true,true,true,true,true] ++ rep [true] k ++ [false,true,true,true,true],[]⟩ := by
  have h1 : run0 outer0P 5 ⟨3,[false,true,true,true,false,true,true,true,true,true] ++ rep [true] k,[]⟩ = some ⟨4,[true,true,true,true,true] ++ rep [true] k,[true,false,true,true,true]⟩ := by rfl
  have h2 := sweepL outer0P 4 [true,true,true,true,true] [true] [true] [true] 7 (by intro L R; rfl) k ([]) ([false,true,true,true])
  have h3 : run0 outer0P 26 ⟨4,[true,true,true,true,true],[true] ++ rep [true] k ++ [false,true,true,true]⟩ = some ⟨3,[true,false,true,true],[true,true,true] ++ rep [true] k ++ [false,true,true,true]⟩ := by rfl
  have h4 := sweepR outer0P 3 [true] [true,true,true] [true] [true] 1 (by intro L R; rfl) k ([false,true,true]) ([false,true,true,true])
  have h5 : run0 outer0P 5 ⟨3,[true] ++ rep [true] k ++ [false,true,true],[true,true,true,false,true,true,true]⟩ = some ⟨2,[true,true,true,true] ++ rep [true] k ++ [false,true,true],[true,true,true,true]⟩ := by rfl
  have h6 := sweepL outer0P 2 [true,true,true,true] [true,true,true,true] [true] [true] 7 (by intro L R; rfl) k ([false,true,true]) ([])
  have h7 : run0 outer0P 7 ⟨2,[true,true,true,true,false,true,true],[true,true,true,true] ++ rep [true] k⟩ = some ⟨3,[true,false,true,true,true,true],[true,true,true,true,true] ++ rep [true] k⟩ := by rfl
  have h8 := sweepR outer0P 3 [true] [true,true,true,true,true] [true] [true] 1 (by intro L R; rfl) k ([false,true,true,true,true]) ([])
  have h9 : run0 outer0P 6 ⟨3,[true] ++ rep [true] k ++ [false,true,true,true,true],[true,true,true,true,true]⟩ = some ⟨3,[false,true,true,true,true,true,true] ++ rep [true] k ++ [false,true,true,true,true],[]⟩ := by rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have H := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h1) h2) h3) h4) h5) h6) h7) h8) h9
  rw [show 5+7*k+26+1*k+5+7*k+7+1*k+6=16*k+49 by omega] at H
  simpa only [List.append_assoc] using H
def inner1P : PartialMachine := table [21, 20, 22, 18, 11, 15, 16, 23, 0, 7, 19, 2]
theorem inner1 (k : Nat) (R : List Bool) : run0 inner1P (8*k+11) ⟨3,[false,true,true,true,true] ++ rep [true] k ++ [false] ++ R,[]⟩ = some ⟨3,[false,true,true,true] ++ rep [true] k ++ [false,true,true] ++ R,[]⟩ := by
  have h1 : run0 inner1P 1 ⟨3,[false,true,true,true,true] ++ rep [true] k ++ [false] ++ R,[]⟩ = some ⟨2,[true,true,true,true] ++ rep [true] k ++ [false] ++ R,[true]⟩ := by rfl
  have h2 := sweepL inner1P 2 [true,true,true,true] [true] [true] [true] 7 (by intro L R; rfl) k ([false] ++ R) ([])
  have h3 : run0 inner1P 7 ⟨2,[true,true,true,true,false] ++ R,[true] ++ rep [true] k⟩ = some ⟨3,[true,false,true,true] ++ R,[true,true] ++ rep [true] k⟩ := by rfl
  have h4 := sweepR inner1P 3 [true] [true,true] [true] [true] 1 (by intro L R; rfl) k ([false,true,true] ++ R) ([])
  have h5 : run0 inner1P 3 ⟨3,[true] ++ rep [true] k ++ [false,true,true] ++ R,[true,true]⟩ = some ⟨3,[false,true,true,true] ++ rep [true] k ++ [false,true,true] ++ R,[]⟩ := by rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5
  have H := join0 (join0 (join0 (join0 (h1) h2) h3) h4) h5
  rw [show 1+7*k+7+1*k+3=8*k+11 by omega] at H
  simpa only [List.append_assoc] using H
def outer1P : PartialMachine := table [21, 20, 22, 18, 11, 15, 16, 23, 0, 7, 19, 2]
theorem outer1 (k : Nat) : run0 outer1P (16*k+53) ⟨3,[false,true,true,true,false,true,true,true,true,true] ++ rep [true] k,[]⟩ = some ⟨3,[false,true,true,true,true,true,true] ++ rep [true] k ++ [false,true,true,true,true],[]⟩ := by
  have h1 : run0 outer1P 8 ⟨3,[false,true,true,true,false,true,true,true,true,true] ++ rep [true] k,[]⟩ = some ⟨1,[true,true,true,true,true,true] ++ rep [true] k,[false,true,true,true]⟩ := by rfl
  have h2 := sweepL outer1P 1 [true,true,true,true,true,true] [] [true] [true] 7 (by intro L R; rfl) k ([]) ([false,true,true,true])
  have h3 : run0 outer1P 27 ⟨1,[true,true,true,true,true,true],rep [true] k ++ [false,true,true,true]⟩ = some ⟨3,[true,false,true,true],[true,true,true] ++ rep [true] k ++ [false,true,true,true]⟩ := by rfl
  have h4 := sweepR outer1P 3 [true] [true,true,true] [true] [true] 1 (by intro L R; rfl) k ([false,true,true]) ([false,true,true,true])
  have h5 : run0 outer1P 5 ⟨3,[true] ++ rep [true] k ++ [false,true,true],[true,true,true,false,true,true,true]⟩ = some ⟨2,[true,true,true,true] ++ rep [true] k ++ [false,true,true],[true,true,true,true]⟩ := by rfl
  have h6 := sweepL outer1P 2 [true,true,true,true] [true,true,true,true] [true] [true] 7 (by intro L R; rfl) k ([false,true,true]) ([])
  have h7 : run0 outer1P 7 ⟨2,[true,true,true,true,false,true,true],[true,true,true,true] ++ rep [true] k⟩ = some ⟨3,[true,false,true,true,true,true],[true,true,true,true,true] ++ rep [true] k⟩ := by rfl
  have h8 := sweepR outer1P 3 [true] [true,true,true,true,true] [true] [true] 1 (by intro L R; rfl) k ([false,true,true,true,true]) ([])
  have h9 : run0 outer1P 6 ⟨3,[true] ++ rep [true] k ++ [false,true,true,true,true],[true,true,true,true,true]⟩ = some ⟨3,[false,true,true,true,true,true,true] ++ rep [true] k ++ [false,true,true,true,true],[]⟩ := by rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have H := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h1) h2) h3) h4) h5) h6) h7) h8) h9
  rw [show 8+7*k+27+1*k+5+7*k+7+1*k+6=16*k+53 by omega] at H
  simpa only [List.append_assoc] using H
def p (v : Bool) : PartialMachine := if v then inner1P else inner0P
def cfg (a b : Nat) : Z0 := ⟨3,[false] ++ rep [true] (a+3) ++ [false] ++ rep [true] b,[]⟩
theorem inner (v : Bool) (k b : Nat) : run0 (p v) (8*k+11) (cfg (k+1) b) = some (cfg k (b+2)) := by
  cases v with
  | false => simpa only [p,Bool.false_eq_true,ite_false,cfg,rep,List.append_assoc,List.cons_append,List.nil_append] using inner0 k (rep [true] b)
  | true => simpa only [p,ite_true,cfg,rep,List.append_assoc,List.cons_append,List.nil_append] using inner1 k (rep [true] b)
def drainCost : Nat → Nat
  | 0 => 0
  | k+1 => 8*k+11+drainCost k
theorem drain (v : Bool) (k b : Nat) : run0 (p v) (drainCost k) (cfg k b) = some (cfg 0 (b+2*k)) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    have H := join0 (inner v k b) (ih (b+2))
    simpa only [drainCost,show b+2+2*k=b+2*(k+1) by omega] using H
def outerCost (v : Bool) (k : Nat) := 16*k+(if v then 53 else 49)
theorem outer (v : Bool) (k : Nat) : run0 (p v) (outerCost v k) (cfg 0 (k+5)) = some (cfg (k+3) 4) := by
  cases v with
  | false => simpa only [p,outerCost,Bool.false_eq_true,ite_false,inner0P,outer0P,cfg,rep,List.append_assoc,List.cons_append,List.nil_append] using outer0 k
  | true => simpa only [p,outerCost,ite_true,inner1P,outer1P,cfg,rep,List.append_assoc,List.cons_append,List.nil_append] using outer1 k
def idx : Nat → Nat | 0 => 3 | n+1 => 2*idx n+5
theorem growth (v : Bool) (k : Nat) : run0 (p v) (outerCost v k+drainCost (k+3)) (cfg 0 (k+5)) = some (cfg 0 ((2*k+5)+5)) := by
  have H := join0 (outer v k) (drain v (k+3) 4)
  simpa only [show 4+2*(k+3)=2*k+5+5 by omega] using H
theorem never (v : Bool) (m : Machine) (hm : compatible (p v) m) : NeverHalts m :=
  never_of_growth (p v) (fun n => cfg 0 (idx n+5)) (if v then 107 else 103)
    (fun n => outerCost v (idx n)+drainCost (idx n+3))
    (by cases v <;> decide +kernel) (by intro n; cases v <;> simp [outerCost] <;> omega)
    (by intro n; simpa only [idx] using growth v (idx n)) m hm
#print axioms never
end BB6.Agent23C1LBDefect
