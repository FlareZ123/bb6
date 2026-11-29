import Agent23C1LBDefect
namespace BB6.Agent23C1LBLeftDefect
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def innerP : PartialMachine := table [21, 14, 22, 18, 11, 15, 16, 23, 0, 19, 3, 2]
theorem inner (k : Nat) (R : List Bool) : run0 innerP (2*k+23) ⟨0,[],[false,true,true,true] ++ rep [true] k ++ [false] ++ R⟩ = some ⟨0,[],[false,true,true] ++ rep [true] k ++ [false,true,true,true,true] ++ R⟩ := by
  have h1 : run0 innerP 8 ⟨0,[],[false,true,true,true] ++ rep [true] k ++ [false] ++ R⟩ = some ⟨3,[true,false,true],[true,true,true,true] ++ rep [true] k ++ [false] ++ R⟩ := by rfl
  have h2 := sweepR innerP 3 [true] [true,true,true,true] [true] [true] 1 (by intro L R; rfl) k ([false,true]) ([false] ++ R)
  have h3 : run0 innerP 10 ⟨3,[true] ++ rep [true] k ++ [false,true],[true,true,true,true,false] ++ R⟩ = some ⟨0,[true] ++ rep [true] k ++ [false,true],[false,true,true,true,true] ++ R⟩ := by rfl
  have h4 := sweepL innerP 0 [true] [] [true] [true] 1 (by intro L R; rfl) k ([false,true]) ([false,true,true,true,true] ++ R)
  have h5 : run0 innerP 5 ⟨0,[true,false,true],rep [true] k ++ [false,true,true,true,true] ++ R⟩ = some ⟨0,[],[false,true,true] ++ rep [true] k ++ [false,true,true,true,true] ++ R⟩ := by rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5
  have H := join0 (join0 (join0 (join0 (h1) h2) h3) h4) h5
  rw [show 8+1*k+10+1*k+5=2*k+23 by omega] at H
  simpa only [List.append_assoc] using H
def outerP : PartialMachine := table [21, 14, 22, 18, 11, 15, 16, 23, 0, 19, 3, 2]
theorem outer (k : Nat) : run0 outerP (2*k+25) ⟨0,[],[false,true,true,true,true] ++ rep [true] k⟩ = some ⟨0,[],[false,true,true,true] ++ rep [true] k ++ [false,true,true,true,true]⟩ := by
  have h1 : run0 outerP 8 ⟨0,[],[false,true,true,true,true] ++ rep [true] k⟩ = some ⟨3,[true,false,true],[true,true,true,true,true] ++ rep [true] k⟩ := by rfl
  have h2 := sweepR outerP 3 [true] [true,true,true,true,true] [true] [true] 1 (by intro L R; rfl) k ([false,true]) ([])
  have h3 : run0 outerP 11 ⟨3,[true] ++ rep [true] k ++ [false,true],[true,true,true,true,true]⟩ = some ⟨0,[true,true] ++ rep [true] k ++ [false,true],[false,true,true,true,true]⟩ := by rfl
  have h4 := sweepL outerP 0 [true,true] [] [true] [true] 1 (by intro L R; rfl) k ([false,true]) ([false,true,true,true,true])
  have h5 : run0 outerP 6 ⟨0,[true,true,false,true],rep [true] k ++ [false,true,true,true,true]⟩ = some ⟨0,[],[false,true,true,true] ++ rep [true] k ++ [false,true,true,true,true]⟩ := by rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5
  have H := join0 (join0 (join0 (join0 (h1) h2) h3) h4) h5
  rw [show 8+1*k+11+1*k+6=2*k+25 by omega] at H
  simpa only [List.append_assoc] using H
def finishP : PartialMachine := table [21, 14, 22, 18, 11, 15, 16, 23, 0, 19, 3, 2]
theorem finish (k : Nat) : run0 finishP 23 ⟨0,[],[false,true,true,false,true,true,true,true] ++ rep [true] k⟩ = some ⟨0,[],[false,true,true,true,true,true,true,true,true,true,true] ++ rep [true] k⟩ := by
  have h1 : run0 finishP 23 ⟨0,[],[false,true,true,false,true,true,true,true] ++ rep [true] k⟩ = some ⟨0,[],[false,true,true,true,true,true,true,true,true,true,true] ++ rep [true] k⟩ := by rfl
  exact h1
def p : PartialMachine := innerP
def cfg (a b : Nat) : Z0 := ⟨0,[],[false] ++ rep [true] (a+2) ++ [false] ++ rep [true] b⟩
def solid (k : Nat) : Z0 := ⟨0,[],[false] ++ rep [true] (k+4)⟩
def cost : Nat → Nat | 0 => 0 | k+1 => 2*k+23+cost k
theorem drain (k b : Nat) : run0 p (cost k) (cfg k b) = some (cfg 0 (b+4*k)) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    have h : run0 p (2*k+23) (cfg (k+1) b) = some (cfg k (b+4)) := by
      simpa only [p,cfg,rep,List.append_assoc,List.cons_append,List.nil_append] using inner k (rep [true] b)
    have H := join0 h (ih (b+4))
    simpa only [cost,show b+4+4*k=b+4*(k+1) by omega] using H
theorem growth (k : Nat) : run0 p (2*k+25+cost (k+1)+23) (solid k) = some (solid (4*(k+1)+6)) := by
  have h1 : run0 p (2*k+25) (solid k) = some (cfg (k+1) 4) := by
    simpa only [p,innerP,outerP,solid,cfg,rep,List.append_assoc,List.cons_append,List.nil_append] using outer k
  have h2 := drain (k+1) 4
  have h3 : run0 p 23 (cfg 0 (4+4*(k+1))) = some (solid (4*(k+1)+6)) := by
    have H := finish (4*(k+1))
    simpa only [p,innerP,finishP,cfg,solid,show 4+4*(k+1)=4*(k+1)+4 by omega,rep,List.append_assoc,List.cons_append,List.nil_append,Nat.zero_mul,Nat.zero_add] using H
  exact join0 (join0 h1 h2) h3
def idx : Nat → Nat | 0 => 0 | n+1 => 4*(idx n+1)+6
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p (fun n => solid (idx n)) 13 (fun n => 2*idx n+25+cost (idx n+1)+23)
    (by decide +kernel) (by intro n; omega) (by intro n; simpa only [idx] using growth (idx n)) m hm
#print axioms never
end BB6.Agent23C1LBLeftDefect
