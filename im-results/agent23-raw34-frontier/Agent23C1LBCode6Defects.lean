import SweepPumping
import Raw34Plan

open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent23C1LBMirrorDefect

def p : PartialMachine := table [21,0,22,6,11,15,16,23,2,19,23,19]

def cfg (k b : Nat) : Z0 := ⟨5,[],[true] ++ rep [true] k ++ [false] ++ rep [true] b⟩
def gate (n : Nat) : Z0 := ⟨4,[],[false] ++ rep [true] n⟩

theorem inner (k : Nat) (R : List Bool) :
    run0 p (2*k+7) ⟨5,[],[true,true] ++ rep [true] k ++ [false] ++ R⟩ =
      some ⟨5,[],[true] ++ rep [true] k ++ [false,true,true] ++ R⟩ := by
  have h1 : run0 p 2 ⟨5,[],[true,true] ++ rep [true] k ++ [false] ++ R⟩ =
      some ⟨3,[true,true,true],rep [true] k ++ [false] ++ R⟩ := by rfl
  have h2 := sweepR p 3 [true,true,true] [] [true] [true] 1 (by intro L R; rfl) k [] ([false] ++ R)
  have h3 : run0 p 5 ⟨3,[true,true,true] ++ rep [true] k,[false] ++ R⟩ =
      some ⟨5,rep [true] k,[true,false,true,true] ++ R⟩ := by rfl
  have h4 := sweepL p 5 [] [] [true] [true] 1 (by intro L R; rfl) k [] ([true,false,true,true] ++ R)
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3 h4
  have H := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 2+1*k+5+1*k=2*k+7 by omega] at H
  have hr : rep [true] k ++ ([true,false,true,true] ++ R) = [true] ++ rep [true] k ++ [false,true,true] ++ R := by
    change rep [true] k ++ ([true] ++ ([false,true,true] ++ R)) = _
    rw [← List.append_assoc (rep [true] k) [true],rep_snoc]
    simp only [List.append_assoc]
  rw [hr] at H
  simpa only [List.append_assoc] using H

theorem inner_cfg (k b : Nat) : run0 p (2*k+7) (cfg (k+1) b) = some (cfg k (b+2)) := by
  simpa only [cfg,rep,List.append_assoc,List.cons_append,List.nil_append] using inner k (rep [true] b)

theorem base (b : Nat) : run0 p 5 (cfg 0 b) = some (gate (b+2)) := by rfl

def drainCost : Nat → Nat | 0 => 5 | k+1 => 2*k+7+drainCost k

theorem drain (k b : Nat) : run0 p (drainCost k) (cfg k b) = some (gate (b+2*(k+1))) := by
  induction k generalizing b with
  | zero => simpa only [drainCost,Nat.zero_add,Nat.mul_one] using base b
  | succ k ih =>
    have H := join0 (inner_cfg k b) (ih (b+2))
    simpa only [drainCost,show b+2+2*(k+1)=b+2*(k+1+1) by omega] using H

def edge (k : Nat) : Z0 := ⟨3,[false,true,true,true] ++ rep [true] k ++ [false,true,true],[]⟩

theorem enter (k : Nat) : run0 p (k+7) (gate (k+3)) = some (edge k) := by
  have h1 : run0 p 4 (gate (k+3)) = some ⟨3,[true,false,true,true],rep [true] (k+2)⟩ := by rfl
  have h2 := sweepR p 3 [true] [] [true] [true] 1 (by intro L R; rfl) (k+2) [false,true,true] []
  have h3 : run0 p 1 ⟨3,[true] ++ rep [true] (k+2) ++ [false,true,true],[]⟩ = some (edge k) := by rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3
  have H := join0 (join0 h1 h2) h3
  rw [show 4+1*(k+2)+1=k+7 by omega] at H
  exact H

theorem outer (k : Nat) : run0 p (3*k+11) (edge k) = some (cfg (k+1) 4) := by
  have h1 : run0 p 4 (edge k) = some ⟨5,rep [true] k ++ [false,true,true],[true,false,true,true]⟩ := by rfl
  have h2 := sweepL p 5 [] [] [true] [true] 1 (by intro L R; rfl) k [false,true,true] [true,false,true,true]
  have h3 : run0 p 1 ⟨5,[false,true,true],[true] ++ rep [true] k ++ [false,true,true]⟩ = some ⟨3,[true,true,true,true],rep [true] k ++ [false,true,true]⟩ := by rfl
  have h4 := sweepR p 3 [true,true,true,true] [] [true] [true] 1 (by intro L R; rfl) k [] [false,true,true]
  have h5 : run0 p 5 ⟨3,[true,true,true,true] ++ rep [true] k,[false,true,true]⟩ = some ⟨5,[true] ++ rep [true] k,[true,false,true,true,true,true]⟩ := by rfl
  have h6 := sweepL p 5 [] [] [true] [true] 1 (by intro L R; rfl) (k+1) [] [true,false,true,true,true,true]
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5 h6
  have hr : rep [true] k ++ [true,false,true,true] = [true] ++ rep [true] k ++ [false,true,true] := by
    change rep [true] k ++ ([true] ++ [false,true,true]) = _
    rw [← List.append_assoc (rep [true] k) [true],rep_snoc]
  rw [hr] at h2
  have H := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
  rw [show 4+1*k+1+1*k+5+1*(k+1)=3*k+11 by omega] at H
  have hr2 : rep [true] (k+1) ++ [true,false,true,true,true,true] = [true] ++ rep [true] (k+1) ++ [false,true,true,true,true] := by
    change rep [true] (k+1) ++ ([true] ++ [false,true,true,true,true]) = _
    rw [← List.append_assoc (rep [true] (k+1)) [true],rep_snoc]
  rw [hr2] at H
  simpa only [cfg,rep,List.append_assoc,List.cons_append,List.nil_append] using H

theorem growth (k : Nat) : run0 p (k+7+(3*k+11)+drainCost (k+1)) (gate (k+3)) = some (gate ((2*k+5)+3)) := by
  have H := join0 (join0 (enter k) (outer k)) (drain (k+1) 4)
  simpa only [show 4+2*(k+1+1)=2*k+5+3 by omega] using H

def idx : Nat → Nat | 0 => 3 | k+1 => 2*idx k+5

theorem initial : run0 p 25 ⟨0,[],[]⟩ = some (gate (idx 0+3)) := by decide +kernel

theorem period (n : Nat) : run0 p (idx n+7+(3*idx n+11)+drainCost (idx n+1)) (gate (idx n+3)) = some (gate (idx (n+1)+3)) := by
  simpa only [idx] using growth (idx n)
theorem positive (n : Nat) : 0 < idx n+7+(3*idx n+11)+drainCost (idx n+1) := by omega
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p (fun n => gate (idx n+3)) 25
    (fun n => idx n+7+(3*idx n+11)+drainCost (idx n+1)) initial positive period m hm
#print axioms never
end BB6.Agent23C1LBMirrorDefect

namespace BB6.Agent23C1LBRightDefect

def p : PartialMachine := table [21,0,22,6,11,15,16,23,14,7,25,11]
def edge (a b : Nat) : Z0 := ⟨3,[false] ++ rep [true] a ++ [false] ++ rep [true] b,[]⟩

theorem pair_rep (k : Nat) : rep [true,true] k = rep [true] (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 2*(k+1)=2*k+2 by omega]; simp only [rep,ih,List.append_assoc,List.cons_append,List.nil_append]

theorem pair_sweep (k : Nat) (L R : List Bool) :
    run0 p (10*k) ⟨3,[false,true,false,true] ++ rep [true] (2*k) ++ L,R⟩ =
    some ⟨3,[false,true,false,true] ++ L,rep [true] (2*k) ++ R⟩ := by
  have H := sweepL p 3 [false,true,false,true] [] [true,true] [true,true] 10 (by intro L R; rfl) k L R
  simpa only [pair_rep,List.nil_append] using H

theorem finish (c : Nat) (L : List Bool) :
    run0 p (c+11) ⟨3,[false,true,false,true,false] ++ L,rep [true] c⟩ =
      some ⟨3,[false,true] ++ rep [true] c ++ [false,true,true,true] ++ L,[]⟩ := by
  have h1 : run0 p 10 ⟨3,[false,true,false,true,false] ++ L,rep [true] c⟩ =
      some ⟨3,[true,false,true,true,true] ++ L,rep [true] c⟩ := by rfl
  have h2 := sweepR p 3 [true] [] [true] [true] 1 (by intro L R; rfl) c ([false,true,true,true] ++ L) []
  have h3 : run0 p 1 ⟨3,[true] ++ rep [true] c ++ [false,true,true,true] ++ L,[]⟩ =
      some ⟨3,[false,true] ++ rep [true] c ++ [false,true,true,true] ++ L,[]⟩ := by rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3
  have H := join0 (join0 h1 h2) h3
  rw [show 10+1*c+1=c+11 by omega] at H
  simpa only [List.append_assoc] using H

theorem inner0 (b : Nat) : run0 p 9 (edge 3 b) = some (edge 1 (b+3)) := by rfl

theorem innerS (k b : Nat) : run0 p (12*k+21) (edge (2*k+5) b) = some (edge (2*k+3) (b+3)) := by
  have h1 : run0 p 8 (edge (2*k+5) b) =
      some ⟨3,[false,true,false,true] ++ rep [true] (2*k) ++ [false] ++ rep [true] b,[true,true]⟩ := by rfl
  have h2 := pair_sweep k ([false] ++ rep [true] b) [true,true]
  have h3 := finish (2*k+2) (rep [true] b)
  have eqR : rep [true] (2*k) ++ [true,true] = rep [true] (2*k+2) := by
    rw [show [true,true] = [true] ++ [true] by rfl, ← List.append_assoc, rep_snoc]
    rw [List.append_assoc,rep_snoc]
    rfl
  rw [eqR] at h2
  simp only [List.append_assoc] at h1 h2 h3
  have H := join0 (join0 h1 h2) h3
  rw [show 8+10*k+(2*k+2+11)=12*k+21 by omega] at H
  simpa only [edge,rep,List.append_assoc,List.cons_append,List.nil_append] using H

theorem inner (k b : Nat) : run0 p (12*k+9) (edge (2*(k+1)+1) b) = some (edge (2*k+1) (b+3)) := by
  cases k with
  | zero => exact inner0 b
  | succ k =>
    simpa only [show 12*(k+1)+9=12*k+21 by omega,show 2*(k+1+1)+1=2*k+5 by omega,show 2*(k+1)+1=2*k+3 by omega] using innerS k b

def drainCost : Nat → Nat | 0 => 0 | k+1 => 12*k+9+drainCost k

theorem drain (k b : Nat) : run0 p (drainCost k) (edge (2*k+1) b) = some (edge 1 (b+3*k)) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    have H := join0 (inner k b) (ih (b+3))
    simpa only [drainCost,show b+3+3*k=b+3*(k+1) by omega] using H

theorem finishOdd (c : Nat) : run0 p (c+11) ⟨3,[false,true,false,true],rep [true] c⟩ = some (edge (c+1) 3) := by
  have h1 : run0 p 10 ⟨3,[false,true,false,true],rep [true] c⟩ = some ⟨3,[true,false,true,true,true],rep [true] c⟩ := by rfl
  have h2 := sweepR p 3 [true] [] [true] [true] 1 (by intro L R; rfl) c [false,true,true,true] []
  have h3 : run0 p 1 ⟨3,[true] ++ rep [true] c ++ [false,true,true,true],[]⟩ = some (edge (c+1) 3) := by
    simp only [edge,rep,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3
  have H := join0 (join0 h1 h2) h3
  rw [show 10+1*c+1=c+11 by omega] at H
  exact H

theorem finishEven (c : Nat) : run0 p (c+27) ⟨3,[false,true,false,true,true],rep [true] c⟩ = some (edge (c+3) 4) := by
  have h1 : run0 p 24 ⟨3,[false,true,false,true,true],rep [true] c⟩ = some ⟨3,[true,false,true,true,true,true],rep [true] (c+2)⟩ := by rfl
  have h2 := sweepR p 3 [true] [] [true] [true] 1 (by intro L R; rfl) (c+2) [false,true,true,true,true] []
  have h3 : run0 p 1 ⟨3,[true] ++ rep [true] (c+2) ++ [false,true,true,true,true],[]⟩ = some (edge (c+3) 4) := by
    simp only [edge,rep,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3
  have H := join0 (join0 h1 h2) h3
  rw [show 24+1*(c+2)+1=c+27 by omega] at H
  exact H

theorem outerOdd (k : Nat) : run0 p (12*k+11) (edge 1 (2*k+1)) = some (edge (2*k+1) 3) := by
  have H := pair_sweep k [] []
  have h1 : run0 p (10*k) (edge 1 (2*k+1)) = some ⟨3,[false,true,false,true],rep [true] (2*k)⟩ := by
    simpa only [edge,rep,List.append_nil,List.nil_append,List.append_assoc,List.cons_append] using H
  have J := join0 h1 (finishOdd (2*k))
  simpa only [show 10*k+(2*k+11)=12*k+11 by omega] using J

theorem outerEven (k : Nat) : run0 p (12*k+27) (edge 1 (2*k+2)) = some (edge (2*k+3) 4) := by
  have H := pair_sweep k [true] []
  have h1 : run0 p (10*k) (edge 1 (2*k+2)) = some ⟨3,[false,true,false,true,true],rep [true] (2*k)⟩ := by
    have hr := rep_snoc [true] (2*k)
    simp only [List.append_nil,List.nil_append,List.append_assoc] at H
    rw [hr] at H
    simpa only [edge,rep,List.append_assoc,List.cons_append,List.nil_append] using H
  have J := join0 h1 (finishEven (2*k))
  simpa only [show 10*k+(2*k+27)=12*k+27 by omega] using J

def next (s : Nat × Nat) : Nat × Nat :=
  let m := s.2+3*s.1
  (m/2, if m%2=1 then 3 else 4)
def cost (s : Nat × Nat) : Nat :=
  let m := s.2+3*s.1
  drainCost s.1 + 12*(m/2) + (if m%2=1 then 11 else 15)
def cfg (s : Nat × Nat) : Z0 := edge (2*s.1+1) s.2

theorem growth (k b : Nat) (hb : 3 ≤ b) : run0 p (cost (k,b)) (cfg (k,b)) = some (cfg (next (k,b))) := by
  by_cases h : (b+3*k)%2=1
  · have H := outerOdd ((b+3*k)/2)
    have eq : 2*((b+3*k)/2)+1=b+3*k := by omega
    rw [eq] at H
    have J := join0 (drain k b) H
    simp only [cost,cfg,next,h,ite_true]
    rw [show drainCost k+12*((b+3*k)/2)+11=drainCost k+(12*((b+3*k)/2)+11) by omega]
    rw [eq]
    exact J
  · have H := outerEven ((b+3*k)/2-1)
    have eq : 2*((b+3*k)/2-1)+2=b+3*k := by omega
    have eq' : 2*((b+3*k)/2-1)+3=2*((b+3*k)/2)+1 := by omega
    rw [eq,eq'] at H
    have J := join0 (drain k b) H
    simp only [cost,cfg,next,h,ite_false]
    rw [show drainCost k+12*((b+3*k)/2)+15=drainCost k+(12*((b+3*k)/2-1)+27) by omega]
    exact J

def idx : Nat → Nat × Nat | 0 => (1,4) | k+1 => next (idx k)
theorem inv (n : Nat) : 3 ≤ (idx n).2 := by
  cases n with
  | zero => decide
  | succ n => simp only [idx,next]; split <;> decide

theorem initial : run0 p 33 ⟨0,[],[]⟩ = some (cfg (idx 0)) := by decide +kernel

theorem period (n : Nat) : run0 p (cost (idx n)) (cfg (idx n)) = some (cfg (idx (n+1))) := by
  have H := growth (idx n).1 (idx n).2 (inv n)
  simpa only [idx] using H
theorem positive (n : Nat) : 0 < cost (idx n) := by
  dsimp only [cost]
  split <;> omega
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p (fun n => cfg (idx n)) 33 (fun n => cost (idx n)) initial positive period m hm
#print axioms never
end BB6.Agent23C1LBRightDefect
