import SweepPumping
import Box11BranchCore

namespace BB6.Agent48E2B4Nested
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent49Box6 BB6.Agent48Box11Branch
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem pair_ones (j : Nat) :
    rep [true,true] j = rep [true] (2*j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1)=2*j+2 by omega]
    simp only [rep,ih,List.append_assoc,List.cons_append,List.nil_append]

-- Positive-cost reachability of a recurrent family, without assuming
-- that the family index or the epoch cost follows a prescribed formula.
theorem never_of_recurrent (p : PartialMachine) (F : Nat → Z0)
    (entry s : Nat) (seed : run0 p entry ⟨0,[],[]⟩ = some (F s))
    (next : ∀ j, ∃ t j', 0 < t ∧ run0 p t (F j) = some (F j'))
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t j, k ≤ t ∧ run0 p t ⟨0,[],[]⟩ = some (F j) := by
    intro k
    induction k with
    | zero => exact ⟨entry,s,by omega,seed⟩
    | succ k ih =>
      obtain ⟨t,j,ht,hr⟩ := ih
      obtain ⟨v,j',hv,hn⟩ := next j
      exact ⟨t+v,j',by omega,join0 hr hn⟩
  intro n
  obtain ⟨t,j,ht,hr⟩ := arbitrary n
  have hz : (zrun p t start).map project = some (F j) :=
    (run_project p t start).trans hr
  cases h : zrun p t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound p m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n BB6Coverage.blank).bind (run m (t-n)) = some (embed z) at H
    cases he : run m n BB6Coverage.blank with
    | none =>
      rw [he] at H
      contradiction
    | some c => rfl

namespace Row10
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none

def O (m : Nat) : Z0 := ⟨0,[false] ++ rep [true] (m) ++ [false],[]⟩
def A (j b : Nat) : Z0 := ⟨0,[false,false,true] ++ rep [false,true] (j) ++ [false,false] ++ rep [true] (b) ++ [false],[]⟩

theorem seed : run0 table 10 ⟨0,[],[]⟩ = some (O 4) := by rfl

theorem prepare (m : Nat) : run0 table 7 (O (m+1)) = some (A 0 m) := by rfl

theorem inner (j b : Nat) : run0 table (4*j+19) (A j (b+3)) =
    some (A (j+3) b) := by
  have h0 : run0 table 2 (A j (b+3)) =
      some ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,true,true,true] ++ rep [true] (b) ++ [false],[true]⟩ := by
    simp only [A,rep,List.append_assoc,List.cons_append] <;> rfl
  have h1 : run0 table (2*j) ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,true,true,true] ++ rep [true] (b) ++ [false],[true]⟩ =
      some ⟨2,[true,false,true,false,false,true,true,true] ++ rep [true] (b) ++ [false],rep [true,false] (j) ++ [true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepL table 2 [true,false,true] [] [false,true] [true,false] 2
        (by intro L R; rfl) j ([false,false,true,true,true] ++ rep [true] (b) ++ [false]) [true])
  have h2 : run0 table 8 ⟨2,[true,false,true,false,false,true,true,true] ++ rep [true] (b) ++ [false],rep [true,false] (j) ++ [true]⟩ =
      some ⟨4,[false,false] ++ rep [true] (b) ++ [false],[true,false,true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ := by rfl
  have h3 : run0 table (2*j) ⟨4,[false,false] ++ rep [true] (b) ++ [false],[true,false,true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ =
      some ⟨4,[false] ++ rep [true,false] (j) ++ [false] ++ rep [true] (b) ++ [false],[true,false,true,false,true,false,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepR table 4 [false] [true,false,true,false,true,false] [true,false] [true,false] 2
        (by intro L R; rfl) j ([false] ++ rep [true] (b) ++ [false]) [true])
  have h4 : run0 table 9 ⟨4,[false] ++ rep [true,false] (j) ++ [false] ++ rep [true] (b) ++ [false],[true,false,true,false,true,false,true]⟩ =
      some ⟨0,[false,false,true,false,true,false,true,false,true,false] ++ rep [true,false] (j) ++ [false] ++ rep [true] (b) ++ [false],[]⟩ := by rfl
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  have he : (⟨0,[false,false,true,false,true,false,true,false,true,false] ++ rep [true,false] (j) ++ [false] ++ rep [true] (b) ++ [false],[]⟩ : Z0) = A (j+3) b := by
    have hr : false :: rep [true,false] j = rep [false,true] j ++ [false] := by
      simpa only [List.cons_append,List.nil_append] using (rotate false [true] j)
    unfold A
    simp only [rep,List.append_assoc,List.cons_append,List.nil_append]
    rw [show false :: (rep [true,false] j ++ (false :: (rep [true] b ++ [false]))) =
      (false :: rep [true,false] j) ++ (false :: (rep [true] b ++ [false])) by rfl,hr] <;> simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [he] at H
  rwa [show 2+2*j+8+2*j+9=4*j+19 by omega] at H

theorem zero (j : Nat) : run0 table (4*j+14) (A j 0) =
    some (O (2*j+6)) := by
  have h0 : run0 table 2 (A j 0) =
      some ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,false],[true]⟩ := by
    simp only [A,rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  have h1 : run0 table (2*j) ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,false],[true]⟩ =
      some ⟨2,[true,false,true,false,false,false],rep [true,false] (j) ++ [true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepL table 2 [true,false,true] [] [false,true] [true,false] 2
        (by intro L R; rfl) j [false,false,false] [true])
  have h2 : run0 table 6 ⟨2,[true,false,true,false,false,false],rep [true,false] (j) ++ [true]⟩ =
      some ⟨0,[false,false],[true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ := by rfl
  have h3 : run0 table (2*j) ⟨0,[false,false],[true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ =
      some ⟨0,[false] ++ rep [true,true] (j) ++ [false],[true,false,true,false,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepR table 0 [false] [true,false,true,false] [true,false] [true,true] 2
        (by intro L R; rfl) j [false] [true])
  have h4 : run0 table 6 ⟨0,[false] ++ rep [true,true] (j) ++ [false],[true,false,true,false,true]⟩ =
      some ⟨0,[false,true,true,true,true,true,true] ++ rep [true,true] (j) ++ [false],[]⟩ := by rfl
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  have he : (⟨0,[false,true,true,true,true,true,true] ++ rep [true,true] (j) ++ [false],[]⟩ : Z0) = O (2*j+6) := by
    unfold O
    rw [pair_ones]
    simp only [rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  rw [he] at H
  rwa [show 2+2*j+6+2*j+6=4*j+14 by omega] at H

theorem two (j : Nat) : run0 table (4*j+22) (A j 2) =
    some (O (2*j+10)) := by
  have h0 : run0 table 2 (A j 2) =
      some ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,true,true,false],[true]⟩ := by
    simp only [A,rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  have h1 : run0 table (2*j) ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,true,true,false],[true]⟩ =
      some ⟨2,[true,false,true,false,false,true,true,false],rep [true,false] (j) ++ [true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepL table 2 [true,false,true] [] [false,true] [true,false] 2
        (by intro L R; rfl) j [false,false,true,true,false] [true])
  have h2 : run0 table 10 ⟨2,[true,false,true,false,false,true,true,false],rep [true,false] (j) ++ [true]⟩ =
      some ⟨0,[false,false],[true,false,true,false,true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ := by rfl
  have h3 : run0 table (2*j) ⟨0,[false,false],[true,false,true,false,true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ =
      some ⟨0,[false] ++ rep [true,true] (j) ++ [false],[true,false,true,false,true,false,true,false,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepR table 0 [false] [true,false,true,false,true,false,true,false] [true,false] [true,true] 2
        (by intro L R; rfl) j [false] [true])
  have h4 : run0 table 10 ⟨0,[false] ++ rep [true,true] (j) ++ [false],[true,false,true,false,true,false,true,false,true]⟩ =
      some ⟨0,[false,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true] (j) ++ [false],[]⟩ := by rfl
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  have he : (⟨0,[false,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true] (j) ++ [false],[]⟩ : Z0) = O (2*j+10) := by
    unfold O
    rw [pair_ones]
    simp only [rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  rw [he] at H
  rwa [show 2+2*j+10+2*j+10=4*j+22 by omega] at H

theorem drain0 (n j : Nat) :
    ∃ t, run0 table t (A j (3*n)) = some (O (2*j+6*n+6)) := by
  induction n generalizing j with
  | zero => exact ⟨4*j+14,by simpa using zero j⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (j+3)
    have h := join0 (inner j (3*n)) ht
    refine ⟨4*j+19+t,?_⟩
    rw [show 3*(n+1)=3*n+3 by omega]
    rw [show 2*j+6*(n+1)+6=2*(j+3)+6*n+6 by omega]
    exact h

theorem drain2 (n j : Nat) :
    ∃ t, run0 table t (A j (3*n+2)) = some (O (2*j+6*n+10)) := by
  induction n generalizing j with
  | zero => exact ⟨4*j+22,by simpa using two j⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (j+3)
    have h := join0 (inner j (3*n+2)) ht
    refine ⟨4*j+19+t,?_⟩
    rw [show 3*(n+1)+2=3*n+2+3 by omega]
    rw [show 2*j+6*(n+1)+10=2*(j+3)+6*n+10 by omega]
    exact h

theorem epoch0 (n : Nat) :
    ∃ t, 0 < t ∧ run0 table t (O (3*n+1)) = some (O (6*n+6)) := by
  obtain ⟨t,ht⟩ := drain0 n 0
  exact ⟨7+t,by omega,by simpa using join0 (prepare (3*n)) ht⟩

theorem epoch2 (n : Nat) :
    ∃ t, 0 < t ∧ run0 table t (O (3*n+3)) = some (O (6*n+10)) := by
  obtain ⟨t,ht⟩ := drain2 n 0
  exact ⟨7+t,by omega,by simpa using join0 (prepare (3*n+2)) ht⟩

theorem next (n : Nat) :
    ∃ t n', 0 < t ∧ run0 table t (O (3*n+1)) = some (O (3*n'+1)) := by
  obtain ⟨t,ht,h0⟩ := epoch0 n
  obtain ⟨s,hs,h1⟩ := epoch2 (2*n+1)
  rw [show 6*n+6=3*(2*n+1)+3 by omega] at h0
  refine ⟨t+s,4*n+5,by omega,?_⟩
  rw [show 3*(4*n+5)+1=6*(2*n+1)+10 by omega]
  exact join0 h0 h1

theorem table_eq : table = fromCodes #[8,20,11,4,17,13,11,18,2,23,25,13] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl

theorem never (m : Machine) (hm : compatible (fromCodes #[8,20,11,4,17,13,11,18,2,23,25,13]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_recurrent table (fun n => O (3*n+1)) 10 1 seed next m hm

#print axioms inner
#print axioms never
end Row10

namespace Row11
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨true,true,3⟩)
  | _,_ => none

def O (m : Nat) : Z0 := ⟨0,[false] ++ rep [true] (m) ++ [false],[]⟩
def A (j b : Nat) : Z0 := ⟨0,[false,false,true] ++ rep [false,true] (j) ++ [false,false] ++ rep [true] (b) ++ [false],[]⟩

theorem seed : run0 table 10 ⟨0,[],[]⟩ = some (O 4) := by rfl

theorem prepare (m : Nat) : run0 table 7 (O (m+1)) = some (A 0 m) := by rfl

theorem inner (j b : Nat) : run0 table (4*j+21) (A j (b+3)) =
    some (A (j+3) b) := by
  have h0 : run0 table 2 (A j (b+3)) =
      some ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,true,true,true] ++ rep [true] (b) ++ [false],[true]⟩ := by
    simp only [A,rep,List.append_assoc,List.cons_append] <;> rfl
  have h1 : run0 table (2*j) ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,true,true,true] ++ rep [true] (b) ++ [false],[true]⟩ =
      some ⟨2,[true,false,true,false,false,true,true,true] ++ rep [true] (b) ++ [false],rep [true,false] (j) ++ [true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepL table 2 [true,false,true] [] [false,true] [true,false] 2
        (by intro L R; rfl) j ([false,false,true,true,true] ++ rep [true] (b) ++ [false]) [true])
  have h2 : run0 table 10 ⟨2,[true,false,true,false,false,true,true,true] ++ rep [true] (b) ++ [false],rep [true,false] (j) ++ [true]⟩ =
      some ⟨4,[false,false] ++ rep [true] (b) ++ [false],[true,false,true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ := by rfl
  have h3 : run0 table (2*j) ⟨4,[false,false] ++ rep [true] (b) ++ [false],[true,false,true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ =
      some ⟨4,[false] ++ rep [true,false] (j) ++ [false] ++ rep [true] (b) ++ [false],[true,false,true,false,true,false,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepR table 4 [false] [true,false,true,false,true,false] [true,false] [true,false] 2
        (by intro L R; rfl) j ([false] ++ rep [true] (b) ++ [false]) [true])
  have h4 : run0 table 9 ⟨4,[false] ++ rep [true,false] (j) ++ [false] ++ rep [true] (b) ++ [false],[true,false,true,false,true,false,true]⟩ =
      some ⟨0,[false,false,true,false,true,false,true,false,true,false] ++ rep [true,false] (j) ++ [false] ++ rep [true] (b) ++ [false],[]⟩ := by rfl
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  have he : (⟨0,[false,false,true,false,true,false,true,false,true,false] ++ rep [true,false] (j) ++ [false] ++ rep [true] (b) ++ [false],[]⟩ : Z0) = A (j+3) b := by
    have hr : false :: rep [true,false] j = rep [false,true] j ++ [false] := by
      simpa only [List.cons_append,List.nil_append] using (rotate false [true] j)
    unfold A
    simp only [rep,List.append_assoc,List.cons_append,List.nil_append]
    rw [show false :: (rep [true,false] j ++ (false :: (rep [true] b ++ [false]))) =
      (false :: rep [true,false] j) ++ (false :: (rep [true] b ++ [false])) by rfl,hr] <;> simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [he] at H
  rwa [show 2+2*j+10+2*j+9=4*j+21 by omega] at H

theorem zero (j : Nat) : run0 table (4*j+14) (A j 0) =
    some (O (2*j+6)) := by
  have h0 : run0 table 2 (A j 0) =
      some ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,false],[true]⟩ := by
    simp only [A,rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  have h1 : run0 table (2*j) ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,false],[true]⟩ =
      some ⟨2,[true,false,true,false,false,false],rep [true,false] (j) ++ [true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepL table 2 [true,false,true] [] [false,true] [true,false] 2
        (by intro L R; rfl) j [false,false,false] [true])
  have h2 : run0 table 6 ⟨2,[true,false,true,false,false,false],rep [true,false] (j) ++ [true]⟩ =
      some ⟨0,[false,false],[true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ := by rfl
  have h3 : run0 table (2*j) ⟨0,[false,false],[true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ =
      some ⟨0,[false] ++ rep [true,true] (j) ++ [false],[true,false,true,false,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepR table 0 [false] [true,false,true,false] [true,false] [true,true] 2
        (by intro L R; rfl) j [false] [true])
  have h4 : run0 table 6 ⟨0,[false] ++ rep [true,true] (j) ++ [false],[true,false,true,false,true]⟩ =
      some ⟨0,[false,true,true,true,true,true,true] ++ rep [true,true] (j) ++ [false],[]⟩ := by rfl
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  have he : (⟨0,[false,true,true,true,true,true,true] ++ rep [true,true] (j) ++ [false],[]⟩ : Z0) = O (2*j+6) := by
    unfold O
    rw [pair_ones]
    simp only [rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  rw [he] at H
  rwa [show 2+2*j+6+2*j+6=4*j+14 by omega] at H

theorem two (j : Nat) : run0 table (4*j+24) (A j 2) =
    some (O (2*j+10)) := by
  have h0 : run0 table 2 (A j 2) =
      some ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,true,true,false],[true]⟩ := by
    simp only [A,rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  have h1 : run0 table (2*j) ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,true,true,false],[true]⟩ =
      some ⟨2,[true,false,true,false,false,true,true,false],rep [true,false] (j) ++ [true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepL table 2 [true,false,true] [] [false,true] [true,false] 2
        (by intro L R; rfl) j [false,false,true,true,false] [true])
  have h2 : run0 table 12 ⟨2,[true,false,true,false,false,true,true,false],rep [true,false] (j) ++ [true]⟩ =
      some ⟨0,[false,false],[true,false,true,false,true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ := by rfl
  have h3 : run0 table (2*j) ⟨0,[false,false],[true,false,true,false,true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ =
      some ⟨0,[false] ++ rep [true,true] (j) ++ [false],[true,false,true,false,true,false,true,false,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepR table 0 [false] [true,false,true,false,true,false,true,false] [true,false] [true,true] 2
        (by intro L R; rfl) j [false] [true])
  have h4 : run0 table 10 ⟨0,[false] ++ rep [true,true] (j) ++ [false],[true,false,true,false,true,false,true,false,true]⟩ =
      some ⟨0,[false,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true] (j) ++ [false],[]⟩ := by rfl
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  have he : (⟨0,[false,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true] (j) ++ [false],[]⟩ : Z0) = O (2*j+10) := by
    unfold O
    rw [pair_ones]
    simp only [rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  rw [he] at H
  rwa [show 2+2*j+12+2*j+10=4*j+24 by omega] at H

theorem drain0 (n j : Nat) :
    ∃ t, run0 table t (A j (3*n)) = some (O (2*j+6*n+6)) := by
  induction n generalizing j with
  | zero => exact ⟨4*j+14,by simpa using zero j⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (j+3)
    have h := join0 (inner j (3*n)) ht
    refine ⟨4*j+21+t,?_⟩
    rw [show 3*(n+1)=3*n+3 by omega]
    rw [show 2*j+6*(n+1)+6=2*(j+3)+6*n+6 by omega]
    exact h

theorem drain2 (n j : Nat) :
    ∃ t, run0 table t (A j (3*n+2)) = some (O (2*j+6*n+10)) := by
  induction n generalizing j with
  | zero => exact ⟨4*j+24,by simpa using two j⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (j+3)
    have h := join0 (inner j (3*n+2)) ht
    refine ⟨4*j+21+t,?_⟩
    rw [show 3*(n+1)+2=3*n+2+3 by omega]
    rw [show 2*j+6*(n+1)+10=2*(j+3)+6*n+10 by omega]
    exact h

theorem epoch0 (n : Nat) :
    ∃ t, 0 < t ∧ run0 table t (O (3*n+1)) = some (O (6*n+6)) := by
  obtain ⟨t,ht⟩ := drain0 n 0
  exact ⟨7+t,by omega,by simpa using join0 (prepare (3*n)) ht⟩

theorem epoch2 (n : Nat) :
    ∃ t, 0 < t ∧ run0 table t (O (3*n+3)) = some (O (6*n+10)) := by
  obtain ⟨t,ht⟩ := drain2 n 0
  exact ⟨7+t,by omega,by simpa using join0 (prepare (3*n+2)) ht⟩

theorem next (n : Nat) :
    ∃ t n', 0 < t ∧ run0 table t (O (3*n+1)) = some (O (3*n'+1)) := by
  obtain ⟨t,ht,h0⟩ := epoch0 n
  obtain ⟨s,hs,h1⟩ := epoch2 (2*n+1)
  rw [show 6*n+6=3*(2*n+1)+3 by omega] at h0
  refine ⟨t+s,4*n+5,by omega,?_⟩
  rw [show 3*(4*n+5)+1=6*(2*n+1)+10 by omega]
  exact join0 h0 h1

theorem table_eq : table = fromCodes #[8,20,11,4,17,13,11,18,2,21,25,16] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl

theorem never (m : Machine) (hm : compatible (fromCodes #[8,20,11,4,17,13,11,18,2,21,25,16]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_recurrent table (fun n => O (3*n+1)) 10 1 seed next m hm

#print axioms inner
#print axioms never
end Row11

namespace Row12
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none

def O (m : Nat) : Z0 := ⟨0,[false] ++ rep [true] (m) ++ [false],[]⟩
def A (j b : Nat) : Z0 := ⟨0,[false,false,true] ++ rep [false,true] (j) ++ [false,false] ++ rep [true] (b) ++ [false],[]⟩

theorem seed : run0 table 10 ⟨0,[],[]⟩ = some (O 4) := by rfl

theorem prepare (m : Nat) : run0 table 7 (O (m+1)) = some (A 0 m) := by rfl

theorem inner (j b : Nat) : run0 table (4*j+21) (A j (b+3)) =
    some (A (j+3) b) := by
  have h0 : run0 table 2 (A j (b+3)) =
      some ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,true,true,true] ++ rep [true] (b) ++ [false],[true]⟩ := by
    simp only [A,rep,List.append_assoc,List.cons_append] <;> rfl
  have h1 : run0 table (2*j) ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,true,true,true] ++ rep [true] (b) ++ [false],[true]⟩ =
      some ⟨2,[true,false,true,false,false,true,true,true] ++ rep [true] (b) ++ [false],rep [true,false] (j) ++ [true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepL table 2 [true,false,true] [] [false,true] [true,false] 2
        (by intro L R; rfl) j ([false,false,true,true,true] ++ rep [true] (b) ++ [false]) [true])
  have h2 : run0 table 10 ⟨2,[true,false,true,false,false,true,true,true] ++ rep [true] (b) ++ [false],rep [true,false] (j) ++ [true]⟩ =
      some ⟨4,[false,false] ++ rep [true] (b) ++ [false],[true,false,true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ := by rfl
  have h3 : run0 table (2*j) ⟨4,[false,false] ++ rep [true] (b) ++ [false],[true,false,true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ =
      some ⟨4,[false] ++ rep [true,false] (j) ++ [false] ++ rep [true] (b) ++ [false],[true,false,true,false,true,false,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepR table 4 [false] [true,false,true,false,true,false] [true,false] [true,false] 2
        (by intro L R; rfl) j ([false] ++ rep [true] (b) ++ [false]) [true])
  have h4 : run0 table 9 ⟨4,[false] ++ rep [true,false] (j) ++ [false] ++ rep [true] (b) ++ [false],[true,false,true,false,true,false,true]⟩ =
      some ⟨0,[false,false,true,false,true,false,true,false,true,false] ++ rep [true,false] (j) ++ [false] ++ rep [true] (b) ++ [false],[]⟩ := by rfl
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  have he : (⟨0,[false,false,true,false,true,false,true,false,true,false] ++ rep [true,false] (j) ++ [false] ++ rep [true] (b) ++ [false],[]⟩ : Z0) = A (j+3) b := by
    have hr : false :: rep [true,false] j = rep [false,true] j ++ [false] := by
      simpa only [List.cons_append,List.nil_append] using (rotate false [true] j)
    unfold A
    simp only [rep,List.append_assoc,List.cons_append,List.nil_append]
    rw [show false :: (rep [true,false] j ++ (false :: (rep [true] b ++ [false]))) =
      (false :: rep [true,false] j) ++ (false :: (rep [true] b ++ [false])) by rfl,hr] <;> simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [he] at H
  rwa [show 2+2*j+10+2*j+9=4*j+21 by omega] at H

theorem zero (j : Nat) : run0 table (4*j+14) (A j 0) =
    some (O (2*j+6)) := by
  have h0 : run0 table 2 (A j 0) =
      some ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,false],[true]⟩ := by
    simp only [A,rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  have h1 : run0 table (2*j) ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,false],[true]⟩ =
      some ⟨2,[true,false,true,false,false,false],rep [true,false] (j) ++ [true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepL table 2 [true,false,true] [] [false,true] [true,false] 2
        (by intro L R; rfl) j [false,false,false] [true])
  have h2 : run0 table 6 ⟨2,[true,false,true,false,false,false],rep [true,false] (j) ++ [true]⟩ =
      some ⟨0,[false,false],[true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ := by rfl
  have h3 : run0 table (2*j) ⟨0,[false,false],[true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ =
      some ⟨0,[false] ++ rep [true,true] (j) ++ [false],[true,false,true,false,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepR table 0 [false] [true,false,true,false] [true,false] [true,true] 2
        (by intro L R; rfl) j [false] [true])
  have h4 : run0 table 6 ⟨0,[false] ++ rep [true,true] (j) ++ [false],[true,false,true,false,true]⟩ =
      some ⟨0,[false,true,true,true,true,true,true] ++ rep [true,true] (j) ++ [false],[]⟩ := by rfl
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  have he : (⟨0,[false,true,true,true,true,true,true] ++ rep [true,true] (j) ++ [false],[]⟩ : Z0) = O (2*j+6) := by
    unfold O
    rw [pair_ones]
    simp only [rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  rw [he] at H
  rwa [show 2+2*j+6+2*j+6=4*j+14 by omega] at H

theorem two (j : Nat) : run0 table (4*j+24) (A j 2) =
    some (O (2*j+10)) := by
  have h0 : run0 table 2 (A j 2) =
      some ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,true,true,false],[true]⟩ := by
    simp only [A,rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  have h1 : run0 table (2*j) ⟨2,[true,false,true] ++ rep [false,true] (j) ++ [false,false,true,true,false],[true]⟩ =
      some ⟨2,[true,false,true,false,false,true,true,false],rep [true,false] (j) ++ [true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepL table 2 [true,false,true] [] [false,true] [true,false] 2
        (by intro L R; rfl) j [false,false,true,true,false] [true])
  have h2 : run0 table 12 ⟨2,[true,false,true,false,false,true,true,false],rep [true,false] (j) ++ [true]⟩ =
      some ⟨0,[false,false],[true,false,true,false,true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ := by rfl
  have h3 : run0 table (2*j) ⟨0,[false,false],[true,false,true,false,true,false,true,false] ++ rep [true,false] (j) ++ [true]⟩ =
      some ⟨0,[false] ++ rep [true,true] (j) ++ [false],[true,false,true,false,true,false,true,false,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      (sweepR table 0 [false] [true,false,true,false,true,false,true,false] [true,false] [true,true] 2
        (by intro L R; rfl) j [false] [true])
  have h4 : run0 table 10 ⟨0,[false] ++ rep [true,true] (j) ++ [false],[true,false,true,false,true,false,true,false,true]⟩ =
      some ⟨0,[false,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true] (j) ++ [false],[]⟩ := by rfl
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  have he : (⟨0,[false,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true] (j) ++ [false],[]⟩ : Z0) = O (2*j+10) := by
    unfold O
    rw [pair_ones]
    simp only [rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  rw [he] at H
  rwa [show 2+2*j+12+2*j+10=4*j+24 by omega] at H

theorem drain0 (n j : Nat) :
    ∃ t, run0 table t (A j (3*n)) = some (O (2*j+6*n+6)) := by
  induction n generalizing j with
  | zero => exact ⟨4*j+14,by simpa using zero j⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (j+3)
    have h := join0 (inner j (3*n)) ht
    refine ⟨4*j+21+t,?_⟩
    rw [show 3*(n+1)=3*n+3 by omega]
    rw [show 2*j+6*(n+1)+6=2*(j+3)+6*n+6 by omega]
    exact h

theorem drain2 (n j : Nat) :
    ∃ t, run0 table t (A j (3*n+2)) = some (O (2*j+6*n+10)) := by
  induction n generalizing j with
  | zero => exact ⟨4*j+24,by simpa using two j⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (j+3)
    have h := join0 (inner j (3*n+2)) ht
    refine ⟨4*j+21+t,?_⟩
    rw [show 3*(n+1)+2=3*n+2+3 by omega]
    rw [show 2*j+6*(n+1)+10=2*(j+3)+6*n+10 by omega]
    exact h

theorem epoch0 (n : Nat) :
    ∃ t, 0 < t ∧ run0 table t (O (3*n+1)) = some (O (6*n+6)) := by
  obtain ⟨t,ht⟩ := drain0 n 0
  exact ⟨7+t,by omega,by simpa using join0 (prepare (3*n)) ht⟩

theorem epoch2 (n : Nat) :
    ∃ t, 0 < t ∧ run0 table t (O (3*n+3)) = some (O (6*n+10)) := by
  obtain ⟨t,ht⟩ := drain2 n 0
  exact ⟨7+t,by omega,by simpa using join0 (prepare (3*n+2)) ht⟩

theorem next (n : Nat) :
    ∃ t n', 0 < t ∧ run0 table t (O (3*n+1)) = some (O (3*n'+1)) := by
  obtain ⟨t,ht,h0⟩ := epoch0 n
  obtain ⟨s,hs,h1⟩ := epoch2 (2*n+1)
  rw [show 6*n+6=3*(2*n+1)+3 by omega] at h0
  refine ⟨t+s,4*n+5,by omega,?_⟩
  rw [show 3*(4*n+5)+1=6*(2*n+1)+10 by omega]
  exact join0 h0 h1

theorem table_eq : table = fromCodes #[8,20,11,4,17,13,11,18,2,21,25,8] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl

theorem never (m : Machine) (hm : compatible (fromCodes #[8,20,11,4,17,13,11,18,2,21,25,8]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_recurrent table (fun n => O (3*n+1)) 10 1 seed next m hm

#print axioms inner
#print axioms never
end Row12

def bank : List NeverRow := [
  ⟨fromCodes #[8,20,11,4,17,13,11,18,2,23,25,13],Row10.never⟩,
  ⟨fromCodes #[8,20,11,4,17,13,11,18,2,21,25,16],Row11.never⟩,
  ⟨fromCodes #[8,20,11,4,17,13,11,18,2,21,25,8],Row12.never⟩]
#print axioms never_of_recurrent
end BB6.Agent48E2B4Nested
