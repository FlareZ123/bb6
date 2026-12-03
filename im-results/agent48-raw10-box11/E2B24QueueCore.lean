import SweepPumping
import Box11BranchCore

namespace BB6.Agent48E2B24Queue
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent49Box6 BB6.Agent48Box11Branch
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def table (alt : Bool) : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,true,1⟩)
  | 5,true => some (some ⟨false,true,if alt then 2 else 0⟩)
  | _,_ => none

def extra (alt : Bool) : Nat := if alt then 2 else 0
abbrev X : List Bool := [false,true]
abbrev Y : List Bool := [true,false]
def A (l r : List Bool) : Z0 := ⟨0,l,r⟩
def C (l r : List Bool) : Z0 := ⟨2,l,r⟩
def B (l r : List Bool) : Z0 := ⟨1,l,r⟩
def F (l r : List Bool) : Z0 := ⟨5,l,r⟩

theorem rot1 (n : Nat) (L : List Bool) :
    [true] ++ rep X n ++ L = rep Y n ++ [true] ++ L := by
  simpa only [X,Y,List.append_assoc,List.cons_append,List.nil_append] using
    congrArg (fun w : List Bool => w ++ L) (rotate true [false] n)

theorem rot0 (n : Nat) (L : List Bool) :
    [false] ++ rep Y n ++ L = rep X n ++ [false] ++ L := by
  simpa only [X,Y,List.append_assoc,List.cons_append,List.nil_append] using
    congrArg (fun w : List Bool => w ++ L) (rotate false [true] n)

theorem rot0end (n : Nat) (L : List Bool) :
    [false] ++ rep Y n ++ [true] ++ L = rep X (n+1) ++ L := by
  rw [rot0]
  have h := rep_snoc X n
  simpa only [rep,X,List.append_assoc,List.cons_append,List.nil_append] using congrArg (fun w : List Bool => w ++ L) h

theorem c_sweep (alt : Bool) (n : Nat) (L R : List Bool) :
    run0 (table alt) (2*n) (C (rep Y n ++ L) R) = some (C L (rep Y n ++ R)) := by
  simpa only [C,List.nil_append,List.append_assoc] using
    (sweepL (table alt) 2 [] [] Y Y 2 (by intro L R; cases alt <;> rfl) n L R)

theorem b_sweep (alt : Bool) (n : Nat) (L R : List Bool) :
    run0 (table alt) (2*n) (B ([true] ++ L) (rep X n ++ R)) =
      some (B ([true] ++ rep X n ++ L) R) := by
  simpa only [B,List.nil_append,List.append_assoc] using
    (sweepR (table alt) 1 [true] [] X X 2 (by intro L R; cases alt <;> rfl) n L R)

theorem f_sweep (alt : Bool) (n : Nat) (L R : List Bool) :
    run0 (table alt) (4*n) (F (rep X n ++ L) ([false,false] ++ R)) =
      some (F L ([false,false] ++ rep Y n ++ R)) := by
  simpa only [F,List.nil_append,List.append_assoc] using
    (sweepL (table alt) 5 [] [false,false] X Y 4 (by intro L R; cases alt <;> rfl) n L R)

theorem finishF (alt : Bool) (L R : List Bool) :
    run0 (table alt) (1+extra alt) (F ([true] ++ L) ([false,false] ++ R)) =
      some (A ([false,false] ++ L) ([false] ++ R)) := by
  cases alt <;> rfl

theorem pushCore (alt : Bool) (k : Nat) (L R : List Bool) :
    run0 (table alt) (2*k+2) (C ([true] ++ rep X k ++ [true] ++ L) ([true] ++ R)) =
      some (A L (rep Y (k+1) ++ [true] ++ R)) := by
  have h := c_sweep alt k ([true,true] ++ L) ([true] ++ R)
  have he : [true] ++ rep X k ++ [true] ++ L = rep Y k ++ ([true,true] ++ L) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using rot1 k ([true] ++ L)
  rw [← he] at h
  have h2 : run0 (table alt) 2 (C ([true,true] ++ L) (rep Y k ++ ([true] ++ R))) =
      some (A L (rep Y (k+1) ++ [true] ++ R)) := by
    cases alt <;> simp only [rep,Y,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  exact join0 h h2

theorem push (alt : Bool) (k : Nat) (L R : List Bool) :
    run0 (table alt) (2*k+4) (A ([false] ++ rep X k ++ [true] ++ L) ([false] ++ R)) =
      some (A L (rep Y (k+1) ++ [true] ++ R)) := by
  have h : run0 (table alt) 2 (A ([false] ++ rep X k ++ [true] ++ L) ([false] ++ R)) =
      some (C ([true] ++ rep X k ++ [true] ++ L) ([true] ++ R)) := by cases alt <;> rfl
  have H := join0 h (pushCore alt k L R)
  rwa [show 2+(2*k+2)=2*k+4 by omega] at H

theorem pushBlank (alt : Bool) (k : Nat) (L : List Bool) :
    run0 (table alt) (2*k+4) (A ([false] ++ rep X k ++ [true] ++ L) []) =
      some (A L (rep Y (k+1) ++ [true])) := by
  have h : run0 (table alt) 2 (A ([false] ++ rep X k ++ [true] ++ L) []) =
      some (C ([true] ++ rep X k ++ [true] ++ L) [true]) := by cases alt <;> rfl
  have h' := pushCore alt k L []
  simp only [List.append_nil] at h'
  have H := join0 h h'
  rwa [show 2+(2*k+2)=2*k+4 by omega] at H

theorem prepB (alt : Bool) (u : Nat) (L T : List Bool) :
    run0 (table alt) (1+2*u) (A ([false] ++ L) (rep Y u ++ [true] ++ T)) =
      some (B ([true] ++ rep X u ++ [true] ++ L) T) := by
  have h : run0 (table alt) 1 (A ([false] ++ L) ([true] ++ rep X u ++ T)) =
      some (B ([true,true] ++ L) (rep X u ++ T)) := by cases alt <;> rfl
  rw [rot1] at h
  have h2 := b_sweep alt u ([true] ++ L) T
  have hh : B ([true,true] ++ L) (rep X u ++ T) = B ([true] ++ ([true] ++ L)) (rep X u ++ T) := rfl
  rw [hh] at h
  have H := join0 h h2
  simpa only [List.append_assoc] using H

theorem pop (alt : Bool) (u : Nat) (L R : List Bool) :
    run0 (table alt) (2*u+3+extra alt)
      (A ([false] ++ L) (rep Y u ++ [true,true,false] ++ R)) =
      some (A ([false] ++ rep X (u+1) ++ [true] ++ L) R) := by
  have h := prepB alt u L ([true,false] ++ R)
  have h2 : run0 (table alt) (2+extra alt)
      (B ([true] ++ rep X u ++ [true] ++ L) ([true,false] ++ R)) =
      some (A ([false,false,true] ++ rep X u ++ [true] ++ L) R) := by cases alt <;> rfl
  have H := join0 h h2
  rw [show 1+2*u+(2+extra alt)=2*u+3+extra alt by omega] at H
  simpa only [rep,X,List.append_assoc,List.cons_append,List.nil_append] using H

theorem popBlank (alt : Bool) (u : Nat) (L : List Bool) :
    run0 (table alt) (2*u+3+extra alt)
      (A ([false] ++ L) (rep Y u ++ [true,true])) =
      some (A ([false] ++ rep X (u+1) ++ [true] ++ L) []) := by
  have h := prepB alt u L [true]
  have h2 : run0 (table alt) (2+extra alt)
      (B ([true] ++ rep X u ++ [true] ++ L) [true]) =
      some (A ([false,false,true] ++ rep X u ++ [true] ++ L) []) := by cases alt <;> rfl
  have H := join0 h h2
  rw [show 1+2*u+(2+extra alt)=2*u+3+extra alt by omega] at H
  simpa only [rep,X,List.append_assoc,List.cons_append,List.nil_append] using H

theorem bounce (alt : Bool) (u : Nat) (L : List Bool) :
    run0 (table alt) (6*u+7+extra alt) (A ([false] ++ L) (rep Y u ++ [true])) =
      some (A ([false,false] ++ L) (rep X (u+1))) := by
  have h := prepB alt u L []
  simp only [List.append_nil] at h
  have h2 : run0 (table alt) 5 (B ([true] ++ rep X u ++ [true] ++ L) []) =
      some (F (rep X u ++ [true] ++ L) [false,false,true]) := by cases alt <;> rfl
  have h3 := f_sweep alt u ([true] ++ L) [true]
  have h4 := finishF alt L (rep Y u ++ [true])
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h h2 h3 h4
  have H := join0 (join0 (join0 h h2) h3) h4
  rw [show 1+2*u+5+4*u+(1+extra alt)=6*u+7+extra alt by omega] at H
  have hr : [false] ++ rep Y u ++ [true] = rep X (u+1) := by
    simpa only [List.append_nil] using rot0end u []
  have he : false :: (rep Y u ++ [true]) = rep X (u+1) := hr
  rw [he] at H
  exact H

theorem skip (alt : Bool) (k : Nat) (L R : List Bool) :
    run0 (table alt) (4*(k+1)+3+extra alt)
      (A ([false,false] ++ rep X (k+1) ++ [true] ++ L) ([false] ++ R)) =
      some (A ([false,false] ++ L) (rep X (k+2) ++ R)) := by
  have h : run0 (table alt) 6
      (A ([false,false] ++ rep X (k+1) ++ [true] ++ L) ([false] ++ R)) =
      some (F (rep X k ++ [true] ++ L) ([false,false,true,false,true] ++ R)) := by
    cases alt <;> rfl
  have h2 := f_sweep alt k ([true] ++ L) ([true,false,true] ++ R)
  have h2' : run0 (table alt) (4*k)
      (F (rep X k ++ [true] ++ L) ([false,false,true,false,true] ++ R)) =
      some (F ([true] ++ L) ([false,false] ++ rep Y (k+1) ++ [true] ++ R)) := by
    have hr : rep Y k ++ [true,false,true] ++ R = rep Y (k+1) ++ [true] ++ R := by
      simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using
        congrArg (fun w : List Bool => w ++ [true] ++ R) (rep_snoc Y k)
    have he : [false,false] ++ rep Y k ++ ([true,false,true] ++ R) = [false,false] ++ rep Y (k+1) ++ [true] ++ R := by
      simpa only [List.append_assoc] using congrArg (fun w : List Bool => [false,false] ++ w) hr
    rw [he] at h2
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2
  have h3 := finishF alt L (rep Y (k+1) ++ [true] ++ R)
  have H := join0 (join0 h h2') h3
  rw [show 6+4*k+(1+extra alt)=4*(k+1)+3+extra alt by omega] at H
  have hr : [false] ++ (rep Y (k+1) ++ [true] ++ R) = rep X (k+2) ++ R := by
    simpa only [List.append_assoc] using rot0end (k+1) R
  rw [hr] at H
  exact H

theorem turn (alt : Bool) (R : List Bool) :
    run0 (table alt) 6 (A [false,false] (X ++ R)) =
      some (A [false,false] ([true,false,true,true] ++ R)) := by cases alt <;> rfl

theorem table_eq (alt : Bool) : table alt =
    fromCodes #[8,25,11,24,17,13,11,3,2,21,6,if alt then 10 else 2] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> cases alt <;> rfl

#print axioms push
#print axioms pop
#print axioms bounce
#print axioms skip
#print axioms table_eq
end BB6.Agent48E2B24Queue
