import SweepPumping
namespace BB6.Agent48F0BlankRight
open BB6Coverage BB6Coverage.Agent31Pump
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,0⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none

abbrev P : List Bool := [false,false,true,true]
abbrev Q : List Bool := [false,false,false,true,true]
abbrev Y : List Bool := [false,true,false,true]
def A (l r : List Bool) : Z0 := ⟨0,l,r⟩
def before (n : Nat) (T : List Bool) : Z0 :=
  A (rep P n ++ Q ++ Q ++ [false,false] ++ T) []
def after (n : Nat) (T : List Bool) : Z0 :=
  A (rep P (n+1) ++ Q ++ Q ++ [false] ++ T) []

theorem first (L : List Bool) :
    run0 table 6 (A (P++L) []) = some (A L ([false]++Y)) := by rfl

theorem leftOne (L R : List Bool) :
    run0 table 6 (A (P++L) ([false]++R)) = some (A L ([false]++Y++R)) := by rfl

theorem middleEmpty (T : List Bool) :
    run0 table 40 (A (Q++Q++[false,false]++T) []) =
      some (A ([false]++Q++Q++[false]++T) [true]) := by rfl

theorem middle (T R : List Bool) :
    run0 table 40 (A (Q++Q++[false,false]++T) ([false]++R)) =
      some (A ([false]++Q++Q++[false]++T) ([true]++R)) := by rfl

theorem rightOne (L R : List Bool) :
    run0 table 4 (A ([false]++L) ([true]++Y++R)) =
      some (A ([false]++P++L) ([true]++R)) := by rfl

theorem last (L : List Bool) :
    run0 table 3 (A ([false]++L) [true]) = some (A (P++L) []) := by rfl

theorem leftScan (n : Nat) (L R : List Bool) :
    run0 table (6*n) (A (rep P n ++ L) ([false]++R)) =
      some (A L ([false]++rep Y n++R)) := by
  simpa only [A,List.nil_append,List.append_assoc] using
    sweepL table 0 [] [false] P Y 6 (by intro L R; exact leftOne L R) n L R

theorem rightScan (n : Nat) (L R : List Bool) :
    run0 table (4*n) (A ([false]++L) ([true]++rep Y n++R)) =
      some (A ([false]++rep P n++L) ([true]++R)) := by
  simpa only [A,List.nil_append,List.append_assoc] using
    sweepR table 0 [false] [true] Y P 4 (by intro L R; exact rightOne L R) n L R

/-- Exact ordinary-step cost, for an arbitrary untouched far-left tail. -/
theorem shortReturn (n : Nat) (T : List Bool) :
    run0 table (10*n+43) (before n T) = some (after n T) := by
  cases n with
  | zero =>
    have h := join0 (middleEmpty T) (last (Q++Q++[false]++T))
    simpa only [before,after,rep,List.nil_append,List.append_nil,List.append_assoc,
      show 10*0+43=40+3 by omega] using h
  | succ n =>
    let L := Q++Q++[false,false]++T
    let L' := Q++Q++[false]++T
    have h0 := first (rep P n ++ L)
    have h1 := leftScan n L Y
    have hl := join0 h0 h1
    have hr : [false]++rep Y n++Y = [false]++rep Y (n+1) := by
      rw [List.append_assoc, rep_snoc Y n]; rfl
    rw [hr] at hl
    have h2 := middle T (rep Y (n+1))
    have h3 := rightScan (n+1) L' []
    have h4 := last (rep P (n+1)++L')
    simp only [L,L',List.append_assoc,List.append_nil] at hl h2 h3 h4
    have H := join0 (join0 (join0 hl h2) h3) h4
    rw [show 6+6*n+40+4*(n+1)+3 = 10*(n+1)+43 by omega] at H
    simpa only [before,after,rep,List.append_assoc] using H

def gapState (n k : Nat) (T : List Bool) : Z0 :=
  A (rep P n ++ Q ++ Q ++ rep [false] (k+1) ++ T) []

def cost (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 10*n+43 + cost (n+1) k

/-- Collapse all k short returns in a single exact clocked theorem.
The final zero is retained, and T is arbitrary. -/
theorem batch (k n : Nat) (T : List Bool) :
    run0 table (cost n k) (gapState n k T) =
      some (gapState (n+k) 0 T) := by
  induction k generalizing n with
  | zero => simp [cost,run0]
  | succ k ih =>
    have h : run0 table (10*n+43) (gapState n (k+1) T) =
        some (gapState (n+1) k T) := by
      simpa only [gapState,before,after,rep,List.append_assoc,List.cons_append,List.nil_append]
        using shortReturn n (rep [false] k ++ T)
    have H := join0 h (ih (n+1))
    simpa only [cost,show n+1+k=n+(k+1) by omega] using H

theorem cost_closed (n k : Nat) :
    cost n k = 5*k*k+(10*n+38)*k := by
  induction k generalizing n with
  | zero => simp [cost]
  | succ k ih =>
    rw [cost,ih]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega

theorem batchClosed (k n : Nat) (T : List Bool) :
    run0 table (5*k*k+(10*n+38)*k) (gapState n k T) =
      some (gapState (n+k) 0 T) := by rw [← cost_closed]; exact batch k n T

#print axioms batchClosed

/-- A four-zero gap takes a distinct short return, moving the preceding
two-zero blocks behind a new three-zero block. -/
theorem longGapEmpty (T : List Bool) :
    run0 table 6 (A ([false,false,false,false]++T) []) =
      some (A ([false,false]++T) [true,false,true]) := by rfl

theorem longGapMiddle (T R : List Bool) :
    run0 table 6 (A ([false,false,false,false]++T) ([false]++R)) =
      some (A ([false,false]++T) ([true,false,true]++R)) := by rfl

theorem longGapLast (L : List Bool) :
    run0 table 4 (A ([false]++L) [true,false,true]) =
      some (A (Q++L) []) := by rfl

theorem longGapReturn (n : Nat) (T : List Bool) :
    run0 table (10*n+10) (A (rep P n++[false,false,false,false]++T) []) =
      some (A (Q++rep P n++[false]++T) []) := by
  cases n with
  | zero =>
    have H := join0 (longGapEmpty T) (longGapLast ([false]++T))
    simpa only [rep,List.nil_append,List.append_assoc,show 10*0+10=6+4 by omega] using H
  | succ n =>
    let L := [false,false,false,false]++T
    have h0 := first (rep P n++L)
    have h1 := leftScan n L Y
    have hl := join0 h0 h1
    have hr : [false]++rep Y n++Y = [false]++rep Y (n+1) := by
      rw [List.append_assoc,rep_snoc Y n]; rfl
    rw [hr] at hl
    have hm := longGapMiddle T (rep Y (n+1))
    have hr' : [true,false,true]++rep Y (n+1) = [true]++rep Y (n+1)++[false,true] := by
      have commute (k : Nat) : [false,true]++rep Y k = rep Y k++[false,true] := by
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [rep,List.append_assoc]
          exact congrArg (fun z : List Bool => Y++z) ih
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        congrArg (fun z : List Bool => true::z) (commute (n+1))
    rw [hr'] at hm
    have hs := rightScan (n+1) ([false]++T) [false,true]
    have ht := longGapLast (rep P (n+1)++[false]++T)
    simp only [L,List.append_assoc] at hl hm hs ht
    have H := join0 (join0 (join0 hl hm) hs) ht
    rw [show 6+6*n+6+4*(n+1)+4=10*(n+1)+10 by omega] at H
    simpa only [rep,List.append_assoc] using H

#print axioms longGapReturn
#print axioms shortReturn
end BB6.Agent48F0BlankRight
