import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6.Agent36Raw41Child033Leaf192
open BB6Coverage BB6Coverage.Agent31Pump
set_option maxRecDepth 1000
set_option maxHeartbeats 400000

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨false,true,3⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

def P : List Bool := [true,false]
def Q : List Bool := [true,true,true,false]
def J : List Bool := [false,true,true,true]
def K : List Bool := [true,true,false,true]
def A (l r : List Bool) : Z0 := ⟨0,l,r⟩
def E (l r : List Bool) : Z0 := ⟨4,l,r⟩
def V (n : Nat) : List Bool := [false,false]++rep Q n++[false]
def W (n : Nat) : List Bool := rep J (n+1)++[false,false]

/-- Arbitrary finite sequences of positive odd runs, separated by one zero,
    with a terminal singleton one. Each digit n denotes a run of 2n+1 ones. -/
def word : List Nat → List Bool
  | [] => [true]
  | n::ns => rep [true] (2*n+1) ++ [false] ++ word ns

def rest (m : Nat) (xs : List Nat) : List Bool := rep [true] (2*m) ++ [false] ++ word xs

theorem word_zero (xs : List Nat) : word (0::xs) = P++word xs := by rfl

theorem word_pos (m : Nat) (xs : List Nat) : word (m::xs) = true::rest m xs := by
  simp only [word,rest,rep,List.cons_append,List.nil_append,List.append_assoc]

theorem word_succ (m : Nat) (xs : List Nat) : word ((m+1)::xs) = [true,true,true]++rest m xs := by
  change rep [true] (2*(m+1)+1) ++ [false] ++ word xs = _
  rw [show 2*(m+1)+1=(2*m)+1+1+1 by omega]
  rfl

theorem word_ones (k : Nat) (xs : List Nat) :
    word (List.replicate k 1++xs) = rep Q k++word xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Q ++ word (List.replicate k 1++xs) = Q ++ rep Q k ++ word xs
    rw [ih,List.append_assoc]

theorem rightOne (L R : List Bool) :
    run0 table 12 (A ([false,false]++L) (P++P++R)) =
      some (A ([false,false]++Q++L) R) := by rfl

theorem rightAdvance (k : Nat) (R : List Bool) :
    run0 table 12 (A (V k) (P++P++R)) = some (A (V (k+1)) R) := by
  simpa only [V,rep,List.append_assoc] using rightOne (rep Q k++[false]) R

theorem turnEvenEnd (L : List Bool) :
    run0 table 11 (A ([false,false]++L) [true]) = some (E (J++[false]++L) []) := by rfl

theorem turnOddEnd (L : List Bool) :
    run0 table 39 (A ([false,false]++L) (P++[true])) =
      some (E (J++[false]++L) [true,true,true,true,false,true]) := by rfl

theorem turnEvenLong (L R : List Bool) :
    run0 table 13 (A ([false,false]++L) ([true,true,true]++R)) =
      some (E (J++[false]++L) R) := by rfl

theorem turnOddLong (L R : List Bool) :
    run0 table 13 (A ([false,false]++L) (P++[true,true,true]++R)) =
      some (E (J++[false]++L) ([false,true]++R)) := by rfl

theorem turnLeft (k : Nat) : J++[false]++(rep Q k++[false]) = W k := by
  have h := rotate false [true,true,true] k
  change [false]++rep Q k = rep J k++[false] at h
  simp only [W,rep,List.append_assoc,← List.append_assoc [false] (rep Q k) [false],h]
  rfl

theorem leftOne (L R : List Bool) :
    run0 table 6 (E (J++L) R) = some (E L (K++R)) := by rfl

theorem exitOne (R : List Bool) :
    run0 table 5 (E [false,false] (K++R)) =
      some (A [false,false,false] (P++[true]++R)) := by rfl

theorem leftReturn (k : Nat) (R : List Bool) :
    run0 table (6*(k+1)+5) (E (W k) R) =
      some (A [false,false,false] (P++rep Q k++[true]++R)) := by
  have h1 := sweepL table 4 [] [] J K 6 leftOne (k+1) [false,false] R
  have h1' : run0 table (6*(k+1)) (E (W k) R) =
      some (E [false,false] (K++(rep K k++R))) := by
    simpa only [W,E,List.nil_append,rep,List.append_assoc] using h1
  have h2 := exitOne (rep K k++R)
  have h := join0 h1' h2
  have hr := rotate true [true,true,false] k
  change [true]++rep K k = rep Q k++[true] at hr
  simpa only [List.append_assoc,← List.append_assoc [true] (rep K k) R,hr] using h

theorem finish (k t : Nat) (r R : List Bool) (ys : List Nat)
    (h : run0 table t (A (V k) r) = some (E (W k) R))
    (hw : P++rep Q k++[true]++R = word ys) :
    ∃ s, 0<s ∧ run0 table s (A (V k) r) = some (A [false,false,false] (word ys)) := by
  exact ⟨t+(6*(k+1)+5),by omega,by simpa only [hw] using join0 h (leftReturn k R)⟩

/-- Scan pairs of unit runs until a longer run or the terminal is met. The
    exact boundary sweeps preserve the entire odd-run grammar. -/
theorem returnAux (k : Nat) (xs : List Nat) :
    ∃ ys t, 0<t ∧ run0 table t (A (V k) (word xs)) = some (A [false,false,false] (word ys)) := by
  cases xs with
  | nil =>
    refine ⟨0::List.replicate k 1, ?_⟩
    apply finish k 11 (word []) []
    · have h := turnEvenEnd (rep Q k++[false])
      rw [turnLeft] at h
      simpa only [V,word,List.append_assoc] using h
    · rw [word_zero, ← List.append_nil (List.replicate k 1), word_ones]
      simp only [word,List.append_assoc,List.append_nil]
  | cons x xs =>
    cases x with
    | succ m =>
      refine ⟨0::(List.replicate k 1++m::xs), ?_⟩
      apply finish k 13 (word ((m+1)::xs)) (rest m xs)
      · have h := turnEvenLong (rep Q k++[false]) (rest m xs)
        rw [turnLeft] at h
        simpa only [V,word_succ,List.append_assoc] using h
      · rw [word_zero,word_ones,word_pos m xs]
        simp only [List.append_assoc,List.cons_append,List.nil_append]
    | zero =>
      cases xs with
      | nil =>
        refine ⟨0::(List.replicate k 1++[2]), ?_⟩
        apply finish k 39 (word [0]) [true,true,true,true,false,true]
        · have h := turnOddEnd (rep Q k++[false])
          rw [turnLeft] at h
          simpa only [V,word_zero,show word [] = [true] from rfl,List.append_assoc] using h
        · rw [word_zero,word_ones]
          simp only [List.append_assoc]
          rfl
      | cons y ys =>
        cases y with
        | succ m =>
          refine ⟨0::(List.replicate k 1++0::m::ys), ?_⟩
          apply finish k 13 (word (0::(m+1)::ys)) ([false,true]++rest m ys)
          · have h := turnOddLong (rep Q k++[false]) (rest m ys)
            rw [turnLeft] at h
            simpa only [V,word_zero,word_succ,List.append_assoc] using h
          · rw [word_zero,word_ones,word_zero,word_pos m ys]
            simp only [List.append_assoc,List.cons_append,List.nil_append,P]
        | zero =>
          obtain ⟨zs,t,ht,h⟩ := returnAux (k+1) ys
          refine ⟨zs,12+t,by omega,?_⟩
          simpa only [word_zero,List.append_assoc] using join0 (rightAdvance k (word ys)) h
termination_by xs.length

def family (xs : List Nat) : Z0 := A [false,false,false] (word xs)

theorem positiveReturn (xs : List Nat) :
    ∃ ys t, 0<t ∧ run0 table t (family xs) = some (family ys) := by
  exact returnAux 0 xs

noncomputable def seq : Nat → List Nat
  | 0 => [1]
  | n+1 => Classical.choose (positiveReturn (seq n))
noncomputable def cost (n : Nat) : Nat := Classical.choose (Classical.choose_spec (positiveReturn (seq n)))

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table (fun n => family (seq n)) 32 cost _ _ _ m hm
  · rfl
  · intro n; exact (Classical.choose_spec (Classical.choose_spec (positiveReturn (seq n)))).1
  · intro n; exact (Classical.choose_spec (Classical.choose_spec (positiveReturn (seq n)))).2

#print axioms returnAux
#print axioms positiveReturn
#print axioms never
end BB6.Agent36Raw41Child033Leaf192
