import SignedBlockNat

namespace Signed429Digit
open Signed429

inductive Digit where
  | f | e | s
  deriving DecidableEq, Repr

def mark : Digit → Nat
  | .f => 0
  | .e | .s => 1

def cost : Digit → Nat
  | .f => 3
  | .e => 5
  | .s => 7

def offset : Digit → Nat
  | .f => 0
  | .e => 4
  | .s => 10

def parity : Digit → Nat
  | .e => 1
  | .f | .s => 0

def Interior (u r : Nat) : Prop := 0<u ∧ 3*u<r ∧ r≠3*u+2

/-- F denotes two standalone F blocks. E/S denote one EF/SF block. -/
structure Step (d : Digit) (u r v s : Nat) : Prop where
  height : 4*v=u+mark d*r+offset d
  rank : s=r+cost d
  inputParity : u%2=parity d
  typeParity : mark d=1 → r%2=parity d

structure FinitePath (u r : Nat → Nat) (d : Nat → Digit) (N : Nat) : Prop where
  step : ∀ i, i<N → Step (d i) (u i) (r i) (u (i+1)) (r (i+1))
  interior : ∀ i, i≤N → Interior (u i) (r i)

structure InfinitePath (u r : Nat → Nat) (d : Nat → Digit) : Prop where
  step : ∀ i, Step (d i) (u i) (r i) (u (i+1)) (r (i+1))
  interior : ∀ i, Interior (u i) (r i)

theorem rank_bounds (d : Digit) : 3≤cost d ∧ cost d≤7 ∧ cost d%2=1 := by
  cases d <;> decide

theorem digit_eq_of_mark_parity {d e : Digit} {r s : Nat}
    (hm : mark d=mark e) (hr : r%2=s%2)
    (hd : mark d=1 → r%2=parity d) (he : mark e=1 → s%2=parity e) : d=e := by
  cases d <;> cases e <;> simp_all [mark,parity]

/-- Exact source grouping, independent of any choice of EF/SF branches. -/
private theorem blockF_forced {u D v E : Int} (hs : Safe u D) (ht : Safe v E)
    (h : Block u D v E) (hodd : D.toNat%2=1) : 2*v=u := by
  by_cases hf : 2*v=u
  · exact hf
  · have he := pair_input_even hs ht h hf
    omega

private theorem interior_of_safe_even {u D : Int} (h : Safe u D) (he : D.toNat%2=0) :
    Interior u.toNat ((6*u.toNat+D.toNat)/2) := by
  unfold Interior
  rcases h with ⟨hu,hD,hne⟩
  omega

noncomputable def digitNext (u : Nat → Int) (k : Nat) : Nat :=
  if 2*u (k+1)=u k then k+2 else k+1

def digitLabel (u : Nat → Int) (k : Nat) : Digit :=
  if 2*u (k+1)=u k then .f else if (u k).toNat%2=1 then .e else .s

private theorem digit_group (u D : Nat → Int) (hs : ∀ n, Safe (u n) (D n))
    (h : ∀ n, Block (u n) (D n) (u (n+1)) (D (n+1))) (k : Nat)
    (he : (D k).toNat%2=0) :
    let l := digitNext u k
    k<l ∧ (D l).toNat%2=0 ∧
      Step (digitLabel u k) (u k).toNat ((6*(u k).toNat+(D k).toNat)/2)
        (u l).toNat ((6*(u l).toNat+(D l).toNat)/2) := by
  dsimp only
  by_cases hf : 2*u (k+1)=u k
  · have h1 := int_f_to_nat (hs k) (hs (k+1)) (h k) hf
    have hodd : (D (k+1)).toNat%2=1 := by omega
    have hf' := blockF_forced (hs (k+1)) (hs (k+2)) (h (k+1)) hodd
    have h2 := int_f_to_nat (hs (k+1)) (hs (k+2)) (h (k+1)) hf'
    have he' : (D (k+2)).toNat%2=0 := by omega
    simp only [digitNext,digitLabel,if_pos hf]
    refine ⟨by omega,he',?_⟩
    constructor <;> simp [mark,offset,cost,parity] <;> omega
  · have he' := pair_output_even (hs k) (hs (k+1)) (h k) hf
    have hp := int_pair_to_nat (hs k) (hs (k+1)) (h k) hf
    simp only [digitNext,digitLabel,if_neg hf]
    refine ⟨by omega,he',?_⟩
    rcases hp with ⟨hu,hD,hv,hE⟩|⟨hu,hD,hv,hE⟩
    · simp only [hu,if_true]
      constructor <;> simp [mark,offset,cost,parity] <;> omega
    · simp only [hu,show (0:Nat)≠1 by decide,if_false]
      constructor <;> simp [mark,offset,cost,parity] <;> omega

noncomputable def digitIndices (u : Nat → Int) (start : Nat) : Nat → Nat
  | 0 => start
  | n+1 => digitNext u (digitIndices u start n)

/-- Every actual infinite safe Block path has an exact digit-clock tail.
There are no omitted blocks between successive digit positions. -/
theorem source_infinite_digit_path (u D : Nat → Int) (hs0 : Safe (u 0) (D 0))
    (h : ∀ n, Block (u n) (D n) (u (n+1)) (D (n+1))) :
    ∃ p : Nat → Nat, (∀ i, p (i+1)=digitNext u (p i)) ∧ (∀ i, p i<p (i+1)) ∧
      InfinitePath (fun i => (u (p i)).toNat)
        (fun i => (6*(u (p i)).toNat+(D (p i)).toNat)/2)
        (fun i => digitLabel u (p i)) := by
  have hs : ∀ n, Safe (u n) (D n) := by
    intro n
    induction n with
    | zero => exact hs0
    | succ n ih => exact safe_block ih (h n)
  obtain ⟨k,_,hp⟩ := (infinite_mixed u D hs0 h).2 0
  let p := digitIndices u k
  have hstep (i : Nat) : p (i+1)=digitNext u (p i) := rfl
  have he (i : Nat) : (D (p i)).toNat%2=0 := by
    induction i with
    | zero => exact pair_input_even (hs k) (hs (k+1)) (h k) hp
    | succ i ih => exact (digit_group u D hs h (p i) ih).2.1
  refine ⟨p,hstep,fun i => (digit_group u D hs h (p i) (he i)).1,?_⟩
  constructor
  · intro i
    exact (digit_group u D hs h (p i) (he i)).2.2
  · intro i
    exact interior_of_safe_even (hs (p i)) (he i)

/-- An even safe initial state admits a digit clock from index zero,
without discarding any compressed blocks. -/
theorem source_infinite_digit_path_even (u D : Nat → Int) (hs0 : Safe (u 0) (D 0))
    (he0 : (D 0).toNat%2=0)
    (h : ∀ n, Block (u n) (D n) (u (n+1)) (D (n+1))) :
    let p := digitIndices u 0
    InfinitePath (fun i => (u (p i)).toNat)
      (fun i => (6*(u (p i)).toNat+(D (p i)).toNat)/2)
      (fun i => digitLabel u (p i)) := by
  have hs : ∀ n, Safe (u n) (D n) := by
    intro n
    induction n with
    | zero => exact hs0
    | succ n ih => exact safe_block ih (h n)
  let p := digitIndices u 0
  have he (i : Nat) : (D (p i)).toNat%2=0 := by
    induction i with
    | zero => exact he0
    | succ i ih => exact (digit_group u D hs h (p i) ih).2.1
  constructor
  · intro i
    exact (digit_group u D hs h (p i) (he i)).2.2
  · intro i
    exact interior_of_safe_even (hs (p i)) (he i)

#print axioms source_infinite_digit_path_even
#print axioms source_infinite_digit_path
end Signed429Digit
