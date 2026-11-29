import F421SaturatedCarryPlan

namespace F421SaturatedCarryPlan
open F421DrainPlan (Row bit)

def wellRow (c : Row) : Prop := 2≤c.q ∧ (c.mark=true → 1≤c.p)
def well (cs : List Row) : Prop := ∀ c∈cs, wellRow c

/-- Exact budget at a row when its farther suffix accepts at most H carries.
The second bound prevents an uncleared marker on an exhausted row. -/
def capacity (H : Nat) (c : Row) : Nat :=
  if (c.p+bit c)%2=0 then min (2*H+bit c) (H+(c.p+bit c)/2)
  else min (2*H+bit c) (c.p-1)

def maxSafe : List Row → Nat
  | [] => 0
  | c::cs => capacity (maxSafe cs) c

theorem capacity_exact (H k : Nat) (c : Row) (hw : wellRow c) :
    safeRow k c ∧ borrows k c≤H ↔ k≤capacity H c := by
  cases c with
  | mk p q e =>
    cases e <;> simp only [wellRow,safeRow,borrows,hits,visits,capacity,bit,
      Bool.false_eq_true,ite_true,ite_false,Nat.add_zero,false_implies,true_implies] at hw ⊢
    all_goals split <;> rename_i hp <;> rw [Nat.le_min]
    all_goals by_cases h : k≤p
    all_goals first | rw [Nat.min_eq_left h] | rw [Nat.min_eq_right (by omega : p≤k)]
    all_goals simp only [hw.1, true_and, hp, implies_true]  
    all_goals try simp only [Nat.not_le, and_true, true_and]
    all_goals try (have hp0 : 1≤p := hw.2; simp only [hp0,true_and])
    all_goals try omega
    all_goals constructor <;> rintro ⟨h1,h2⟩
    all_goals first | (have hl : k<p := Nat.lt_of_not_ge h1; omega) | exact ⟨by intro hk; omega, by omega⟩

theorem safe_iff_le_max (k : Nat) (cs : List Row) (hw : well cs) :
    safe k cs ↔ k≤maxSafe cs := by
  induction cs generalizing k with
  | nil => simp [safe,maxSafe]
  | cons c cs ih =>
    have hc := hw c (by simp)
    have ht : well cs := by intro x hx; exact hw x (by simp [hx])
    rw [safe,ih _ ht,maxSafe]
    exact capacity_exact _ _ _ hc

theorem safe_max (cs : List Row) (hw : well cs) : safe (maxSafe cs) cs :=
  (safe_iff_le_max _ _ hw).2 (by omega)

theorem not_safe_succ_max (cs : List Row) (hw : well cs) : ¬safe (maxSafe cs+1) cs :=
  fun h => by have := (safe_iff_le_max _ _ hw).1 h; omega

#print axioms capacity_exact
#print axioms safe_iff_le_max
end F421SaturatedCarryPlan
