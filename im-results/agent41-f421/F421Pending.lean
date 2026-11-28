import F421IntervalFast

set_option linter.unusedSimpArgs false

namespace F421Pending
open F421PhysicalLedger F421IntervalCertificate F421IntervalTree F421IntervalFast

/-- Number of pending finite deaths strictly after time t. -/
def alive (t : Nat) (xs : List Nat) : Nat := (xs.filter (fun x=>decide (t<x))).length

theorem alive_cons (t x : Nat) (xs : List Nat) :
    alive t (x::xs)=alive t xs+if t<x then 1 else 0 := by
  by_cases h : t<x <;> simp [alive,List.filter_cons,h,Nat.add_comm]

theorem alive_all (t : Nat) (xs : List Nat) (h : ∀ x∈xs, t<x) : alive t xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [alive_cons,ite_eq_left (h x (by simp)),ih (fun x hx=>h x (by simp [hx]))]
    rfl

def expire (t : Nat) (xs : List Nat) : List Nat := xs.filter (fun x=>decide (t<x))

theorem alive_expire (t u : Nat) (xs : List Nat) (h : t≤u) : alive u (expire t xs)=alive u xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : t<x
    · simp only [expire,List.filter_cons,decide_eq_true hx,ite_true]
      change alive u (x::expire t xs)=alive u (x::xs)
      rw [alive_cons,alive_cons,ih]
    · simp only [expire,List.filter_cons,decide_eq_false hx,ite_false]
      change alive u (expire t xs)=alive u (x::xs)
      rw [ih,alive_cons,ite_eq_right (by omega)]
      simp

theorem expire_sorted (t : Nat) (xs : List Nat) (h : xs.Pairwise (·≤·)) :
    (expire t xs).Pairwise (·≤·) := h.filter _

theorem expire_future (t : Nat) (xs : List Nat) : ∀ x∈expire t xs, t<x := by
  intro x hx
  simpa [expire] using (List.mem_filter.mp hx).2

def insertStop (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x≤y then x::y::ys else y::insertStop x ys

theorem insert_mem (x z : Nat) (xs : List Nat) : z∈insertStop x xs ↔ z=x ∨ z∈xs := by
  induction xs with
  | nil => simp [insertStop]
  | cons y ys ih =>
    by_cases h : x≤y <;> simp [insertStop,h,ih,or_assoc,or_left_comm]

theorem insert_alive (t x : Nat) (xs : List Nat) :
    alive t (insertStop x xs)=alive t xs+if t<x then 1 else 0 := by
  induction xs with
  | nil => by_cases h : t<x <;> simp [insertStop,alive_cons,alive,h,List.filter_cons]
  | cons y ys ih =>
    by_cases h : x≤y
    · simp [insertStop,h,alive_cons]
    · simp only [insertStop,ite_eq_right h,alive_cons,ih]
      omega

theorem insert_sorted (x : Nat) (xs : List Nat) (h : xs.Pairwise (·≤·)) :
    (insertStop x xs).Pairwise (·≤·) := by
  induction xs with
  | nil => simp [insertStop]
  | cons y ys ih =>
    have hh := List.pairwise_cons.mp h
    by_cases hxy : x≤y
    · simp only [insertStop,ite_eq_left hxy,List.pairwise_cons]
      refine ⟨?_,hh⟩
      intro z hz
      rcases List.mem_cons.mp hz with hz|hz
      · subst z; exact hxy
      · exact Nat.le_trans hxy (hh.1 z hz)
    · simp only [insertStop,ite_eq_right hxy,List.pairwise_cons]
      refine ⟨?_,ih hh.2⟩
      intro z hz
      rcases (insert_mem x z ys).1 hz with hz|hz
      · subst z; omega
      · exact hh.1 z hz

/-- Integral of 2^alive(t), represented by disjoint time gaps between
    finite death events. No exponent involves immortal rows. -/
def gapCost (a b : Nat) : List Nat → Nat
  | [] => b-a
  | x::xs => if b≤x then (b-a)*2^(xs.length+1)
    else (x-a)*2^(xs.length+1)+gapCost x b xs

theorem gapCost_correct (a b : Nat) (xs : List Nat)
    (hs : xs.Pairwise (·≤·)) (ha : ∀ x∈xs,a≤x) (hab : a≤b) :
    gapCost a b xs=sumN (fun t=>2^alive t xs) a (b-a) := by
  induction xs generalizing a with
  | nil => simp [gapCost,alive,sumN_const]
  | cons x xs ih =>
    have hx:=ha x (by simp)
    have hp:=List.pairwise_cons.mp hs
    by_cases h : b≤x
    · rw [gapCost,ite_eq_left h]
      have he : sumN (fun t=>2^alive t (x::xs)) a (b-a)=sumN (fun _=>2^(xs.length+1)) a (b-a) := by
        apply sumN_congr
        intro t _ ht
        have ht' : t<x := by omega
        have hall : ∀ y∈x::xs,t<y := by
          intro y hy
          rcases List.mem_cons.mp hy with hy|hy
          · subst y; exact ht'
          · exact Nat.lt_of_lt_of_le ht' (hp.1 y hy)
        rw [alive_all _ _ hall]
        rfl
      rw [he,sumN_const,Nat.mul_comm]
    · rw [gapCost,ite_eq_right h,ih x hp.2 hp.1 (by omega)]
      rw [show b-a=(x-a)+(b-x) by omega,sumN_add,show a+(x-a)=x by omega]
      have hl : sumN (fun t=>2^alive t (x::xs)) a (x-a)=sumN (fun _=>2^(xs.length+1)) a (x-a) := by
        apply sumN_congr
        intro t _ ht
        have ht' : t<x := by omega
        have hall : ∀ y∈x::xs,t<y := by
          intro y hy
          rcases List.mem_cons.mp hy with hy|hy
          · subst y; exact ht'
          · exact Nat.lt_of_lt_of_le ht' (hp.1 y hy)
        rw [alive_all _ _ hall]
        rfl
      have hr : sumN (fun t=>2^alive t (x::xs)) x (b-x)=sumN (fun t=>2^alive t xs) x (b-x) := by
        apply sumN_congr
        intro t ht _
        simp [alive_cons,show ¬t<x by omega]
      rw [hl,hr,sumN_const]
      congr 1
      ac_rfl

#print axioms gapCost_correct
end F421Pending
