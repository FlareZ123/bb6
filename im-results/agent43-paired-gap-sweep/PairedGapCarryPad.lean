import PairedGapBarrier
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- Number of previously blank cells needed by an alternating terminal carry.
    The opaque suffix lies strictly beyond these cells. -/
def carryPad (v : Variant) : Nat → Nat
  | 0 => match v with
    | .RA => 2
    | .LB => 6
    | .RD => 2
  | k+1 => carryPad v k + if (carry v k).isA then 0 else 4

theorem carryPad_balance (v : Variant) (k : Nat) :
    carryPad v k + 2*k = 2*(carry v k).m := by
  induction k with
  | zero => cases v <;> decide
  | succ k ih =>
    cases hc : carry v k with
    | mk isA m cost =>
      rw [hc] at ih
      change carryPad v k + 2*k = 2*m at ih
      rw [carryPad,carry,hc]
      cases isA <;> simp [Carry.next] <;> omega

/-- Two protected alternating returns consume exactly four zeros and
    preserve the entire suffix, in the nonlinear B branch of an X wrapper. -/
theorem exit_B_xB_pad (v : Variant) {W T : List Bool} {n m : Nat}
    (h : RightExit v B W n B
      (true :: (xs m ++ ([false,false,false,false] ++ T)))) :
    RightExit v B (x ++ W) (n+8*m+22) A (true :: (xs (m+3) ++ T)) := by
  intro R
  have h1 : run v 2 (lc B (x ++ W) R) = some (lc B W (x ++ R)) := by rfl
  have h2 := h (x ++ R)
  have h3 : run v (4*(m+1)+3)
      (rc B (true :: (xs m ++ ([false,false,false,false] ++ T))) (x ++ R)) =
        some (rc C (xs (m+2) ++ ([false,false] ++ T)) (true :: R)) := by
    simpa only [lc,rc,List.headD_cons,List.tail_cons,xs,List.append_assoc,List.cons_append,List.nil_append] using
      alt_barrier_exit v (m+1) ([false,false]++T) (true::R)
  have h4 : run v (4*(m+2)+5)
      (rc C (xs (m+2) ++ ([false,false] ++ T)) (true :: R)) =
        some (rc A (true :: (xs (m+3) ++ T)) R) := by
    have hh := exit_C_from_BC v (alt_barrier_exit v (m+2) T) R
    simpa only [lc,rc,List.headD_cons,List.tail_cons,List.append_assoc,
      show 4*(m+2)+3+2=4*(m+2)+5 by omega,show m+2+1=m+3 by omega] using hh
  have hs := chain v (chain v (chain v h1 h2) h3) h4
  rw [show 2+n+(4*(m+1)+3)+(4*(m+2)+5)=n+8*m+22 by omega] at hs
  exact hs

theorem replicate_zeros_add (a b : Nat) :
    List.replicate (a+b) false = List.replicate a false ++ List.replicate b false := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]

/-- The full alternating terminal carry, including its original step
    count, survives replacement of the infinite blank tail by precisely
    carryPad zeros and an arbitrary opaque suffix. -/
theorem carry_right_exit_pad (v : Variant) (k : Nat) (T : List Bool) :
    RightExit v B (xs k ++ [true] ++ List.replicate (carryPad v k) false ++ T)
      (carry v k).cost (carry v k).state
      (true :: (xs (carry v k).m ++ T)) := by
  induction k generalizing T with
  | zero =>
    intro R
    cases v <;> rfl
  | succ k ih =>
    cases hc : carry v k with
    | mk isA m cost =>
      cases isA with
      | true =>
        have h := ih T
        rw [hc] at h
        have h' := exit_B_xA v h
        rw [carryPad,carry,hc]
        simpa only [Carry.state,Carry.next,Bool.true_eq,Bool.false_eq_true,ite_true,ite_false,Nat.add_zero,
          xs,List.cons_append,List.append_assoc,List.nil_append] using h'
      | false =>
        have h := ih ([false,false,false,false]++T)
        rw [hc] at h
        have h' := exit_B_xB_pad v h
        rw [carryPad,carry,hc]
        simpa only [Carry.state,Carry.next,Bool.false_eq_true,Bool.true_eq,ite_true,ite_false,
          replicate_zeros_add,show List.replicate 4 false = [false,false,false,false] by rfl,
          xs,List.cons_append,List.append_assoc,List.nil_append] using h'

#print axioms carryPad_balance
#print axioms exit_B_xB_pad
#print axioms carry_right_exit_pad
end BB6.Agent43.PairedGapSweep
