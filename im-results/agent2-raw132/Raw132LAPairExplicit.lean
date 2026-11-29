import Raw132LAPair

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LAPairExact

open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent2Raw132LAPair

/-- The cost-indexed form of Path. Unlike the existential interface in the
    discovery proof, this retains the exact number of primitive transitions. -/
abbrev ExactPath (v : Bool) (a b : Z0) (k : Nat) : Prop :=
  run0 (table v) k a = some b

theorem c_exact (v : Bool) (L R : W) :
    ExactPath v (A ([false]++L) ([false,false,true]++R))
      (A ([false,true,true]++L) ([false]++R)) 4 := by
  cases v <;> rfl

theorem d_exact (v : Bool) (L R : W) :
    ExactPath v (A ([false]++L) ([false,true,true,true]++R))
      (A ([false,false,true,true]++L) ([false]++R)) 5 := by
  cases v <;> rfl

theorem g0_exact (v : Bool) (L R : W) :
    ExactPath v (A ([false]++L) (z 4++R))
      (A L (z 2++o 3++R)) 15 := by
  cases v <;> rfl

theorem g1_exact (v : Bool) (L R : W) :
    ExactPath v (A ([false]++L) ([false,false,false,true]++R))
      (A L (z 2++o 3++R)) 13 := by
  cases v <;> rfl

theorem gb_exact (v : Bool) (L : W) :
    ExactPath v (A ([false]++L) [false])
      (A L (z 2++o 3)) 15 := by
  cases v <;> rfl

theorem base_branch_exact (v : Bool) (X R : W) :
    ExactPath v (A (frames++X) (z 2++o 3++z 2++R))
      (A (o 2++X) (z 2++o 3++M++R)) 42 := by
  cases v <;> rfl

theorem base_blank_exact (v : Bool) (X : W) :
    ExactPath v (A (frames++X) (z 2++o 3))
      (A (o 2++X) (z 2++o 3++M)) 42 := by
  cases v <;> rfl

theorem carry_prefix_exact (v : Bool) (X R : W) :
    ExactPath v (A (frames++X) (z 2++o 6++z 5++R))
      (A ([false]++o 10++frame++X) (z 2++o 3++R)) 52 := by
  cases v <;> rfl

theorem carry_suffix_exact (v : Bool) (X R : W) :
    ExactPath v (A (o 10++frame++X) (z 6++R))
      (A (o 2++X) (z 2++o 3++z 12++R)) 25 := by
  cases v <;> rfl

theorem marked7_branch_exact (v : Bool) (X R : W) :
    ExactPath v (A (frames++X) (z 2++o 6++z 7++R))
      (A (o 2++X) (z 2++o 3++z 10++o 4++R)) 102 := by
  cases v <;> rfl

theorem marker_branch_exact (v : Bool) (X : W) :
    ExactPath v (A (frames++X) (z 2++o 6))
      (A (o 2++X) (z 2++o 3++z 10++o 4)) 102 := by
  cases v <;> rfl

theorem pump_exact (v : Bool) (L R : W) :
    ExactPath v (A ([true,true,false]++L) (z 2++R))
      (A L (z 2++o 3++R)) 17 := by
  cases v <;> rfl

theorem pop4_exact (v : Bool) (L R : W) :
    ExactPath v (A (o 4++L) R) (A L (z 4++R)) 4 := by
  cases v <;> rfl

/-- The repeated scan is exactly five moves per triple, not merely some
    positive number of moves. -/
theorem scan3_exact (v : Bool) (n : Nat) (L R : W) :
    run0 (table v) (5*n) (A ([false]++L) ([false]++U n++R)) =
      some (A ([false]++P n++L) ([false]++R)) := by
  induction n generalizing L with
  | zero => simp [P,U,rep,run0]
  | succ n ih =>
    have h := join0 (d_exact v L (U n++R)) (ih ([false,true,true]++L))
    rw [List.append_assoc [false] (P n),
      ← List.append_assoc (P n) [false,true,true] L, rep_snoc] at h
    rw [show 5*(n+1)=5+5*n by omega]
    simpa only [P,U,rep,List.append_assoc,List.cons_append,List.nil_append] using h

/-- Unwinding one repeated triple costs exactly seventeen primitive moves. -/
theorem unwind_exact (v : Bool) (n : Nat) (L R : W) :
    run0 (table v) (17*n) (A (Q n++L) (z 2++R)) =
      some (A L (z 2++U n++R)) := by
  induction n generalizing R with
  | zero => simp [Q,U,rep,run0]
  | succ n ih =>
    have h := join0 (pump_exact v (Q n++L) R) (ih (o 3++R))
    have eq := rep_snoc [true,true,true] n
    change U n ++ o 3 = o 3 ++ U n at eq
    rw [List.append_assoc (z 2) (U n), ← List.append_assoc (U n) (o 3) R, eq] at h
    rw [show 17*(n+1)=17+17*n by omega]
    simpa only [Q,U,rep,List.append_assoc,List.cons_append,List.nil_append,
      List.replicate_succ,List.replicate_zero] using h

theorem init_scan_exact (v : Bool) (n : Nat) (L R : W) :
    run0 (table v) (14+5*n) (A ([false]++L) (z 2++o 7++U n++R)) =
      some (A ([false]++P (n+2)++o 2++L) ([false]++R)) := by
  have h := join0 (c_exact v L (o 6++U n++R))
    (scan3_exact v (n+2) (o 2++L) R)
  rw [show 14+5*n=4+5*(n+2) by omega]
  simpa only [P,U,rep,List.append_assoc,List.cons_append,List.nil_append,
    List.replicate_succ,List.replicate_zero] using h

theorem finish_exact (v : Bool) (n : Nat) (L R : W) :
    run0 (table v) (17*n+4) (A (o 2++P n++o 2++L) (z 2++o 3++R)) =
      some (A L (z 6++o 3++U n++R)) := by
  have a := rotate_frames n (o 2++L)
  have h := unwind_exact v n (o 4++L) (o 3++R)
  have eq := rep_snoc [true,true,true] n
  change U n ++ o 3 = o 3 ++ U n at eq
  rw [List.append_assoc (z 2) (U n), ← List.append_assoc (U n) (o 3) R, eq] at h
  have j := join0 h (pop4_exact v L (z 2++(o 3++U n++R)))
  rw [List.append_assoc (o 2++P n) (o 2) L,a]
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.replicate_succ,List.replicate_zero] using j

theorem scan_gate0_exact (v : Bool) (n : Nat) (L R : W) :
    run0 (table v) (29+5*n) (A ([false]++L) (z 2++o 7++U n++z 3++R)) =
      some (A (frames++P n++o 2++L) (z 2++o 3++R)) := by
  have h := join0 (init_scan_exact v n L (z 3++R))
    (g0_exact v (P (n+2)++o 2++L) R)
  rw [show 29+5*n=(14+5*n)+15 by omega]
  simpa only [P,rep,List.append_assoc,List.cons_append,List.nil_append,
    List.replicate_succ,List.replicate_zero] using h

theorem scan_gate1_exact (v : Bool) (n : Nat) (L R : W) :
    run0 (table v) (27+5*n) (A ([false]++L) (z 2++o 7++U n++M++R)) =
      some (A (frames++P n++o 2++L) (z 2++o 6++R)) := by
  have h := join0 (init_scan_exact v n L (M++R))
    (g1_exact v (P (n+2)++o 2++L) (o 3++R))
  rw [show 27+5*n=(14+5*n)+13 by omega]
  simpa only [P,rep,M,List.append_assoc,List.cons_append,List.nil_append,
    List.replicate_succ,List.replicate_zero] using h

theorem scan_gateb_exact (v : Bool) (n : Nat) (L : W) :
    run0 (table v) (29+5*n) (A ([false]++L) (z 2++o 7++U n)) =
      some (A (frames++P n++o 2++L) (z 2++o 3)) := by
  have h := join0 (init_scan_exact v n L [])
    (gb_exact v (P (n+2)++o 2++L))
  rw [show 29+5*n=(14+5*n)+15 by omega]
  simpa only [P,rep,List.append_assoc,List.cons_append,List.nil_append,
    List.append_nil,List.replicate_succ,List.replicate_zero] using h

/-- Exact primitive cost of the suffix-grammar core. The marked5 case
    recurses only on its strictly smaller suffix. -/
def coreCost : Tail → Nat → Nat
  | .nil, n => 75+22*n
  | .marker, n => 133+22*n
  | .large10 _ _, n => 75+22*n
  | .large12 _ _, n => 75+22*n
  | .marked7 _ _, n => 133+22*n
  | .marked5 m t, n => 108+22*n+coreCost t m

theorem coreCost_positive (t : Tail) (n : Nat) : 0 < coreCost t n := by
  cases t <;> simp [coreCost] <;> omega

/-- Fully cost-indexed structural grammar theorem. -/
theorem core_exact (v : Bool) (t : Tail) (n : Nat) (L : W) :
    run0 (table v) (coreCost t n)
      (A ([false]++L) (z 2++o 7++U n++encode t)) =
      some (A L (z 6++o 3++U n++encode (next t))) := by
  induction t generalizing n L with
  | nil =>
    have h := join0 (scan_gateb_exact v n L) (base_blank_exact v (P n++o 2++L))
    have j := join0 h (finish_exact v n L M)
    have hc : (29+5*n)+42+(17*n+4) = coreCost .nil n := by
      simp [coreCost]
      omega
    rw [← hc]
    simpa only [encode,next,List.append_nil] using j
  | marker =>
    have h := join0 (scan_gate1_exact v n L [])
      (marker_branch_exact v (P n++o 2++L))
    have j := join0 h (finish_exact v n L (z 10++o 4))
    have hc : (27+5*n)+102+(17*n+4) = coreCost .marker n := by
      simp [coreCost]
      omega
    rw [← hc]
    simpa only [encode,next,rep,List.append_nil] using j
  | large10 m t ih =>
    have h := join0 (scan_gate0_exact v n L (z 7++o 4++U m++encode t))
      (base_branch_exact v (P n++o 2++L) (z 5++o 4++U m++encode t))
    have j := join0 h (finish_exact v n L (M++z 5++o 4++U m++encode t))
    have hc : (29+5*n)+42+(17*n+4) = coreCost (.large10 m t) n := by
      simp [coreCost]
      omega
    rw [← hc]
    simpa only [encode,next,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ,List.replicate_zero] using j
  | large12 m t ih =>
    have h := join0 (scan_gate0_exact v n L (z 9++o 3++U m++encode t))
      (base_branch_exact v (P n++o 2++L) (z 7++o 3++U m++encode t))
    have j := join0 h (finish_exact v n L (M++z 7++o 3++U m++encode t))
    have hc : (29+5*n)+42+(17*n+4) = coreCost (.large12 m t) n := by
      simp [coreCost]
      omega
    rw [← hc]
    simpa [encode,next,M,z,o] using j
  | marked7 m t ih =>
    have h := join0 (scan_gate1_exact v n L (z 7++o 3++U m++encode t))
      (marked7_branch_exact v (P n++o 2++L) (o 3++U m++encode t))
    have j := join0 h (finish_exact v n L (z 10++o 4++o 3++U m++encode t))
    have hc : (27+5*n)+102+(17*n+4) = coreCost (.marked7 m t) n := by
      simp [coreCost]
      omega
    rw [← hc]
    simpa only [encode,next,U,rep,List.append_assoc,List.cons_append,List.nil_append,
      List.replicate_succ,List.replicate_zero] using j
  | marked5 m t ih =>
    have h := join0 (scan_gate1_exact v n L (z 5++o 4++U m++encode t))
      (carry_prefix_exact v (P n++o 2++L) (o 4++U m++encode t))
    have j := join0 h (ih m (o 10++frame++P n++o 2++L))
    have k := join0 j (carry_suffix_exact v (P n++o 2++L) (o 3++U m++encode (next t)))
    have r := join0 k (finish_exact v n L (z 12++o 3++U m++encode (next t)))
    have hc :
        (27+5*n)+52+coreCost t m+25+(17*n+4) = coreCost (.marked5 m t) n := by
      simp [coreCost]
      omega
    rw [← hc]
    simpa only [encode,next,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ,List.replicate_zero] using r

theorem close_core_exact (v : Bool) (n : Nat) (t : Tail) :
    run0 (table v) (coreCost t n) (hub n t) =
      some (A [] (z 6++o 3++U n++encode (next t))) := by
  have h := core_exact v t n []
  have hp := coreCost_positive t n
  have h' : run0 (table v) ((coreCost t n-1)+1)
      (A [false] (z 2++o 7++U n++encode t)) =
      some (A [] (z 6++o 3++U n++encode (next t))) := by
    simpa [Nat.sub_add_cancel hp] using h
  have h'' := empty_left v _ _ (coreCost t n-1) h'
  rw [Nat.sub_add_cancel hp] at h''
  simpa [hub] using h''

theorem hub_step_exact (v : Bool) (n : Nat) (t : Tail) :
    run0 (table v) (coreCost t n+55) (hub n t) =
      some (hub (n+1) (next t)) := by
  have h := close_core_exact v n t
  have g : run0 (table v) 55 (A [] (z 6++o 3++U n++encode (next t))) =
      some (hub (n+1) (next t)) := by
    cases v <;> rfl
  have j := join0 h g
  simpa [hub] using j

def explicitCost (v : Bool) (n : Nat) : Nat := coreCost (suffix n) n+55

theorem explicitCost_positive (v : Bool) (n : Nat) : 0 < explicitCost v n := by
  simp [explicitCost]
  omega

theorem growth_explicit (v : Bool) (n : Nat) :
    run0 (table v) (explicitCost v n) (family n) = some (family (n+1)) := by
  simpa [explicitCost,family] using hub_step_exact v n (suffix n)

theorem never_explicit (v : Bool) (m : Machine)
    (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family 55 (explicitCost v) (first v)
    (explicitCost_positive v) (growth_explicit v) m hm

#print axioms core_exact
#print axioms hub_step_exact
#print axioms never_explicit

end BB6.Agent2Raw132LAPairExact
