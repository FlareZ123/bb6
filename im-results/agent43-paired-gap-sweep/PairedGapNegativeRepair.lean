import PairedGapGraphEdges
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- A separated internal 00 defect in a double-led section is repaired
    by a complete return, without entering its opaque far suffix.
    All preceding positive gaps are arbitrary. The right gap loses one
    X and the repaired separator's left gap loses one X. -/
theorem repair_double_neg (v : Variant) (gs : List Nat) (a b : Nat)
    (T : List Bool) :
    run v (leftCost gs + rightCost gs + 4*a+33)
      (rc B ([true,true] ++ (gaps gs ++
        (xs (a+3) ++ (false :: (xs (b+1) ++ T))))) []) =
    some (rc B ([true,true] ++ (gap 1 ++ (gaps gs ++
        (gap a ++ (xs b ++ T))))) []) := by
  let W := false :: (xs (b+1) ++ T)
  let R := revCodes gs ++ finish
  let U := xs (a+2) ++ (true :: (xs b ++ T))
  have h0 : run v 3 (rc B ([true,true] ++ (gaps gs ++ (xs (a+3) ++ W))) []) =
      some (lc D (gaps gs ++ (xs (a+3) ++ W)) finish) := by rfl
  have h1 := left_gaps v gs (xs (a+3) ++ W) finish
  have h2 : run v 4 (lc D (xs (a+3) ++ W) R) =
      some (lc B (xs (a+1) ++ W) ([false,false,true,true] ++ R)) := by rfl
  have h3 := leftB_xs v (a+1) W ([false,false,true,true] ++ R)
  have h4 : run v 3 (lc B W (xs (a+1) ++ ([false,false,true,true] ++ R))) =
      some (rc C (x ++ (true :: (xs b ++ T))) (xs (a+1) ++ ([false,false,true,true] ++ R))) := by
    rfl
  have h5 := rightC_xs v (a+1) (x ++ (true :: (xs b ++ T))) ([false,false,true,true] ++ R)
  have hU : xs (a+1) ++ (x ++ (true :: (xs b ++ T))) = U := by
    rw [← List.append_assoc, show xs (a+1) ++ x = xs (a+2) from xs_snoc (a+1)]
  rw [hU] at h5
  have h6 : run v 8 (rc C U ([false,false,true,true] ++ R)) =
      some (rc B (mark ++ U) R) := by rfl
  have h7 := right_gaps v gs U finish
  have h8 : run v 11 (rc B (mark ++ (gaps gs ++ U)) finish) =
      some (rc B ([true,true] ++ (gap 1 ++ (gaps gs ++ U))) []) := by rfl
  have h := chain v (chain v (chain v (chain v (chain v (chain v
      (chain v (chain v h0 h1) h2) h3) h4) h5) h6) h7) h8
  rw [show 3 + leftCost gs + 4 + 2*(a+1) + 3 + 2*(a+1) + 8 + rightCost gs + 11 =
    leftCost gs + rightCost gs + 4*a+33 by omega] at h
  have hu : U = gap a ++ (xs b ++ T) := by
    dsimp [U, gap, y]
    rw [show xs (a+2) = xs (a+1) ++ x from (xs_snoc (a+1)).symm]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [hu] at h
  exact h

/-- A negative separator before the first positive separator of a
    single-led section can likewise be repaired for every leading gap. -/
theorem repair_single_neg (v : Variant) (a b : Nat) (T : List Bool) :
    run v (4*a+9)
      (rc B (true :: (xs a ++ (false :: (xs (b+1) ++ T)))) []) =
    some (rc B ([true,true] ++ (gap a ++ (xs b ++ T))) []) := by
  let W := false :: (xs (b+1) ++ T)
  let U := true :: (xs b ++ T)
  have h0 : run v 2 (rc B (true :: (xs a ++ W)) []) =
      some (lc B (xs a ++ W) x) := by rfl
  have h1 := leftB_xs v a W x
  have h2 : run v 3 (lc B W (xs a ++ x)) =
      some (rc C (x ++ U) (xs a ++ x)) := by rfl
  have h3 := rightC_xs v a (x ++ U) x
  have hU : xs a ++ (x ++ U) = xs (a+1) ++ U := by
    rw [← List.append_assoc, show xs a ++ x = xs (a+1) from xs_snoc a]
  rw [hU] at h3
  have h4 : run v 4 (rc C (xs (a+1) ++ U) x) =
      some (rc B ([true,true] ++ (x ++ (xs (a+1) ++ U))) []) := by rfl
  have h := chain v (chain v (chain v (chain v h0 h1) h2) h3) h4
  rw [show 2 + 2*a + 3 + 2*a + 4 = 4*a+9 by omega] at h
  have he : x ++ (xs (a+1) ++ U) = gap a ++ (xs b ++ T) := by
    change xs 1 ++ (xs (a+1) ++ U) = _
    rw [← List.append_assoc,xs_add,show 1+(a+1)=a+2 by omega]
    dsimp [gap,y,U]
    rw [show xs (a+2) = xs (a+1) ++ x from (xs_snoc (a+1)).symm]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [he] at h
  exact h

/-- Signed gap list. A positive marker is the second one of 11; a
    negative marker is an extra zero. Its preceding X run has length
    index+2 or index+3 respectively, plus one if the preceding marker
    is negative. The extra X after each negative is its repair reserve. -/
inductive SignedGap where
  | pos (a : Nat)
  | neg (a : Nat)
deriving Repr, DecidableEq

def SignedGap.index : SignedGap → Nat
  | .pos a | .neg a => a

def negativeCount : List SignedGap → Nat
  | [] => 0
  | .pos _ :: gs => negativeCount gs
  | .neg _ :: gs => negativeCount gs + 1

def signedGaps (prevNeg : Bool) (gs : List SignedGap) (k : Nat) : List Bool :=
  match gs with
  | [] => xs (k + if prevNeg then 1 else 0)
  | .pos a :: gs =>
      xs (a+2 + if prevNeg then 1 else 0) ++ true :: signedGaps false gs k
  | .neg a :: gs =>
      xs (a+3 + if prevNeg then 1 else 0) ++ false :: signedGaps true gs k

theorem signed_reserve (gs : List SignedGap) (k : Nat) :
    signedGaps true gs k = x ++ signedGaps false gs k := by
  cases gs with
  | nil =>
    simp only [signedGaps, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]
    rfl
  | cons g gs =>
    cases g with
    | pos a =>
      simp only [signedGaps, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]
      rfl
    | neg a =>
      simp only [signedGaps, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]
      rfl

theorem gap_eq (a : Nat) : gap a = xs (a+2) ++ [true] := by
  rw [show xs (a+2)=xs (a+1)++x from (xs_snoc (a+1)).symm]
  simp only [gap,y,List.append_assoc,List.cons_append,List.nil_append]

theorem gaps_append (as bs : List Nat) : gaps (as++bs) = gaps as ++ gaps bs := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,gaps,ih,List.append_assoc]

def repairCost (pre : List Nat) (gs : List SignedGap) : Nat :=
  match gs with
  | [] => 0
  | .pos a :: gs => repairCost (pre++[a]) gs
  | .neg a :: gs =>
      leftCost pre + rightCost pre + 4*a+33 + repairCost ((1::pre)++[a]) gs

theorem replicate_ones_snoc (n : Nat) :
    List.replicate n 1 ++ [1] = List.replicate (n+1) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,ih]

/-- All signed gaps of arbitrary finite rank are repaired by a finite,
    exactly counted sequence of complete returns. Every negative marker
    becomes positive, its own index and its successor's index are
    unchanged, and one additional gap of index 1 is inserted at the
    front. No assumption on the terminal alternating run k. -/
theorem signed_repair (v : Variant) (gs : List SignedGap) (pre : List Nat) (k : Nat) :
    run v (repairCost pre gs)
      (rc B ([true,true] ++ (gaps pre ++ signedGaps false gs k)) []) =
    some (sectionCfg ((List.replicate (negativeCount gs) 1 ++ pre) ++
      gs.map SignedGap.index) k) := by
  induction gs generalizing pre with
  | nil => simp [repairCost,signedGaps,negativeCount,sectionCfg,run,iter]
  | cons g gs ih =>
    cases g with
    | pos a =>
      have h := ih (pre++[a])
      simpa only [repairCost,signedGaps,Bool.false_eq_true,ite_false,Nat.add_zero,negativeCount,
        List.map_cons,SignedGap.index,gaps_append,gaps,List.append_nil,
        gap_eq,List.append_assoc,List.singleton_append] using h
    | neg a =>
      have h1 := repair_double_neg v pre a 0 (signedGaps false gs k)
      have h2 := ih ((1::pre)++[a])
      have h1' : run v (leftCost pre + rightCost pre + 4*a+33)
        (rc B ([true,true] ++ (gaps pre ++ signedGaps false (.neg a::gs) k)) []) =
        some (rc B ([true,true] ++ (gaps ((1::pre)++[a]) ++
          signedGaps false gs k)) []) := by
        simpa only [signedGaps,Bool.false_eq_true,ite_false,Nat.add_zero,signed_reserve,
          gaps_append,gaps,List.append_nil,List.nil_append,List.append_assoc,xs,x] using h1
      have h := chain v h1' h2
      have he : (List.replicate (negativeCount gs) 1 ++ ((1::pre)++[a])) ++
          gs.map SignedGap.index =
          (List.replicate (negativeCount gs+1) 1 ++ pre) ++ a::gs.map SignedGap.index := by
        rw [← replicate_ones_snoc]
        simp only [List.append_assoc,List.cons_append,List.nil_append]
      rw [he] at h
      simpa only [repairCost,negativeCount,List.map_cons,SignedGap.index] using h

#print axioms signed_reserve
#print axioms signed_repair
#print axioms repair_double_neg
#print axioms repair_single_neg
end BB6.Agent43.PairedGapSweep
