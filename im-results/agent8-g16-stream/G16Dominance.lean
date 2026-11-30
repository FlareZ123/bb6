import G16OrbitBridge

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace G16Dominance
open G16CountedFamily G16CountedOrbit G16OrbitBridge

/-- Componentwise clock dominance within a fixed encoding family. -/
structure ClockLE (c d : Clock) : Prop where
  round : c.round ≤ d.round
  even : c.even ≤ d.even
  odd : c.odd ≤ d.odd
  cross : c.cross ≤ d.cross
  tail : c.tail ≤ d.tail
  top : c.top ≤ d.top
  ls : c.ls ≤ d.ls
  ls1 : c.ls1 ≤ d.ls1
  ls2 : c.ls2 ≤ d.ls2
  ls3 : c.ls3 ≤ d.ls3
  start : c.start ≤ d.start

theorem zig_mono {c d : Clock} (h : ClockLE c d) (k b : Nat) :
    zigCost c k b ≤ zigCost d k b := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [zigCost,roundCost]
    have := h.round
    omega

theorem pass_mono {c d : Clock} (h : ClockLE c d) (rr : List Nat) :
    passCost c rr ≤ passCost d rr := by
  induction rr with
  | nil => simp only [passCost,crossCost]; have := h.cross; omega
  | cons e rr ih => simp only [passCost,crossCost]; have := h.cross; omega

theorem even_mono {c d : Clock} (h : ClockLE c d) (fam : Bool) (x j : Nat) :
    evenStageCost c fam x j ≤ evenStageCost d fam x j := by
  unfold evenStageCost evenCost
  have hz := zig_mono h (j+pick fam 0 2) (pick fam 1 0)
  have he := h.even
  omega

theorem odd_mono {c d : Clock} (h : ClockLE c d) (fam : Bool) (j : Nat) (rr : List Nat) :
    oddStageCost c fam j rr ≤ oddStageCost d fam j rr := by
  unfold oddStageCost oddCost
  have hz := zig_mono h (j+pick fam 0 2) (pick fam 2 1)
  have hp := pass_mono h rr
  have he := h.odd
  omega

theorem topStage_mono {c d : Clock} (h : ClockLE c d) (fam : Bool) (x j : Nat) :
    topStageCost c fam x j ≤ topStageCost d fam x j := by
  unfold topStageCost topCost
  have hz := zig_mono h (j+pick fam 0 2) (pick fam 1 0)
  have ht := h.top
  omega

theorem lsEven_mono {c d : Clock} (h : ClockLE c d) (fam : Bool) (j : Nat) :
    lsEvenCost c fam j ≤ lsEvenCost d fam j := by
  unfold lsEvenCost lsCost topCost
  have hz := zig_mono h (j+pick fam 0 1) (pick fam 1 0)
  have hl := h.ls
  have ht := h.top
  omega

theorem lsOdd_mono {c d : Clock} (h : ClockLE c d) (fam : Bool) (j : Nat) :
    lsOddCost c fam j ≤ lsOddCost d fam j := by
  cases fam with
  | false =>
    cases j with
    | zero => exact h.ls1
    | succ k =>
      simp only [lsOddCost,Bool.false_eq_true,ite_false,lsCost,oddCost]
      have hz := zig_mono h k 1
      have hl := h.ls
      have ho := h.odd
      omega
  | true =>
    cases j with
    | zero => exact h.ls1
    | succ j =>
      cases j with
      | zero => exact h.ls3
      | succ k =>
        simp only [lsOddCost,ite_true,lsCost,oddCost]
        have hz := zig_mono h k 2
        have hl := h.ls
        have ho := h.odd
        omega

theorem top_mono {c d : Clock} (h : ClockLE c d) (fam : Bool)
    (fuel p : Nat) (rr : List Nat) :
    (clockTop c fam fuel p rr).cost ≤ (clockTop d fam fuel p rr).cost := by
  induction fuel generalizing p rr with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    rw [clockTop,clockTop]
    by_cases h2 : p=2
    · simp [h2]; exact h.ls2
    · by_cases he : p%2=0
      · simp only [h2,he,ite_false,ite_true,addCost]
        exact Nat.add_le_add (lsEven_mono h fam _) (ih _ _)
      · simp only [h2,he,ite_false]
        exact Nat.add_le_add (lsOdd_mono h fam _) (pass_mono h rr)

theorem carry_mono {c d : Clock} (h : ClockLE c d) (fam : Bool)
    (r : Nat) (s rr : List Nat) :
    (clockCarry c fam r s rr).cost ≤ (clockCarry d fam r s rr).cost := by
  induction s generalizing r rr with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    cases t with
    | nil =>
      rw [clockCarry,clockCarry]
      by_cases he : r%2=0
      · simp only [he,ite_true,addCost]
        exact Nat.add_le_add (topStage_mono h fam _ _) (top_mono h fam _ _ _)
      · simp only [he,ite_false]
        exact odd_mono h fam _ _
    | cons q ll =>
      rw [clockCarry,clockCarry]
      by_cases he : r%2=0
      · simp only [he,ite_true,addCost]
        exact Nat.add_le_add (even_mono h fam _ _) (ih _ _)
      · simp only [he,ite_false]
        exact odd_mono h fam _ _

theorem step_mono {c d : Clock} (h : ClockLE c d) (fam : Bool) (s : List Nat) :
    (clockStep c fam s).cost ≤ (clockStep d fam s).cost := by
  cases s with
  | nil => exact Nat.le_refl _
  | cons x t =>
    simp only [clockStep,addCost,tailCost]
    have ht := h.tail
    have hc := carry_mono h fam (x+2) t []
    omega

theorem time_mono {c d : Clock} (h : ClockLE c d) (fam : Bool) (n : Nat) :
    timeAt c fam n ≤ timeAt d fam n := by
  induction n with
  | zero => exact h.start
  | succ n ih => exact Nat.add_le_add ih (step_mono h fam (sAt n))

/-- Componentwise envelope of all Fam1 literal clocks. -/
def upper1 : Clock := ⟨13,28,19,5,230,16,11,7,22,17,842⟩
/-- Componentwise envelope of the two remaining Fam2 literal clocks. -/
def upper2 : Clock := ⟨13,8,21,3,289,9,11,20,34,0,1156⟩
/-- Exact primitive clock of M10 and M13 (the putative worst literal). -/
def slow : Clock := ⟨21,10,11,9,353,11,19,10,47,0,1411⟩

private theorem zig_diff1 (k b : Nat) :
    zigCost upper1 k (b+1)+6*k = zigCost slow k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [zigCost,roundCost,upper1,slow] at *
    omega

private theorem zig_diff2 (k b : Nat) :
    zigCost upper2 k b+8*k = zigCost slow k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [zigCost,roundCost,upper2,slow] at *
    omega

private theorem pass_diff1 (rr : List Nat) :
    passCost upper1 rr + 4*(rr.length+3)=passCost slow rr := by
  induction rr with
  | nil => decide
  | cons e rr ih => simp only [passCost,crossCost,upper1,slow,List.length_cons] at *; omega

private theorem pass_diff2 (rr : List Nat) :
    passCost upper2 rr + 6*(rr.length+3)=passCost slow rr := by
  induction rr with
  | nil => decide
  | cons e rr ih => simp only [passCost,crossCost,upper2,slow,List.length_cons] at *; omega

/-- The extra 2*r potential is essential: a Fam1 even sweep can cost more
    than the corresponding Fam2 sweep on a long left run, but its successor
    carry has enough mass to pay for that difference. -/
private theorem even_diff1 (x j : Nat) (hx : 3≤x) :
    evenStageCost upper1 true x j + 2*(2*j+2) ≤
      evenStageCost slow false x j + 2*(x+j-1) := by
  have hz := zig_diff1 j 0
  change zigCost upper1 j 1+6*j=zigCost slow j 0 at hz
  simp only [evenStageCost,evenCost,pick,Bool.false_eq_true,ite_true,ite_false,Nat.add_zero,upper1,slow]
  rw [show j+2=(j+1)+1 by omega,zigCost,zigCost]
  simp only [roundCost,upper1,slow] at *
  omega

private theorem odd_diff1 (j : Nat) (rr : List Nat) :
    oddStageCost upper1 true j rr + 2*(2*j+3) ≤ oddStageCost slow false j rr := by
  have hz := zig_diff1 j 1
  change zigCost upper1 j 2+6*j=zigCost slow j 1 at hz
  have hp := pass_diff1 rr
  simp only [oddStageCost,oddCost,pick,Bool.false_eq_true,ite_true,ite_false,Nat.add_zero,upper1,slow]
  rw [show j+2=(j+1)+1 by omega,zigCost,zigCost]
  simp only [roundCost,upper1,slow] at *
  omega

private theorem topStage_diff1 (x j : Nat) :
    topStageCost upper1 true x j + 2*(2*j+2) ≤ topStageCost slow false x j := by
  have hz := zig_diff1 j 0
  change zigCost upper1 j 1+6*j=zigCost slow j 0 at hz
  simp only [topStageCost,topCost,pick,Bool.false_eq_true,ite_true,ite_false,Nat.add_zero,upper1,slow]
  rw [show j+2=(j+1)+1 by omega,zigCost,zigCost]
  simp only [roundCost,upper1,slow] at *
  omega

private theorem lsEven_diff1 (j : Nat) :
    lsEvenCost upper1 true j ≤ lsEvenCost slow false j := by
  have hz := zig_diff1 j 0
  change zigCost upper1 j 1+6*j=zigCost slow j 0 at hz
  simp only [lsEvenCost,lsCost,topCost,pick,Bool.false_eq_true,ite_true,ite_false,Nat.add_zero,upper1,slow]
  rw [zigCost]
  simp only [roundCost,upper1,slow] at *
  omega

private theorem lsOdd_diff1 (j : Nat) :
    lsOddCost upper1 true j ≤ lsOddCost slow false j := by
  cases j with
  | zero => decide
  | succ j =>
    cases j with
    | zero => decide
    | succ k =>
      have hz := zig_diff1 k 1
      change zigCost upper1 k 2+6*k=zigCost slow k 1 at hz
      simp only [lsOddCost,Bool.false_eq_true,ite_false,ite_true,lsCost,oddCost,upper1,slow]
      rw [zigCost]
      simp only [roundCost,upper1,slow] at *
      omega

private theorem top_diff1 (fuel p : Nat) (rr : List Nat) :
    (clockTop upper1 true fuel p rr).cost ≤ (clockTop slow false fuel p rr).cost := by
  induction fuel generalizing p rr with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    rw [clockTop,clockTop]
    by_cases h2 : p=2
    · simp [h2,upper1,slow]
    · by_cases he : p%2=0
      · simp only [h2,he,ite_false,ite_true,addCost]
        exact Nat.add_le_add (lsEven_diff1 _) (ih _ _)
      · simp only [h2,he,ite_false]
        have h := lsOdd_diff1 ((p-1)/2)
        have hp := pass_diff1 rr
        omega

private theorem carry_diff1 (r x : Nat) (t rr : List Nat) (hr : 2≤r)
    (hv : Valid (x::t)) :
    (clockCarry upper1 true r (x::t) rr).cost + 2*r ≤
      (clockCarry slow false r (x::t) rr).cost := by
  induction t generalizing r x rr with
  | nil =>
    rw [clockCarry,clockCarry]
    by_cases he : r%2=0
    · simp only [he,ite_true,addCost]
      have h := topStage_diff1 x (r/2-1)
      have ht := top_diff1 (x+r/2) (x+r/2) ((r/2+2)::rr)
      have heq : r=2*(r/2-1)+2 := by omega
      omega
    · simp only [he,ite_false]
      have h := odd_diff1 ((r-3)/2) rr
      have heq : r=2*((r-3)/2)+3 := by omega
      omega
  | cons q ll ih =>
    rw [clockCarry,clockCarry]
    by_cases he : r%2=0
    · simp only [he,ite_true,addCost]
      have hx : 3≤x := hv.1
      have h := even_diff1 x (r/2-1) hx
      have hi := ih (x+r/2-2) q ((r/2+2)::rr) (by omega) hv.2
      have heq : r=2*(r/2-1)+2 := by omega
      have hn : x+(r/2-1)-1=x+r/2-2 := by omega
      rw [hn] at h
      omega
    · simp only [he,ite_false]
      have h := odd_diff1 ((r-3)/2) rr
      have heq : r=2*((r-3)/2)+3 := by omega
      omega

theorem step_diff1 (s : List Nat) (hv : Valid s) (hl : 2≤s.length) :
    (clockStep upper1 true s).cost ≤ (clockStep slow false s).cost := by
  cases s with
  | nil => simp at hl
  | cons x t =>
    cases t with
    | nil => simp at hl
    | cons q ll =>
      have h := carry_diff1 (x+2) q ll [] (by omega) hv.2
      simp only [clockStep,addCost,tailCost,pick,Bool.false_eq_true,ite_true,ite_false,upper1,slow] at *
      omega

-- The two remaining Fam2 clocks have a larger odd constant and ls1 constant,
-- but the excess is dominated by extra rounds or by the pass cost.
private theorem even_diff2 (x j : Nat) :
    evenStageCost upper2 false x j ≤ evenStageCost slow false x j := by
  have hz := zig_diff2 (j+2) 0
  simp only [evenStageCost,evenCost,pick,Bool.false_eq_true,ite_false,Nat.zero_add,upper2,slow] at *
  omega

private theorem odd_diff2 (j : Nat) (rr : List Nat) :
    oddStageCost upper2 false j rr ≤ oddStageCost slow false j rr := by
  have hz := zig_diff2 (j+2) 1
  have hp := pass_diff2 rr
  simp only [oddStageCost,oddCost,pick,Bool.false_eq_true,ite_false,upper2,slow] at *
  omega

private theorem topStage_diff2 (x j : Nat) :
    topStageCost upper2 false x j ≤ topStageCost slow false x j := by
  have hz := zig_diff2 (j+2) 0
  simp only [topStageCost,topCost,pick,Bool.false_eq_true,ite_false,upper2,slow] at *
  omega

private theorem lsEven_diff2 (j : Nat) :
    lsEvenCost upper2 false j ≤ lsEvenCost slow false j := by
  have hz := zig_diff2 (j+1) 0
  simp only [lsEvenCost,lsCost,topCost,pick,Bool.false_eq_true,ite_false,upper2,slow] at *
  omega

private theorem lsOdd_pass_diff2 (j : Nat) (rr : List Nat) :
    lsOddCost upper2 false j+passCost upper2 rr ≤
      lsOddCost slow false j+passCost slow rr := by
  have hp := pass_diff2 rr
  cases j with
  | zero => simp only [lsOddCost,Bool.false_eq_true,ite_false,upper2,slow] at *; omega
  | succ k =>
    have hz := zig_diff2 k 1
    simp only [lsOddCost,Bool.false_eq_true,ite_false,lsCost,oddCost,upper2,slow] at *
    omega

private theorem top_diff2 (fuel p : Nat) (rr : List Nat) :
    (clockTop upper2 false fuel p rr).cost ≤ (clockTop slow false fuel p rr).cost := by
  induction fuel generalizing p rr with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    rw [clockTop,clockTop]
    by_cases h2 : p=2
    · simp [h2,upper2,slow]
    · by_cases he : p%2=0
      · simp only [h2,he,ite_false,ite_true,addCost]
        exact Nat.add_le_add (lsEven_diff2 _) (ih _ _)
      · simp only [h2,he,ite_false]
        exact lsOdd_pass_diff2 _ _

private theorem carry_diff2 (r : Nat) (s rr : List Nat) :
    (clockCarry upper2 false r s rr).cost ≤ (clockCarry slow false r s rr).cost := by
  induction s generalizing r rr with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    cases t with
    | nil =>
      rw [clockCarry,clockCarry]
      by_cases he : r%2=0
      · simp only [he,ite_true,addCost]
        exact Nat.add_le_add (topStage_diff2 _ _) (top_diff2 _ _ _)
      · simp only [he,ite_false]
        exact odd_diff2 _ _
    | cons q ll =>
      rw [clockCarry,clockCarry]
      by_cases he : r%2=0
      · simp only [he,ite_true,addCost]
        exact Nat.add_le_add (even_diff2 _ _) (ih _ _)
      · simp only [he,ite_false]
        exact odd_diff2 _ _

theorem step_diff2 (s : List Nat) :
    (clockStep upper2 false s).cost ≤ (clockStep slow false s).cost := by
  cases s with
  | nil => exact Nat.le_refl _
  | cons x t =>
    have h := carry_diff2 (x+2) t []
    simp only [clockStep,addCost,tailCost,pick,Bool.false_eq_true,ite_false,upper2,slow] at *
    omega

/-- At every valid prefix (including the end of the first hitting step),
    Fam1's envelope is strictly faster even after the one-move delay. -/
theorem time_diff1 (n : Nat) (hs : PrefixSafe n) :
    timeAt upper1 true (n+1)+1 ≤ timeAt slow false (n+1) := by
  induction n with
  | zero =>
    have h := step_diff1 (sAt 0) (atValid 0 hs).1 (atValid 0 hs).2
    simp only [timeAt,upper1,slow] at *
    omega
  | succ n ih =>
    have hpre : PrefixSafe n := fun i hi => hs i (by omega)
    have hi := ih hpre
    have hv := atValid (n+1) hs
    have h := step_diff1 (sAt (n+1)) hv.1 hv.2
    change timeAt upper1 true (n+1) + (clockStep upper1 true (sAt (n+1))).cost + 1 ≤
      timeAt slow false (n+1) + (clockStep slow false (sAt (n+1))).cost
    omega

theorem time_diff2 (n : Nat) : timeAt upper2 false n ≤ timeAt slow false n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.add_le_add ih (step_diff2 (sAt n))

theorem fam1_score_le {c : Clock} (h : ClockLE c upper1) (n D : Nat)
    (hs : PrefixSafe n) (hd : D≤1) :
    timeAt c true (n+1)+1+D ≤ timeAt slow false (n+1)+1 := by
  have h1 := time_mono h true (n+1)
  have h2 := time_diff1 n hs
  omega

theorem fam2_score_le {c : Clock} (h : ClockLE c upper2) (n : Nat) :
    timeAt c false (n+1)+1 ≤ timeAt slow false (n+1)+1 := by
  exact Nat.add_le_add_right (Nat.le_trans (time_mono h false _) (time_diff2 _)) _

#print axioms fam1_score_le
#print axioms fam2_score_le
end G16Dominance
