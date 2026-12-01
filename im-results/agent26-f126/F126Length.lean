import F126HeadArithmetic

namespace BB6.Agent26F126Length
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain
open BB6.Agent26F126RightPass BB6.Agent26F126LeftPass
open BB6.Agent26F126Section BB6.Agent26F126Normalized

/-- Charge one separator even to the oldest buffer atom. With this
    convention, the change in mass telescopes over both sweeps. -/
def mass : List Nat → Nat
  | [] => 0
  | n::ns => n+1+mass ns

def bit (b : Bool) : Nat := if b then 1 else 0

private theorem rep_len (P : List Bool) (k : Nat) :
    (rep P k).length = k*P.length := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    rw [rep,List.length_append,ih,Nat.succ_mul]
    omega

@[simp] private theorem ones_len (n : Nat) : (ones n).length = n := by
  simp [ones,rep_len]
@[simp] private theorem zeros_len (n : Nat) : (zeros n).length = n := by
  simp [zeros,rep_len]
@[simp] private theorem pairs_len (n : Nat) : (rep pair n).length = 2*n := by
  simp [rep_len,pair]
  omega

/-- At each short crossing, length + buffer mass increases by exactly
    bit(next mode)-bit(old mode). A nonblank turn contributes three,
    and a blank turn seven, after charging the final phase bit. -/
theorem left_account {m : Bool} {L : List Bool} {ns : List Nat}
    {phase : Bool} {base : List Bool} {buf : List Nat}
    (h : BB6.Agent26F126LeftPass.Pass m L ns phase base buf) :
    base.length + mass buf + bit phase + bit m = L.length + mass ns + 3 ∨
    base.length + mass buf + bit phase + bit m = L.length + mass ns + 7 := by
  induction h with
  | aTurn L n ns => simp [mass,bit,one6,zero4]; omega
  | fTurn L ns => simp [mass,bit,one5,zero4]; omega
  | aBlank n ns => simp [mass,bit,one6]; omega
  | fBlank ns => simp [mass,bit,one5]; omega
  | fOne L ns => simp [mass,bit]; omega
  | step g k odd L n ns phase out buf h ih =>
    cases g <;> cases odd <;>
      simp [mass,bit,Gap.mode,Gap.prefix,Gap.base,Gap.extra] at ih ⊢ <;> omega

/-- Each A right action removes one charged cell; each B action adds one.
    Their alternating signs telescope to the endpoint parity. -/
theorem right_account {phase : Bool} {ns : List Nat} {L out : List Bool}
    (h : BB6.Agent26F126RightPass.Pass phase ns L out) :
    out.length + (bit phase + ns.length)%2 = L.length + mass ns + bit phase := by
  induction h with
  | aNil L => simp [mass,bit]
  | bNil L => simp [mass,bit]
  | aCons n ns L out h ih =>
    simp [mass,bit] at ih ⊢
    omega
  | bCons k ns L out h ih =>
    simp [mass,bit,one3] at ih ⊢
    omega

/-- Every successful ordinary section changes the finite word length by
    exactly 2, 3, 6, or 7, irrespective of how many runs were crossed. -/
theorem section_account {w out : List Bool} (h : Section w out) :
    out.length = w.length+2 ∨ out.length = w.length+3 ∨
    out.length = w.length+6 ∨ out.length = w.length+7 := by
  cases h with
  | even k L phase base out buf hl hr =>
    have H := left_account hl
    have J := right_account hr
    simp [mass,bit,one4] at H J ⊢
    omega
  | odd k L phase base out buf hl hr =>
    have H := left_account hl
    have J := right_account hr
    simp [mass,bit,one3] at H J ⊢
    omega

theorem section_length {w out : List Bool} (h : Section w out) :
    out.length ≤ w.length+7 := by
  have H := section_account h
  omega

private theorem lead_le_len (w : List Bool) : lead w ≤ w.length := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp [lead] <;> omega

private theorem lead_ones' (n : Nat) (L : List Bool) :
    lead (ones n++L) = n+lead L := by
  induction n with
  | zero => simp [ones,rep]
  | succ n ih =>
    change lead (true::(ones n++L)) = n+1+lead L
    rw [lead,ih]
    omega

def interior (w : List Bool) : Nat := w.length-lead w

/-- Normalization may amplify the head by 3/2, but the rest of the tape
    can gain at most ten cells. The estimate is independent of head size. -/
theorem normalized_interior {w v : List Bool} (h : OddNormalized w v) :
    interior v ≤ interior w+10 := by
  have Hw := lead_le_len w
  cases h with
  | direct out h hg =>
    have H := section_length h
    unfold interior
    omega
  | reset out n tail h hn hn10 ho hs =>
    have H := section_length h
    rw [hs] at H
    simp [one3] at H
    obtain ⟨_,hr⟩ := reset_odd_gap n tail hn10 ho
    unfold interior
    simp only [hr,List.append_assoc,lead_ones',List.length_append,ones_len,zeros_len,List.length_cons]
    omega

/-- At the authentic clock-374 root the interior has 15 cells.
    Every completed normalized section adds at most ten more. -/
theorem reach_interior {i : Nat} {w : List Bool} (h : OddReach i w) :
    interior w ≤ 15+10*i := by
  induction h with
  | root => decide
  | step h hs ih =>
    have H := normalized_interior hs
    omega

theorem reach_length {i : Nat} {w : List Bool} (h : OddReach i w) :
    w.length ≤ lead w+15+10*i := by
  have H := reach_interior h
  unfold interior at H
  omega

#print axioms left_account
#print axioms right_account
#print axioms section_account
#print axioms section_length
#print axioms normalized_interior
#print axioms reach_interior
#print axioms reach_length

end BB6.Agent26F126Length
