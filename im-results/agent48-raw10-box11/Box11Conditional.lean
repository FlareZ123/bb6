import Box11Join

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent48Box11Conditional
open BB6Coverage BB6.Agent48Box12 BB6.Agent48PackedFinite BB6.Agent48Box11Branch
open BB6.Agent49Box (Box Fits)
open BB6.Agent49Box6 (index code decode code_ok fromCodes)

/-- All remaining obligations refer to the same arbitrary source machine. -/
def ResidualH (B : Nat) (rs : List (Array Nat)) (m : Machine) : Prop :=
  ∀ ds ∈ rs, compatible (fromCodes ds) m → DecidedBelow B m

def conditionalExt (rows : List NeverRow) (rs : List (Array Nat)) (p : PartialMachine) : Bool :=
  ext rows p || rs.any (fun ds => refines p (fromCodes ds))

theorem conditionalExt_sound (rows : List NeverRow) (rs : List (Array Nat))
    (B : Nat) (m : Machine) (hr : ResidualH B rs m)
    (p : PartialMachine) (h : conditionalExt rows rs p = true)
    (hp : compatible p m) : DecidedBelow B m := by
  by_cases hn : ext rows p = true
  · exact ext_sound rows B p hn m hp
  · have hh : rs.any (fun ds => refines p (fromCodes ds)) = true := by
      simpa [conditionalExt,hn] using h
    obtain ⟨ds,hds,hc⟩ := List.any_eq_true.mp hh
    exact hr ds hds (refines_sound hc m hp)

/-- The only conditional leaf is external. All built-in checks retain
    their original source semantics. -/
theorem pleaf_sound_at (B : Nat) (ext : PartialMachine → Bool)
    (m : Machine) (hExt : ∀ p, ext p = true → compatible p m → DecidedBelow B m)
    (p : PartialMachine) (w : Witness) (h : pleaf B ext p w = true)
    (hp : compatible p m) : DecidedBelow B m := by
  cases w with
  | external => exact hExt p h hp
  | halt n =>
    exact pleaf_sound B (fun _ => false) (by intro p h; contradiction) p (.halt n) h m hp
  | last n =>
    exact pleaf_sound B (fun _ => false) (by intro p h; contradiction) p (.last n) h m hp
  | ray r e n k =>
    exact pleaf_sound B (fun _ => false) (by intro p h; contradiction) p (.ray r e n k) h m hp
  | total =>
    exact pleaf_sound B (fun _ => false) (by intro p h; contradiction) p .total h m hp
  | ngram c =>
    exact pleaf_sound B (fun _ => false) (by intro p h; contradiction) p (.ngram c) h m hp
  | far r d c =>
    exact pleaf_sound B (fun _ => false) (by intro p h; contradiction) p (.far r d c) h m hp

theorem fastTree_sound_at (B : Nat) (ext : PartialMachine → Bool)
    (m : Machine) (hExt : ∀ p, ext p = true → compatible p m → DecidedBelow B m)
    (domain : Box Slot Transition) (fuel : Nat) (cs : Array Nat) (tree : Tree)
    (hs : cs.size=12) (h : fastTree B ext domain fuel cs tree = true)
    (hm : Fits domain m) (hp : compatible (fromCodes cs) m) : DecidedBelow B m := by
  induction fuel generalizing cs tree with
  | zero => simp [fastTree] at h
  | succ fuel ih =>
    cases tree with
    | leaf w => exact pleaf_sound_at B ext m hExt _ w h hp
    | split s kids =>
      have hh := List.all_eq_true.mp h (m s) (hm s)
      cases hk : kids[code (m s)]? with
      | none => simp [hk] at hh
      | some child =>
        rw [hk] at hh
        apply ih (setCode cs s (m s)) child (by simpa [setCode] using hs) hh
        rw [fromCodes_set cs hs]
        exact compatible_refine _ m s hp

structure CondBoundRow (B : Nat) (rs : List (Array Nat)) where
  cs : Array Nat
  bound : ∀ m, Fits BB6.Agent48Box11.baseBox m → compatible (fromCodes cs) m →
    ResidualH B rs m → DecidedBelow B m

def condJoinCheck {B : Nat} {rs : List (Array Nat)}
    (cs : Array Nat) (s : Slot) (rows : Array (CondBoundRow B rs)) : Bool :=
  (List.range 25).all fun v => match rows[v]? with
  | none => false
  | some r => decide (r.cs = cs.setIfInBounds (index s) v)

theorem condJoinRows_sound {B : Nat} {rs : List (Array Nat)}
    (cs : Array Nat) (s : Slot) (rows : Array (CondBoundRow B rs))
    (hs : cs.size = 12) (h : condJoinCheck cs s rows = true)
    (m : Machine) (hm : Fits BB6.Agent48Box11.baseBox m) (hp : compatible (fromCodes cs) m)
    (hr : ResidualH B rs m) : DecidedBelow B m := by
  have hc := code_ok (m s)
  have hh := List.all_eq_true.mp h (code (m s)) (List.mem_range.mpr hc.1)
  cases hz : rows[code (m s)]? with
  | none => simp [hz] at hh
  | some r =>
    rw [hz] at hh
    have he : r.cs = setCode cs s (m s) := of_decide_eq_true hh
    apply r.bound m hm _ hr
    rw [he,fromCodes_set cs hs]
    exact compatible_refine _ m s hp

#print axioms conditionalExt_sound
#print axioms fastTree_sound_at
#print axioms condJoinRows_sound
end BB6.Agent48Box11Conditional
