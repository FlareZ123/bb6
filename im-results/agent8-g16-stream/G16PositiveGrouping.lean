import OrbitInvariant
import CarryStream
import G16CanonicalSuffix

namespace G16PositiveGrouping
open Agent27.G16

/-- Strengthen the existing Valid invariant: all ordinary digits of the
    authentic safe orbit are at least three. The dynamic top may be one. -/
def Valid3 : List Nat → Prop
  | [] => False
  | [a] => 1≤a
  | a::b::xs => 3≤a ∧ Valid3 (b::xs)

theorem valid3_cons (a : Nat) (xs : List Nat) (ha : 3≤a) (hv : Valid3 xs) :
    Valid3 (a::xs) := by
  cases xs with
  | nil => exact False.elim hv
  | cons b bs => exact ⟨ha,hv⟩

theorem top_valid3 (fuel p : Nat) (hf : p≤fuel) (hp : NonhitP p) :
    Valid3 (top fuel p) := by
  induction fuel generalizing p with
  | zero =>
    have hpos := nonhit_positive p hp
    omega
  | succ f ih =>
    have hpos := nonhit_positive p hp
    by_cases he : p%2=0
    · have hp2 := hp 2
      have hp4 : 4≤p := by simp at hp2; omega
      have h := ih (p/2-1) (by omega) (nonhit_half p hp he)
      simp only [top,if_pos he]
      exact valid3_cons _ _ (by omega) h
    · simp [top,he,Valid3] <;> omega

theorem carry_valid3 (xs : List Nat) (r : Nat) (hv : Valid3 xs)
    (hr : 3≤r) (hs : CarrySafe r xs) :
    Valid3 (carrySource r xs) := by
  induction xs generalizing r with
  | nil => exact False.elim hv
  | cons a ys ih =>
    cases ys with
    | nil =>
      have ha : 1≤a := hv
      by_cases he : r%2=0
      · have hp : NonhitP (a+r/2) := hs _ (by simp [carryPSource,he])
        simp only [carrySource,if_pos he]
        exact valid3_cons _ _ (by omega) (top_valid3 _ _ (by omega) hp)
      · simp [carrySource,he,Valid3] <;> omega
    | cons b zs =>
      have ha : 3≤a ∧ Valid3 (b::zs) := hv
      by_cases he : r%2=0
      · have hs' : CarrySafe (a+r/2-2) (b::zs) := by
          intro p hp
          exact hs p (by simpa [carryPSource,he] using hp)
        have h := ih (a+r/2-2) ha.2 (by omega) hs'
        simp only [carrySource,if_pos he]
        exact valid3_cons _ _ (by omega) h
      · simp only [carrySource,if_neg he]
        exact valid3_cons _ _ (by omega) (valid3_cons _ _ (by omega) ha.2)

theorem source_valid3 (a b : Nat) (xs : List Nat) (hv : Valid3 (a::b::xs))
    (hs : Safe (a::b::xs)) : Valid3 (sourceStep (a::b::xs)) := by
  have ha : 3≤a ∧ Valid3 (b::xs) := hv
  exact carry_valid3 _ _ ha.2 (by omega) hs

theorem orbit_valid3 (n : Nat) (hs : ∀ i<n, Safe (sourceOrbit i)) :
    Valid3 (sourceOrbit n) := by
  induction n with
  | zero => simp [sourceOrbit, Valid3]
  | succ n ih =>
    have hpre : ∀ i<n, Safe (sourceOrbit i) := fun i hi => hs i (by omega)
    have hv := ih hpre
    have hl := (orbit_valid_mass n hpre).2.1
    have hsafe := hs n (by omega)
    cases h : sourceOrbit n with
    | nil => rw [h] at hl; simp at hl
    | cons a ys =>
      cases ys with
      | nil => rw [h] at hl; simp at hl
      | cons b xs =>
        rw [h] at hv hsafe
        simp only [sourceOrbit,h]
        exact source_valid3 _ _ _ hv hsafe

/-- All natural active signals are at least two, equivalently all signed
    carry offsets are nonnegative. Passive and quiet signals are allowed. -/
def GoodSignal : Signal → Prop
  | .carry c => 2≤c
  | _ => True

theorem ordinary_good (x : Nat) (e : Signal) (hx : 3≤x) (he : GoodSignal e) :
    3≤(ordinary x e).1 ∧ GoodSignal (ordinary x e).2 := by
  cases e with
  | quiet => exact ⟨hx,trivial⟩
  | add n => simp [ordinary,GoodSignal]; omega
  | carry c =>
    have hc : 2≤c := he
    simp only [ordinary]
    by_cases h : (x+c-2)%2=0
    · simp [h,GoodSignal]; omega
    · simp [h,GoodSignal]; omega

theorem runOrd_good (w : List Signal) (x : Nat) (hx : 3≤x)
    (hw : ∀ e∈w, GoodSignal e) :
    3≤(runOrd x w).1 ∧ ∀ e∈(runOrd x w).2, GoodSignal e := by
  induction w generalizing x with
  | nil => exact ⟨hx,by simp [runOrd]⟩
  | cons e es ih =>
    have h := ordinary_good x e hx (hw e (by simp))
    have ht := ih (ordinary x e).1 h.1 (fun z hz => hw z (List.mem_cons_of_mem _ hz))
    refine ⟨ht.1,?_⟩
    intro z hz
    simp only [runOrd,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact h.2
    · exact ht.2 _ hz

def signalMass : Signal → Nat
  | .quiet => 0
  | .add a => a
  | .carry c => c+4

theorem passive_block (bs : List Nat) (x : Nat) :
    runOrd x (bs.map Signal.add) = (x+bs.sum,List.replicate bs.length Signal.quiet) := by
  induction bs generalizing x with
  | nil => simp [runOrd]
  | cons b bs ih =>
    simp [runOrd,ordinary,ih,List.replicate_succ,Nat.add_assoc]

/-- Exact source-compatible grouping: all preceding passive mass goes
    into s, and the final carry uses the grouped arithmetic map. -/
theorem grouped_source (bs : List Nat) (c x : Nat) (hc : 2≤c) :
    (runOrd x (bs.map Signal.add ++ [.carry c])).1 =
      G16Period.active (bs.sum+c-2) x ∧
    (isCarry (ordinary (x+bs.sum) (.carry c)).2,
     signalMass (ordinary (x+bs.sum) (.carry c)).2) =
      G16CanonicalSuffix.emit (bs.sum+c-2) x := by
  rw [runOrd_append,passive_block]
  have hr : x+bs.sum+c-2=x+(bs.sum+c-2) := by omega
  simp only [runOrd,ordinary,hr,G16Period.active,G16CanonicalSuffix.emit]
  split <;> simp [isCarry,signalMass] <;> omega

#print axioms top_valid3
#print axioms carry_valid3
#print axioms orbit_valid3
#print axioms runOrd_good
#print axioms grouped_source
end G16PositiveGrouping
