import H272Affine

namespace H272Nested
open H272Affine H272RankBound

/-- Shift a family of affine states by an integral index. -/
def shifted (p : Line) (d : Nat) : Line :=
  (⟨p.1.at d,p.1.m⟩,⟨p.2.at d,p.2.m⟩)

@[simp] theorem shifted_at (p : Line) (d : Nat) (i : Int) :
    (shifted p d).at i = p.at (i+d) := by
  rcases p with ⟨⟨a,x⟩,⟨b,y⟩⟩
  simp [shifted,Line.at,Aff.at,Int.mul_add]
  constructor <;> omega

/-- A nested certificate is checked on an entire arithmetic progression.
    Repetition need only extend the family's checked interval, independent
    of the number of repetitions. All branches still use exact integer guards. -/
inductive Block where
  | word (w : List Letter)
  | seq (first second : Block)
  | loop (stride count : Nat) (body : Block)
  deriving Repr

def check (n : Nat) (p : Line) : Block → Option Line
  | .word w => wordCheck n p w
  | .seq f g => (check n p f).bind (fun q => check n q g)
  | .loop d k body =>
    if k = 0 then some p
    else if check (n+(k-1)*d) p body == some (shifted p d)
         then some (shifted p (k*d)) else none

theorem check_sound {n : Nat} {p q : Line} {b : Block}
    (h : check n p b = some q) {i : Int} (hi : 0 ≤ i) (hin : i ≤ n) :
    Rch (p.at i) (q.at i) := by
  induction b generalizing n p q i with
  | word w => exact word_sound h hi hin
  | seq f g ihf ihg =>
    simp only [check] at h
    cases hf : check n p f with
    | none => simp [hf] at h
    | some r =>
      rw [hf] at h
      exact rch_trans (ihf hf hi hin) (ihg h hi hin)
  | loop d k body ih =>
    simp only [check] at h
    split at h
    next hz =>
      cases h
      exact rch_refl _
    next hz =>
      split at h
      next hc =>
        have hc' : check (n+(k-1)*d) p body = some (shifted p d) := beq_iff_eq.mp hc
        cases h
        have rounds (j : Nat) (hj : j < k) :
            Rch (p.at (i+(j*d:Nat))) (p.at (i+((j+1)*d:Nat))) := by
          have hmul : j*d ≤ (k-1)*d := Nat.mul_le_mul_right d (by omega)
          have hh := ih hc' (i := i+(j*d:Nat)) (by omega) (by omega)
          rw [shifted_at] at hh
          simpa [Nat.add_mul,Int.natCast_add,Int.natCast_mul,Int.add_assoc] using hh
        have all (j : Nat) (hj : j ≤ k) : Rch (p.at i) (p.at (i+(j*d:Nat))) := by
          induction j with
          | zero => simpa using rch_refl (p.at i)
          | succ j ihj => exact rch_trans (ihj (by omega)) (rounds j (by omega))
        simpa using all k (by omega)
      next => contradiction

/-- One ordinary path witness, with nested loops checked symbolically. -/
def pointCheck (s t : State) (b : Block) : Bool :=
  let p : Line := (⟨s.1,0⟩,⟨s.2,1⟩)
  match check 0 p b with
  | none => false
  | some q => q.at 0 == t

theorem point_sound {s t : State} {b : Block} (h : pointCheck s t b = true) : Rch s t := by
  unfold pointCheck at h
  dsimp only at h
  split at h
  next => contradiction
  next q hq =>
    have ht : q.at 0 = t := beq_iff_eq.mp h
    have hh := check_sound hq (i := 0) (by omega) (by omega)
    rw [ht] at hh
    simpa [Line.at,Aff.at] using hh

#print axioms shifted_at
#print axioms check_sound
#print axioms point_sound
end H272Nested
