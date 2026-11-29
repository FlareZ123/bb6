import H272DRun

namespace H272FlatRLE
open H272Affine H272DRun

structure Block where
  n : Nat
  stride : Nat
  code : List (Letter × Nat)
  deriving Repr

/-- A symbolic block acts on an affine progression, with a closed-form
    checker for runs of D. It checks every repetition with two end guards. -/
def repeatCheckRLE (s : State) (d : Int) (n : Nat) (w : List (Letter × Nat)) : Bool :=
  let p : Line := (⟨s.1,0⟩,⟨s.2,d⟩)
  let q : Line := (⟨s.1,0⟩,⟨s.2+4*d,d⟩)
  checkRLE (n-1) p w == some q

theorem repeat_soundRLE {s : State} {d : Int} {n : Nat} {w : List (Letter × Nat)}
    (h : repeatCheckRLE s d n w = true) : Rch s (advance s 0 d n) := by
  let p : Line := (⟨s.1,0⟩,⟨s.2,d⟩)
  let q : Line := (⟨s.1,0⟩,⟨s.2+4*d,d⟩)
  have hcheck : checkRLE (n-1) p w = some q := beq_iff_eq.mp h
  have hround (j : Nat) (hj : j < n) : Rch (advance s 0 d j) (advance s 0 d (j+1)) := by
    have hh := checkRLE_sound hcheck (i := j) (by omega) (by omega)
    have hp : p.at (j:Int) = advance s 0 d j := by
      simp [p,Line.at,Aff.at,advance,Int.mul_left_comm,Int.mul_comm]
    have hq : q.at (j:Int) = advance s 0 d ((j: Int)+1) := by
      simp [q,Line.at,Aff.at,advance,Int.mul_comm,Int.mul_left_comm]
      simp only [Int.add_mul,Int.mul_add]
      omega
    rw [hp,hq] at hh
    simpa using hh
  have ht : ∀ j : Nat, j ≤ n → Rch s (advance s 0 d j) := by
    intro j
    induction j with
    | zero => simpa [advance] using rch_refl s
    | succ j ih =>
      intro hj
      exact rch_trans (ih (by omega)) (hround j (by omega))
  exact ht n (by omega)

def checkBlock (s : State) (b : Block) : Option State :=
  if b.n = 1 then
    (checkRLE 0 (⟨s.1,0⟩,⟨s.2,0⟩) b.code).map (fun q => q.at 0)
  else if repeatCheckRLE s b.stride b.n b.code then
    some (advance s 0 b.stride b.n)
  else none

theorem checkBlock_sound {s t : State} {b : Block} (h : checkBlock s b = some t) : Rch s t := by
  unfold checkBlock at h
  split at h
  · cases hw : checkRLE 0 (⟨s.1,0⟩,⟨s.2,0⟩) b.code with
    | none => simp [hw] at h
    | some q =>
      simp [hw] at h
      rw [← h]
      have hs := checkRLE_sound hw (i := 0) (by omega) (by omega)
      simpa [Line.at, Aff.at] using hs
  · split at h
    next hr => cases h; exact repeat_soundRLE hr
    next => contradiction

def check (s : State) : List Block → Option State
  | [] => some s
  | b::bs => (checkBlock s b).bind fun t => check t bs

theorem check_sound {s t : State} {bs : List Block} (h : check s bs = some t) : Rch s t := by
  induction bs generalizing s with
  | nil => cases h; exact rch_refl _
  | cons b bs ih =>
    simp only [check] at h
    cases hb : checkBlock s b with
    | none => simp [hb] at h
    | some u =>
      simp [hb] at h
      exact rch_trans (checkBlock_sound hb) (ih h)

#print axioms repeat_soundRLE
#print axioms check_sound
end H272FlatRLE
