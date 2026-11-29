import H272DRun

namespace H272PointRLE
open H272Affine H272RankBound H272DRun

/-- Project away the residual clock. The actual map chooses each non-D step. -/
def pointStep (s : State) : Option State :=
  (aStep s.1 s.2).map (fun (a,b,_) => (a,b))

theorem pointStep_sound {s t : State} (h : pointStep s = some t) : Rch s t := by
  rcases s with ⟨a,b⟩
  unfold pointStep at h
  cases hs : aStep a b with
  | none => simp [hs] at h
  | some u =>
    rcases u with ⟨c,d,r⟩
    simp [hs] at h
    subst t
    exact rch_one hs

def pointRun (s : State) : Nat → Option State
  | 0 => some s
  | k+1 => (pointStep s).bind (fun t => pointRun t k)

theorem pointRun_sound {s t : State} {k : Nat} (h : pointRun s k = some t) : Rch s t := by
  induction k generalizing s with
  | zero => cases h; exact rch_refl _
  | succ k ih =>
    simp only [pointRun] at h
    cases hs : pointStep s with
    | none => simp [hs] at h
    | some u => rw [hs] at h; exact rch_trans (pointStep_sound hs) (ih h)

def pointD (s : State) (k : Nat) : Option State :=
  if k = 0 then some s else
    let q := dState s (k-1)
    if 6 ≤ s.1 ∧ q.1+4 ≤ q.2 then some (dState s k) else none

theorem pointD_sound {s t : State} {k : Nat} (h : pointD s k = some t) : Rch s t := by
  cases k with
  | zero => cases h; exact rch_refl _
  | succ k =>
    simp only [pointD,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at h
    split at h
    next hc => cases h; exact d_path_succ _ hc.1 k hc.2
    next => contradiction

/-- Single-point blocks need no affine coefficient arithmetic. Non-D labels
    are only length hints; soundness comes from the actual aStep map. -/
def pointRLE (s : State) : List (Letter × Nat) → Option State
  | [] => some s
  | (l,k)::ls =>
    let next := match l with | .D => pointD s k | _ => pointRun s k
    next.bind fun t => pointRLE t ls

theorem pointRLE_sound {s t : State} {w : List (Letter × Nat)}
    (h : pointRLE s w = some t) : Rch s t := by
  induction w generalizing s with
  | nil => cases h; exact rch_refl _
  | cons c cs ih =>
    rcases c with ⟨l,k⟩
    simp only [pointRLE] at h
    cases hx : (match l with | .D => pointD s k | _ => pointRun s k) with
    | none => simp [hx] at h
    | some u =>
      rw [hx] at h
      have hr : Rch s u := by
        cases l <;> first | exact pointD_sound hx | exact pointRun_sound hx
      exact rch_trans hr (ih h)

#print axioms pointRLE_sound
end H272PointRLE
