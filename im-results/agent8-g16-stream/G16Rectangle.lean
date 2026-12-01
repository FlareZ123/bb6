import G16MassBridge

namespace G16Rectangle
open Agent27.G16 G16MassBridge

/-- Fixed width, with the outgoing signal retained. -/
def row : List Nat → Signal → Option (List Nat × Signal)
  | [],e => some ([],e)
  | x::xs,e => do
    let (y,z) ← uniformOrd x e
    let (ys,f) ← row xs z
    pure (y::ys,f)

def rows : List Signal → List Nat → Option (List Nat × List Signal)
  | [],xs => some (xs,[])
  | e::es,xs => do
    let (ys,z) ← row xs e
    let (zs,out) ← rows es ys
    pure (zs,z::out)

theorem rows_nil (w : List Signal) : rows w []=some ([],w) := by
  induction w with
  | nil => rfl
  | cons e es ih => simp [rows,row,ih]

/-- Fubini identity for the causal rectangle. Failure in either traversal
means a local undefined update; the other traversal must also fail. -/
theorem rows_cons (w : List Signal) (x : Nat) (xs : List Nat) :
    rows w (x::xs) = (do
      let (y,out) ← runUniform x w
      let (ys,z) ← rows out xs
      pure (y::ys,z)) := by
  induction w generalizing x xs with
  | nil => rfl
  | cons e es ih =>
    cases hu : uniformOrd x e with
    | none => simp [rows,row,runUniform,hu]
    | some p =>
      rcases p with ⟨y,z⟩
      cases hr : row xs z with
      | none =>
        cases hrun : runUniform y es with
        | none => simp [rows,row,runUniform,hu,hr,hrun]
        | some q =>
          rcases q with ⟨t,ts⟩
          simp [rows,row,runUniform,hu,hr,hrun]
      | some q =>
        rcases q with ⟨ys,f⟩
        cases hrun : runUniform y es with
        | none => simp [rows,row,runUniform,hu,hr,ih,hrun]
        | some p =>
          rcases p with ⟨t,ts⟩
          cases hrows : rows ts ys with
          | none => simp [rows,row,runUniform,hu,hr,ih,hrun,hrows]
          | some q =>
            rcases q with ⟨us,fs⟩
            simp [rows,row,runUniform,hu,hr,ih,hrun,hrows]

theorem rows_columns (w : List Signal) (xs : List Nat) :
    rows w xs=columns xs w := by
  induction xs generalizing w with
  | nil => simpa [columns] using rows_nil w
  | cons x xs ih =>
    rw [rows_cons]
    simp only [columns]
    cases h : runUniform x w with
    | none => simp
    | some p =>
      rcases p with ⟨y,out⟩
      simp [ih out]

theorem row_quiet (xs : List Nat) : row xs .quiet=some (xs,.quiet) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [row,uniformOrd,ih]

theorem row_add (x n : Nat) (xs : List Nat) :
    row (x::xs) (.add n)=some ((x+n)::xs,.quiet) := by
  simp [row,uniformOrd,row_quiet]

theorem row_length (xs ys : List Nat) (e z : Signal)
    (h : row xs e=some (ys,z)) : xs.length=ys.length := by
  induction xs generalizing ys e z with
  | nil => simp [row] at h; simp [h.1]
  | cons x xs ih =>
    cases hu : uniformOrd x e with
    | none => simp [row,hu] at h
    | some p =>
      rcases p with ⟨y,f⟩
      cases hr : row xs f with
      | none => simp [row,hu,hr] at h
      | some q =>
        rcases q with ⟨ts,g⟩
        simp [row,hu,hr] at h
        obtain ⟨rfl,rfl⟩ := h
        simpa using ih ts f g hr

theorem row_zero_safe (k p : Nat) (hk : p<k) (hs : NonhitP p) :
    ∃ j, row (List.replicate k 0) (.carry p)=
      some (top k p++List.replicate j 0,.quiet) := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    have hp := nonhit_positive p hs
    by_cases he : p%2=0
    · obtain ⟨j,hj⟩ := ih (p/2-1) (by omega) (nonhit_half p hs he)
      refine ⟨j,?_⟩
      simp [List.replicate_succ,row,uniformOrd,show p≠0 by omega,he,hj,top]
    · cases k with
      | zero => omega
      | succ k =>
        refine ⟨k,?_⟩
        have h1 : (p+7)/2=(p+1)/2+3 := by omega
        simp [List.replicate_succ,row,uniformOrd,show p≠0 by omega,he,row_quiet,top,h1]

theorem row_zero_hit (k p : Nat) (hk : p<k)
    (hs : ∃ n : Nat,p+2=2^n) :
    row (List.replicate k 0) (.carry p)=none := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    by_cases hz : p=0
    · simp [List.replicate_succ,row,uniformOrd,hz]
    · have hp : 0<p := by omega
      by_cases he : p%2=0
      · have hh := ih (p/2-1) (by omega) ((half_power_iff p hp he).mp hs)
        simp [List.replicate_succ,row,uniformOrd,hz,he,hh]
      · obtain ⟨n,hn⟩ := hs
        exact False.elim (odd_nonhit p he n hn)

theorem row_single_carry (x c k : Nat) :
    row (x::List.replicate k 0) (.carry c)=
    row (List.replicate (k+1) 0) (.carry (x+c)) := by
  simp [row,uniformOrd,List.replicate_succ]

/-- Safe source stack agrees with a sufficiently padded rectangular row.
The existential zero padding is determined by length preservation. -/
theorem row_pad_safe (s : List Nat) (e : Signal) (k : Nat)
    (hv : Valid s) (hs : DriveSafe s e) (hk : s.sum+signalMass e<k) :
    ∃ j, row (s++List.replicate k 0) e =
      some ((drive e s).1++List.replicate j 0,.quiet) := by
  induction s generalizing e with
  | nil => exact False.elim hv
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases e with
      | quiet => exact ⟨k,by simp [drive,row_quiet]⟩
      | add n => exact ⟨k,by simp [drive,row_add]⟩
      | carry c =>
        have hp : NonhitP (x+c) := hs _ rfl
        have hh : x+c<k+1 := by simp [signalMass] at hk; omega
        obtain ⟨j,hj⟩ := row_zero_safe (k+1) (x+c) hh hp
        rw [top_fuel_stable (k+1) (x+c) (x+c) (by omega) (Nat.le_refl _) hp] at hj
        exact ⟨j,by simpa [drive,row_single_carry] using hj⟩
    | cons y ys =>
      have hval : 2≤x ∧ Valid (y::ys) := hv
      have hsafe : DriveSafe (y::ys) (ordinary x e).2 := by
        intro p hp
        apply hs p
        rw [drive_cons]
        exact hp
      have hm := ordinary_mass x e hval.1
      have hb : (y::ys).sum+signalMass (ordinary x e).2<k := by
        simp only [List.sum_cons] at hk ⊢
        omega
      obtain ⟨j,hj⟩ := ih (ordinary x e).2 hval.2 hsafe hb
      refine ⟨j,?_⟩
      rw [drive_cons]
      rw [List.cons_append,row,uniformOrd_agree x e hval.1]
      change (row ((y::ys)++List.replicate k 0) (ordinary x e).2).bind _ = _
      rw [hj]
      rfl

theorem row_pad_hit (s : List Nat) (e : Signal) (k : Nat)
    (hv : Valid s) (hh : ∃ p n : Nat,(drive e s).2=some p ∧ p+2=2^n)
    (hk : s.sum+signalMass e<k) :
    row (s++List.replicate k 0) e=none := by
  induction s generalizing e with
  | nil => exact False.elim hv
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases e with
      | quiet => simp [drive] at hh
      | add n => simp [drive] at hh
      | carry c =>
        obtain ⟨p,n,hp,hn⟩ := hh
        have he : x+c=p := Option.some.inj hp
        have hpk : x+c<k+1 := by simp [signalMass] at hk; omega
        have h := row_zero_hit (k+1) (x+c) hpk ⟨n,by simpa [he] using hn⟩
        simpa [row_single_carry] using h
    | cons y ys =>
      have hval : 2≤x ∧ Valid (y::ys) := hv
      have hhit : ∃ p n : Nat,(drive (ordinary x e).2 (y::ys)).2=some p ∧ p+2=2^n := by
        simpa only [drive_cons] using hh
      have hm := ordinary_mass x e hval.1
      have hb : (y::ys).sum+signalMass (ordinary x e).2<k := by
        simp only [List.sum_cons] at hk ⊢
        omega
      have h := ih (ordinary x e).2 hval.2 hhit hb
      rw [List.cons_append,row,uniformOrd_agree x e hval.1]
      change (row ((y::ys)++List.replicate k 0) (ordinary x e).2).bind _ = _
      rw [h]
      rfl

#print axioms rows_columns
#print axioms row_pad_safe
#print axioms row_pad_hit
end G16Rectangle
