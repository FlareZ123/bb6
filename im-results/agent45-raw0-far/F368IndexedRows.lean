import Std
namespace F368.IndexedRows
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def checkSlice (a : Array S) (row : S → Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | i, c::cs => match a[i]? with
    | none => false
    | some s => row s c && checkSlice a row (i+1) cs

theorem checkSlice_sound (a : Array S) (row : S → Nat → Bool)
    (cs : List Nat) (i j : Nat) (s : S)
    (h : checkSlice a row i cs = true) (hj : j < cs.length)
    (hs : a[i+j]? = some s) : ∃ c, row s c = true := by
  induction cs generalizing i j with
  | nil => simp at hj
  | cons c cs ih =>
    simp only [checkSlice] at h
    cases he : a[i]? with
    | none => simp [he] at h
    | some t =>
      simp only [he,Bool.and_eq_true] at h
      cases j with
      | zero =>
        simp only [Nat.add_zero,he,Option.some.injEq] at hs
        subst t
        exact ⟨c,h.1⟩
      | succ j =>
        apply ih (i+1) j h.2 (by simp at hj; omega)
        rw [show i+1+j=i+(j+1) by omega]
        exact hs

theorem checkSlice_append (a : Array S) (row : S → Nat → Bool)
    (xs ys : List Nat) (i : Nat) :
    checkSlice a row i (xs++ys) =
      (checkSlice a row i xs && checkSlice a row (i+xs.length) ys) := by
  induction xs generalizing i with
  | nil => simp [checkSlice]
  | cons x xs ih =>
    simp only [List.cons_append,checkSlice,List.length_cons]
    cases he : a[i]? with
    | none => simp
    | some s =>
      rw [ih,show i+1+xs.length=i+(xs.length+1) by omega]
      exact (Bool.and_assoc _ _ _).symm

def checkChunks (a : Array S) (row : S → Nat → Bool) : Nat → List (List Nat) → Bool
  | _,[] => true
  | i,c::cs => checkSlice a row i c && checkChunks a row (i+c.length) cs

theorem checkChunks_cons {a : Array S} {row : S → Nat → Bool}
    {i : Nat} {c : List Nat} {cs : List (List Nat)}
    (h1 : checkSlice a row i c = true)
    (h2 : checkChunks a row (i+c.length) cs = true) :
    checkChunks a row i (c::cs) = true := by
  simp [checkChunks,h1,h2]

theorem checkChunks_flatten (a : Array S) (row : S → Nat → Bool)
    (cs : List (List Nat)) (i : Nat) :
    checkChunks a row i cs = checkSlice a row i cs.flatten := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [checkChunks,List.flatten_cons,checkSlice_append,ih]

theorem checkChunks_sound (a : Array S) (row : S → Nat → Bool)
    (cs : List (List Nat)) (h : checkChunks a row 0 cs = true)
    (hlen : a.size = cs.flatten.length) (s : S) (hs : s ∈ a.toList) :
    ∃ c, row s c = true := by
  have hm := Array.mem_toList_iff.mp hs
  obtain ⟨j,hj,he⟩ := Array.mem_iff_getElem.mp hm
  rw [checkChunks_flatten] at h
  apply checkSlice_sound a row cs.flatten 0 j s h (hlen ▸ hj)
  simp only [Nat.zero_add]
  exact Array.getElem?_eq_some_iff.mpr ⟨hj,he⟩

def unpack9 : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,c => (c % 512)::unpack9 n (c / 512)

theorem unpack9_length (n c : Nat) : (unpack9 n c).length=n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [unpack9,ih]

#print axioms checkChunks_sound
#print axioms unpack9_length
end F368.IndexedRows
