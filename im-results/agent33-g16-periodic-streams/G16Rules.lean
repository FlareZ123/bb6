import G16Finite
namespace G16

theorem safe_inner_cert (fuel x z : Nat) (xs : List Nat) (w o : RWord)
    (h : runRWordFast fuel x w = some (z,o)) (hs : Safe xs (rDense o)) :
    Safe (x::xs) (rDense w) := by
  apply safe_cons
  rw [runRWordFast_sound fuel x w z o h]
  exact hs

theorem safe_top_cert (fuel x m u : Nat) (ys : List Nat) (w r : RWord)
    (hr : rSeek w = some (m,u,r)) (ht : topSafe fuel (x+m+u) = some ys)
    (hs : Safe ys (rDense r)) : Safe [x] (rDense w) := by
  have h := rSeek_sound w
  rw [hr] at h
  obtain ⟨pre,hno,hm,hd⟩ := h
  rw [hd]
  apply safe_top x u fuel pre (rDense r) ys hno
  · rw [show (pre.map passiveMass).sum = m from hm]; exact ht
  · exact hs

theorem safe_end_cert (x : Nat) (w : RWord) (hr : rSeek w = none) : Safe [x] (rDense w) := by
  have h := rSeek_sound w
  rw [hr] at h
  exact safe_passive x _ h

end G16
