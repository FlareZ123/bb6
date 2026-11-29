import BB429CorrectedLeading

namespace BB429.DoubleResonance
open BB429.PrefixSeparation

set_option maxHeartbeats 3000000

/-- Cleared interval endpoints for the corrected normalized polynomial. -/
def correctedLo (R T U t p q : Int) : Int :=
  162*T*T*R*p*p-18*U*U*t*p-3*U*T*R*t*(3*q+1)

def correctedNegHi (R T L t p q : Int) : Int :=
  6*L*L*t*(3*p+1)+9*L*T*R*t*q-18*T*T*R*(3*p+1)^2

/-- Both corrected endpoint bounds, scaled to the exact integer numerator.
    H=A²R and H²=16AJ are the only scale identities used. -/
theorem corrected_interval (R T L U A H J B D c t p q : Int)
    (hR : 64≤R) (hT : 0<T) (hA : 0<A) (hH : 0<H) (hJ : 0<J)
    (ht : 0<t) (hp : t≤p) (hq : 0≤q) (hL : 0≤L) (hU : U≤17*T)
    (hscale : H=A*A*R) (hscale' : H*H=16*A*J)
    (hzl : A*L≤c*T) (hzu : c*T≤A*U)
    (hxl : p*H≤t*B) (hxu : 3*t*B≤(3*p+1)*H)
    (hyl : q*J≤t*D) (hyu : 3*t*D≤(3*q+1)*J) :
    27*A*A*H*correctedLo R T U t p q ≤
      18*t*t*T*T*(correctedMain c B-216*c*D) ∧
    27*A*A*H*correctedNegHi R T L t p q ≤
      18*t*t*T*T*(216*c*D-correctedMain c B) := by
  let S := A*H*J
  let W := 3*t*T
  have hS : 0<S := by dsimp [S]; exact Int.mul_pos (Int.mul_pos hA hH) hJ
  have hW : 0<W := by dsimp [W]; exact Int.mul_pos (Int.mul_pos (by decide) ht) hT
  have hK : 0≤W*S := Int.le_of_lt (Int.mul_pos hW hS)
  have hxl' : 3*T*S*p≤W*A*J*B := by
    have h := Int.mul_le_mul_of_nonneg_left hxl (show 0≤3*T*A*J by repeat (first | omega | apply Int.mul_nonneg))
    dsimp [W,S]; grind +ring
  have hxu' : W*A*J*B≤T*S*(3*p+1) := by
    have h := Int.mul_le_mul_of_nonneg_left hxu (show 0≤T*A*J by repeat (first | omega | apply Int.mul_nonneg))
    dsimp [W,S]; grind +ring
  have hyl' : 3*T*S*q≤W*A*H*D := by
    have h := Int.mul_le_mul_of_nonneg_left hyl (show 0≤3*T*A*H by repeat (first | omega | apply Int.mul_nonneg))
    dsimp [W,S]; grind +ring
  have hyu' : W*A*H*D≤T*S*(3*q+1) := by
    have h := Int.mul_le_mul_of_nonneg_left hyu (show 0≤T*A*H by repeat (first | omega | apply Int.mul_nonneg))
    dsimp [W,S]; grind +ring
  have hzl' : 3*t*S*L≤W*H*J*c := by
    have h := Int.mul_le_mul_of_nonneg_left hzl (show 0≤3*t*H*J by repeat (first | omega | apply Int.mul_nonneg))
    dsimp [W,S]; grind +ring
  have hzu' : W*H*J*c≤3*t*S*U := by
    have h := Int.mul_le_mul_of_nonneg_left hzu (show 0≤3*t*H*J by repeat (first | omega | apply Int.mul_nonneg))
    dsimp [W,S]; grind +ring
  have hpx : W*S≤3*T*S*p := by
    have h := Int.mul_le_mul_of_nonneg_left hp (show 0≤3*T*S by repeat (first | omega | apply Int.mul_nonneg))
    dsimp [W]; grind +ring
  have hq0 : 0≤3*T*S*q := by repeat (first | omega | apply Int.mul_nonneg)
  have hL0 : 0≤3*t*S*L := by repeat (first | omega | apply Int.mul_nonneg)
  have hU' : 3*t*S*U≤17*(W*S) := by
    have h := Int.mul_le_mul_of_nonneg_left hU (show 0≤3*t*S by repeat (first | omega | apply Int.mul_nonneg))
    dsimp [W]; grind +ring
  obtain ⟨hl,hu⟩ := corrected_rectangle R (W*S) (W*A*J*B) (W*A*H*D) (W*H*J*c)
    (3*T*S*p) (T*S*(3*p+1)) (3*T*S*q) (T*S*(3*q+1)) (3*t*S*L) (3*t*S*U)
    hR hK hpx hq0 hL0 hU' hxl' hxu' hyl' hyu' hzl' hzu'
  have hlow : correctedPoly R (W*S) (3*T*S*p) (T*S*(3*q+1)) (3*t*S*U) =
      W*S^3*correctedLo R T U t p q := by
    unfold correctedPoly correctedLo W; grind +ring
  have hhigh : correctedPoly R (W*S) (T*S*(3*p+1)) (3*T*S*q) (3*t*S*L) =
      -(W*S^3*correctedNegHi R T L t p q) := by
    unfold correctedPoly correctedNegHi W; grind +ring
  have hmid : 27*correctedPoly R (W*S) (W*A*J*B) (W*A*H*D) (W*H*J*c) =
      2*W^3*A*H^2*J^3*(correctedMain c B-216*c*D) := by
    unfold correctedPoly correctedMain S
    calc
      _ = 27*W^3*A*H*J^2*(18*(R*A*A)*J*B*B-2*H*J*c*c*B-R*A*(H*H)*c*D) := by grind +ring
      _ = _ := by rw [show R*A*A=H by grind +ring, hscale']; grind +ring
  rw [hlow] at hl
  rw [hhigh] at hu
  have hl' := Int.mul_le_mul_of_nonneg_left hl (show 0≤27*A*A*H by repeat (first | omega | apply Int.mul_nonneg))
  have hu' := Int.mul_le_mul_of_nonneg_left hu (show 0≤27*A*A*H by repeat (first | omega | apply Int.mul_nonneg))
  have hfac : 0<W*S^3 := Int.mul_pos hW (Int.pow_pos hS)
  have heq : (27*A*A*H)*correctedPoly R (W*S) (W*A*J*B) (W*A*H*D) (W*H*J*c) =
      (W*S^3)*(18*t*t*T*T*(correctedMain c B-216*c*D)) := by
    calc
      _ = A*A*H*(27*correctedPoly R (W*S) (W*A*J*B) (W*A*H*D) (W*H*J*c)) := by grind +ring
      _ = _ := by rw [hmid]; dsimp [W,S]; grind +ring
  rw [heq] at hl' hu'
  constructor
  · apply (Int.mul_le_mul_left hfac).mp
    calc
      _ = (27*A*A*H)*(W*S^3*correctedLo R T U t p q) := by grind +ring
      _ ≤ _ := hl'
  · apply (Int.mul_le_mul_left hfac).mp
    calc
      _ = -((27*A*A*H)*(-(W*S^3*correctedNegHi R T L t p q))) := by grind +ring
      _ ≤ -((W*S^3)*(18*t*t*T*T*(correctedMain c B-216*c*D))) := Int.neg_le_neg hu'
      _ = _ := by grind +ring

/-- Four-way finite interval certificate for a common normalized gap g/h.
    All four children must be covered when a rectangle is not separated. -/
def correctedSeparated (R T L U g h : Int) : Nat → Int → Int → Int → Bool
  | 0,t,p,q => decide (9*g*t*t*T*T*R≤h*correctedLo R T U t p q ∨
      9*g*t*t*T*T*R≤h*correctedNegHi R T L t p q)
  | n+1,t,p,q =>
    if 9*g*t*t*T*T*R≤h*correctedLo R T U t p q ∨
       9*g*t*t*T*T*R≤h*correctedNegHi R T L t p q then true
    else correctedSeparated R T L U g h n (4*t) (4*p) (4*q) &&
         correctedSeparated R T L U g h n (4*t) (4*p+1) (4*q) &&
         correctedSeparated R T L U g h n (4*t) (4*p) (4*q+1) &&
         correctedSeparated R T L U g h n (4*t) (4*p+1) (4*q+1)

private theorem one_sign_gap (A H R T t E B g h v F : Int)
    (hA : 0<A) (hH : 0<H) (hT : 0<T) (ht : 0<t) (hh : 0<h) (hE : 0≤E)
    (hscale : H=A*A*R) (hb : 3*B≤4*H)
    (he : F≤E*B) (hinterval : 27*A*A*H*v≤18*t*t*T*T*F)
    (hcert : 9*g*t*t*T*T*R≤h*v)
    (hbudget : 8*E*h<81*H*g) : False := by
  have hs : A*A*H*R=H*H := by grind +ring
  have h1 := Int.mul_le_mul_of_nonneg_left hcert (show 0≤27*A*A*H by repeat (first | omega | apply Int.mul_nonneg))
  have h2 := Int.mul_le_mul_of_nonneg_left hinterval (show 0≤h by omega)
  have h3 := Int.mul_le_mul_of_nonneg_left he (show 0≤18*t*t*T*T*h by repeat (first | omega | apply Int.mul_nonneg))
  have h4 := Int.mul_le_mul_of_nonneg_left hb (show 0≤6*t*t*T*T*E*h by repeat (first | omega | apply Int.mul_nonneg))
  have h5 := Int.mul_lt_mul_of_pos_left hbudget (show 0<3*t*t*T*T*H by repeat (first | omega | apply Int.mul_pos))
  have hle : 243*t*t*T*T*H*H*g≤24*t*t*T*T*E*h*H := by
    calc
      _ = 243*t*t*T*T*(A*A*H*R)*g := by rw [hs]; grind +ring
      _ = (27*A*A*H)*(9*g*t*t*T*T*R) := by grind +ring
      _ ≤ (27*A*A*H)*(h*v) := h1
      _ = h*(27*A*A*H*v) := by grind +ring
      _ ≤ h*(18*t*t*T*T*F) := h2
      _ = (18*t*t*T*T*h)*F := by grind +ring
      _ ≤ (18*t*t*T*T*h)*(E*B) := h3
      _ = (6*t*t*T*T*E*h)*(3*B) := by grind +ring
      _ ≤ (6*t*t*T*T*E*h)*(4*H) := h4
      _ = _ := by grind +ring
  have hlt : 24*t*t*T*T*E*h*H<243*t*t*T*T*H*H*g := by grind +ring
  exact (Int.not_lt_of_ge hle) hlt

private theorem excluded_leaf (R T L U A H J B D c t p q E g h : Int)
    (hR : 64≤R) (hT : 0<T) (hA : 0<A) (hH : 0<H) (hJ : 0<J)
    (ht : 0<t) (hp : t≤p) (hq : 0≤q) (hL : 0≤L) (hU : U≤17*T)
    (hscale : H=A*A*R) (hscale' : H*H=16*A*J)
    (hzl : A*L≤c*T) (hzu : c*T≤A*U)
    (hxl : p*H≤t*B) (hxu : 3*t*B≤(3*p+1)*H)
    (hyl : q*J≤t*D) (hyu : 3*t*D≤(3*q+1)*J)
    (hh : 0<h) (hE : 0≤E) (hb : 3*B≤4*H)
    (he1 : correctedMain c B-216*c*D≤E*B)
    (he2 : 216*c*D-correctedMain c B≤E*B)
    (hbudget : 8*E*h<81*H*g)
    (hg : 9*g*t*t*T*T*R≤h*correctedLo R T U t p q ∨
      9*g*t*t*T*T*R≤h*correctedNegHi R T L t p q) : False := by
  obtain ⟨hl,hu⟩ := corrected_interval R T L U A H J B D c t p q hR hT hA hH hJ ht hp hq hL hU
    hscale hscale' hzl hzu hxl hxu hyl hyu
  rcases hg with hg|hg
  · exact one_sign_gap A H R T t E B g h _ _ hA hH hT ht hh hE hscale hb he1 hl hg hbudget
  · exact one_sign_gap A H R T t E B g h _ _ hA hH hT ht hh hE hscale hb he2 hu hg hbudget

/-- The certificate excludes every pair of finite Cantor words with the
    indicated prefixes, regardless of the unspecified tail digits. -/
theorem correctedSeparated_sound (R T L U A c g h : Int) (n : Nat) (t p q : Int)
    (xs ys : List Bool) (H J B D E : Int)
    (hR : 64≤R) (hT : 0<T) (hA : 0<A) (hH : 0<H) (hJ : 0<J)
    (hh : 0<h) (hE : 0≤E) (hL : 0≤L) (hU : U≤17*T)
    (hscale : H=A*A*R) (hscale' : H*H=16*A*J)
    (hzl : A*L≤c*T) (hzu : c*T≤A*U)
    (ht : 0<t) (hp : t≤p) (hq : 0≤q)
    (hxlen : n≤xs.length) (hylen : n≤ys.length)
    (hX : H=t*4^xs.length) (hY : J=t*4^ys.length)
    (hx : B=normalizedWord p xs) (hy : D=normalizedWord q ys)
    (hb : 3*B≤4*H)
    (he1 : correctedMain c B-216*c*D≤E*B)
    (he2 : 216*c*D-correctedMain c B≤E*B)
    (hbudget : 8*E*h<81*H*g)
    (hcheck : correctedSeparated R T L U g h n t p q=true) : False := by
  induction n generalizing t p q xs ys with
  | zero =>
    simp only [correctedSeparated,decide_eq_true_eq] at hcheck
    have hx' := prefix_bounds t p xs (by omega)
    have hy' := prefix_bounds t q ys (by omega)
    rw [←hx,←hX] at hx'
    rw [←hy,←hY] at hy'
    exact excluded_leaf R T L U A H J B D c t p q E g h hR hT hA hH hJ ht hp hq hL hU
      hscale hscale' hzl hzu hx'.1 hx'.2 hy'.1 hy'.2 hh hE hb he1 he2 hbudget hcheck
  | succ n ih =>
    simp only [correctedSeparated] at hcheck
    split at hcheck
    next hg =>
      have hx' := prefix_bounds t p xs (by omega)
      have hy' := prefix_bounds t q ys (by omega)
      rw [←hx,←hX] at hx'
      rw [←hy,←hY] at hy'
      exact excluded_leaf R T L U A H J B D c t p q E g h hR hT hA hH hJ ht hp hq hL hU
        hscale hscale' hzl hzu hx'.1 hx'.2 hy'.1 hy'.2 hh hE hb he1 he2 hbudget hg
    next hg =>
      cases xs with
      | nil => simp at hxlen
      | cons x xs =>
        cases ys with
        | nil => simp at hylen
        | cons y ys =>
          simp only [List.length_cons,Int.pow_succ] at hX hY hxlen hylen
          rw [normalizedWord_cons] at hx hy
          have hX' : H=4*t*4^xs.length := by grind +ring
          have hY' : J=4*t*4^ys.length := by grind +ring
          have hxn : n≤xs.length := by omega
          have hyn : n≤ys.length := by omega
          simp only [Bool.and_eq_true] at hcheck
          cases x <;> cases y <;> simp [digit] at hx hy <;>
            first
            | exact ih (4*t) (4*p) (4*q) xs ys (by omega) (by omega) (by omega) hxn hyn hX' hY' hx hy hcheck.1.1.1
            | exact ih (4*t) (4*p+1) (4*q) xs ys (by omega) (by omega) (by omega) hxn hyn hX' hY' hx hy hcheck.1.1.2
            | exact ih (4*t) (4*p) (4*q+1) xs ys (by omega) (by omega) (by omega) hxn hyn hX' hY' hx hy hcheck.1.2
            | exact ih (4*t) (4*p+1) (4*q+1) xs ys (by omega) (by omega) (by omega) hxn hyn hX' hY' hx hy hcheck.2

#print axioms corrected_interval
#print axioms correctedSeparated_sound
end BB429.DoubleResonance
