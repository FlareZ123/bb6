import G16BoundedPeriods

namespace G16BoundedPeriods

/-- Exact grouped signal transduction. The pending mass is the sum of
    passive emissions since the preceding active emission. A trace is
    built from the left, so its last input can be inverted directly. -/
inductive Run (x0 a0 : Int) : List Nat → List Bool → List Nat → Int → Int → Prop
  | nil : Run x0 a0 [] [] [] x0 a0
  | even {us : List Nat} {es : List Bool} {vs : List Nat} {x a y : Int} {u v : Nat}
      (h : Run x0 a0 us es vs x a) (hu : 5≤u)
      (hy : 2*y=x+(u:Int)-2) (hv : (v:Int)=a+x+(u:Int)-y) :
      Run x0 a0 (us++[u]) (es++[false]) (vs++[v]) y 0
  | odd {us : List Nat} {es : List Bool} {vs : List Nat} {x a y b : Int} {u : Nat}
      (h : Run x0 a0 us es vs x a) (hu : 5≤u)
      (hy : 2*y=x+(u:Int)+3) (hb : b=a+x+(u:Int)-y) :
      Run x0 a0 (us++[u]) (es++[true]) vs y b

theorem path_snoc {x y : Int} {us : List Nat} {es : List Bool}
    (h : Path x us es y) (u : Nat) (e : Bool) (z : Int)
    (he : 2*z=y+(u:Int)-2+5*(if e then 1 else 0)) :
    Path x (us++[u]) (es++[e]) z := by
  induction h with
  | nil x => exact Path.cons he (Path.nil z)
  | @cons x y v u' us e' es hh ht ih =>
    exact Path.cons hh (ih he)

theorem Run.toPath {x0 a0 x a : Int} {us : List Nat} {es : List Bool} {vs : List Nat}
    (h : Run x0 a0 us es vs x a) : Path x0 us es x := by
  induction h with
  | nil => exact Path.nil x0
  | even h hu hy hv ih => exact path_snoc ih _ false _ (by simpa using hy)
  | odd h hu hy hb ih => exact path_snoc ih _ true _ (by simp; omega)

theorem Run.good {x0 a0 x a : Int} {us : List Nat} {es : List Bool} {vs : List Nat}
    (h : Run x0 a0 us es vs x a) (hx : 0≤x0) (ha : 0≤a0) : 0≤x ∧ 0≤a := by
  induction h with
  | nil => exact ⟨hx,ha⟩
  | even h hu hy hv ih => omega
  | odd h hu hy hb ih => omega

theorem Run.pending_bound {x a : Int} {us : List Nat} {es : List Bool} {vs : List Nat}
    (h : Run 0 0 us es vs x a) (ha : 0<a) : x-3≤a := by
  cases h with
  | nil => omega
  | even h hu hy hv => omega
  | odd h hu hy hb =>
    have hp := h.good (by decide) (by decide)
    omega

theorem Run.length_le {x0 a0 x a : Int} {us : List Nat} {es : List Bool} {vs : List Nat}
    (h : Run x0 a0 us es vs x a) : vs.length≤us.length := by
  induction h with
  | nil => simp
  | even h hu hy hv ih => simpa using ih
  | odd h hu hy hb ih => simp; omega

theorem Run.full_pending {x0 x a : Int} {us : List Nat} {es : List Bool} {vs : List Nat}
    (h : Run x0 0 us es vs x a) (hl : vs.length=us.length) : a=0 := by
  cases h with
  | nil => rfl
  | even h hu hy hv => rfl
  | odd h hu hy hb =>
    have hp := h.length_le
    simp at hl
    omega

theorem snoc_inj {α : Type} {xs ys : List α} {a b : α}
    (h : xs++[a]=ys++[b]) : xs=ys ∧ a=b := by
  have hr := congrArg List.reverse h
  simp at hr
  exact ⟨hr.2,hr.1⟩

theorem Run.full_last {us : List Nat} {es : List Bool} {vs : List Nat} {x a : Int}
    (h : Run 0 0 us es vs x a) (hl : vs.length=us.length)
    (M : Nat) (hx : x=(M:Int)-2) (hM : 6≤M) :
    ∃ pre, vs=pre++[M] := by
  cases h with
  | nil => omega
  | @even us es vs x a y u v h hu hy hv =>
    have hlen : vs.length=us.length := by simpa using hl
    have ha := h.full_pending hlen
    have hvM : v=M := by omega
    exact ⟨vs,by simp [hvM]⟩
  | odd h hu hy hb =>
    have hp := h.length_le
    simp at hl
    omega

/-- Invert a trailing constant phase at the settled all-pass state. Either
    it was a completely ordinary constant emission, which can be removed,
    or it was preceded by nonzero passive mass, in which case the final
    grouped output overshoots by at least M-5. -/
theorem Run.pop_constant {us ps vs : List Nat} {es : List Bool} {x a : Int}
    (h : Run 0 0 us es vs x a) (M : Nat) (hM : 6≤M)
    (hu : us=ps++[M]) (hx : x=(M:Int)-2) (ha : a=0) :
    (∃ es' vs', Run 0 0 ps es' vs' ((M:Int)-2) 0 ∧ vs=vs'++[M]) ∨
    (∃ (pre : List Nat) (v : Nat), vs=pre++[v] ∧ 2*(M:Int)-5≤(v:Int)) := by
  cases h with
  | nil => simp at hu
  | @even us es vs x a y u v h hmin hy hv =>
    obtain ⟨hps,hum⟩ := snoc_inj hu
    subst ps
    subst u
    have hstate : x=(M:Int)-2 := by omega
    have hgood := h.good (by decide) (by decide)
    by_cases hz : a=0
    · left
      have hm : v=M := by omega
      exact ⟨es,vs,by simpa [hstate,hz] using h,by simp [hm]⟩
    · right
      have hp := h.pending_bound (by omega)
      exact ⟨vs,v,rfl,by omega⟩
  | odd h hmin hy hb =>
    have hg := h.good (by decide) (by decide)
    omega

/-- Canonical finite prefix: the last entry, when present, is not the
    constant-tail value. -/
def Trimmed (p : List Nat) (M : Nat) : Prop := ∀ xs, p≠xs++[M]

theorem trimmed_nil (M : Nat) : Trimmed [] M := by intro xs h; simp at h

theorem trimmed_five (M : Nat) (hM : 6≤M) : Trimmed [5] M := by
  intro xs h
  obtain ⟨_,hm⟩ := snoc_inj (xs:=[]) (ys:=xs) h
  omega

theorem rep_snoc (M n : Nat) : List.replicate (n+1) M=List.replicate n M++[M] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change M::List.replicate (n+1) M = (M::List.replicate n M)++[M]
    rw [ih]
    rfl

theorem padded_snoc (p : List Nat) (M n : Nat) :
    p++List.replicate (n+1) M=(p++List.replicate n M)++[M] := by
  rw [rep_snoc,List.append_assoc]

/-- Finite prefix decrease or a final overshoot. No approximation or
    iteration cutoff is used: the witness is any finite exact path that
    reaches the settled all-pass state. -/
theorem descend_or_overshoot (p q : List Nat) (M n k : Nat) (es : List Bool)
    (hM : 6≤M) (ht : Trimmed q M)
    (h : Run 0 0 (p++List.replicate n M) es (q++List.replicate k M) ((M:Int)-2) 0) :
    q.length<p.length ∨ ∃ (pre : List Nat) (v : Nat), q=pre++[v] ∧ 2*(M:Int)-5≤(v:Int) := by
  induction n generalizing k es with
  | zero =>
    simp at h
    have hl := h.length_le
    simp at hl
    by_cases hd : q.length<p.length
    · exact Or.inl hd
    · have hk : k=0 := by omega
      subst k
      simp at h
      have heq : q.length=p.length := by omega
      obtain ⟨pre,hq⟩ := h.full_last heq M rfl hM
      exact False.elim (ht pre hq)
  | succ n ih =>
    have hp := h.pop_constant M hM (padded_snoc p M n) rfl rfl
    rcases hp with ⟨es',vs',h',hv⟩|⟨pre,v,hv,hbound⟩
    · cases k with
      | zero =>
        simp at hv
        exact False.elim (ht vs' hv)
      | succ k =>
        rw [padded_snoc q M k] at hv
        obtain ⟨he,_⟩ := snoc_inj hv
        rw [←he] at h'
        exact ih k es' h'
    · cases k with
      | zero =>
        right
        simp at hv
        exact ⟨pre,v,hv,hbound⟩
      | succ k =>
        rw [padded_snoc q M k] at hv
        obtain ⟨_,hm⟩ := snoc_inj hv
        omega

/-- Nonnegative parity code of any finite padded settling witness. -/
theorem weight_padding (p : List Nat) (M n : Nat) :
    weight (p++List.replicate n M) M=weight p M := by
  induction n with
  | zero => simp
  | succ n ih => rw [padded_snoc,weight_trailing_constant,ih]

theorem run_code (p : List Nat) (M n : Nat) (es : List Bool) (vs : List Nat)
    (h : Run 0 0 (p++List.replicate n M) es vs ((M:Int)-2) 0) :
    weight p M = -5*(parityValue es : Int) := by
  have hw := path_weight h.toPath M rfl
  rw [weight_padding] at hw
  omega

#print axioms Run.pop_constant
#print axioms descend_or_overshoot
#print axioms run_code

end G16BoundedPeriods
