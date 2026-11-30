import VirtualAffineRay

namespace BB6.Agent2VirtualRay
open BB6.Agent31F321MovingTarget
open BB6.Agent31F321Density

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Explicit finite conjunction, kernel-transparent. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0,_ => true
  | n+1,f => allBelow n f && f n

theorem allBelow_apply {n : Nat} {f : Nat → Bool} {j : Nat}
    (h : allBelow n f=true) (hj : j<n) : f j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases he : j=n
    · subst j; exact h.2
    · exact ih h.1 (by omega)

/-- Fail-closed fuel-bounded checker. Fuel counts calls, p counts weighted
    digits. It traverses all congruence classes, including every branch
    whose guard is possible on the parameter ray. -/
def safe : Nat → Nat → Nat → Ray → Bool
  | 0,_,hi,R => decide (hi≤R.r)
  | fuel+1,p,hi,R =>
    if hi≤R.r then true else if 24*R.r+18≤p then false else
    let qH := period R.d (hmod p)
    let qF := period R.b (fmod p)
    allBelow qH (fun j =>
      if (R.c+R.d*j)%hmod p=0 then safe fuel (p+1) hi (highRay R j qH)
      else true) &&
    allBelow qF (fun j =>
      if (R.a+R.b*j)%fmod p=0 then safe fuel (p+2) hi (farRay R j qF)
      else true)

theorem cross_cases {n u v : Nat} (h : Cross n u v) :
    n=0 ∨
    (∃ m, n=m+1 ∧ v%2=0 ∧ Cross m (u+v/2+7) (v/2)) ∨
    (∃ m, n≤m+2 ∧ u%4=0 ∧ Cross m (u/4) (v+3*(u/4)+42)) := by
  cases h with
  | done => exact Or.inl rfl
  | @high m _ _ _ he ht => exact Or.inr (Or.inl ⟨m,rfl,he,ht⟩)
  | @far m _ _ _ he ht => exact Or.inr (Or.inr ⟨m,Nat.le_refl _,he,ht⟩)
  | farOne _ he ht => exact Or.inr (Or.inr ⟨0,by decide,he,ht⟩)

theorem safe_sound {fuel p hi : Nat} {R : Ray} {t n : Nat}
    (h : safe fuel p hi R=true) (hk : param R t<hi)
    (hs : (x R t+y R t)%2=p%2) (hc : Cross n (x R t) (y R t)) :
    p+n<24*param R t+18 := by
  induction fuel generalizing p hi R t n with
  | zero =>
    simp [safe] at h
    unfold param at hk
    omega
  | succ fuel ih =>
    have hbase : R.r≤param R t := by unfold param; omega
    have hr : R.r<hi := by omega
    have hp : p<24*R.r+18 := by
      by_contra hn
      have hn' : 24*R.r+18≤p := by omega
      simp [safe,Nat.not_le.mpr hr,hn'] at h
    simp only [safe,if_neg (Nat.not_le.mpr hr),if_neg (Nat.not_le.mpr hp),
      Bool.and_eq_true] at h
    rcases h with ⟨hH,hF⟩
    rcases cross_cases hc with hz | ⟨m,hn,he,ht⟩ | ⟨m,hn,he,ht⟩
    · omega
    · let q := period R.d (hmod p)
      have hq : 0<q := period_pos _ _
      have hper : (R.d*q)%hmod p=0 := period_mod _ _ (hmod_cases p)
      have hd : (R.d*q)%2=0 := by
        unfold hmod at hper
        split at hper <;> omega
      have hg := (high_guard hs).mp ⟨he,cross_phase ht⟩
      change (R.c+R.d*t)%hmod p=0 at hg
      rw [split_residue R.c R.d t q (hmod p) hper] at hg
      change allBelow q (fun j =>
        if (R.c+R.d*j)%hmod p=0 then safe fuel (p+1) hi (highRay R j q)
        else true)=true at hH
      have hchild := allBelow_apply hH (Nat.mod_lt t hq)
      rw [if_pos hg] at hchild
      obtain ⟨hk',hx',hy'⟩ := high_at R t q hd
      have hcross : Cross m (x (highRay R (t%q) q) (t/q))
          (y (highRay R (t%q) q) (t/q)) := by rw [hx',hy']; exact ht
      have hpar : (x (highRay R (t%q) q) (t/q)+
          y (highRay R (t%q) q) (t/q))%2=(p+1)%2 := by
        rw [hx',hy']; exact high_parity hs he
      have hbound := ih hchild (by rw [hk']; exact hk) hpar hcross
      rw [hk'] at hbound
      omega
    · let q := period R.b (fmod p)
      have hq : 0<q := period_pos _ _
      have hper : (R.b*q)%fmod p=0 := period_mod _ _ (fmod_cases p)
      have hd : (R.b*q)%4=0 := by
        unfold fmod at hper
        split at hper <;> omega
      have hg := (far_guard hs).mp ⟨he,cross_phase ht⟩
      change (R.a+R.b*t)%fmod p=0 at hg
      rw [split_residue R.a R.b t q (fmod p) hper] at hg
      change allBelow q (fun j =>
        if (R.a+R.b*j)%fmod p=0 then safe fuel (p+2) hi (farRay R j q)
        else true)=true at hF
      have hchild := allBelow_apply hF (Nat.mod_lt t hq)
      rw [if_pos hg] at hchild
      obtain ⟨hk',hx',hy'⟩ := far_at R t q hd
      have hcross : Cross m (x (farRay R (t%q) q) (t/q))
          (y (farRay R (t%q) q) (t/q)) := by rw [hx',hy']; exact ht
      have hpar : (x (farRay R (t%q) q) (t/q)+
          y (farRay R (t%q) q) (t/q))%2=(p+2)%2 := by
        rw [hx',hy']; exact far_parity hs he
      have hbound := ih hchild (by rw [hk']; exact hk) hpar hcross
      rw [hk'] at hbound
      omega

/-- A successful check excludes the entire half-open parameter interval,
    not merely sampled values. -/
theorem interval_excludes {fuel lo hi k : Nat}
    (h : safe fuel 0 hi (initial lo)=true) (hl : lo≤k) (hh : k<hi) :
    ¬ Cross (24*k+18) (42*k+44) (126*k+146) := by
  intro hc
  let t := k-lo
  have hp : param (initial lo) t=k := by
    simp [param,initial,t]; omega
  have hx : x (initial lo) t=42*k+44 := by
    simp [x,initial,t]; omega
  have hy : y (initial lo) t=126*k+146 := by
    simp [y,initial,t]; omega
  have hcross : Cross (24*k+18) (x (initial lo) t) (y (initial lo) t) := by
    rw [hx,hy]; exact hc
  have hs : (x (initial lo) t+y (initial lo) t)%2=0%2 := by rw [hx,hy]; omega
  have hb := safe_sound h (by rw [hp]; exact hh) hs hcross
  rw [hp] at hb
  omega

/-- Direct connection to authentic source-counter reachability. -/
theorem interval_farOne_unreachable {fuel lo hi k A t : Nat}
    (h : safe fuel 0 hi (initial lo)=true) (hl : lo≤k) (hh : k<hi)
    (hA : 7*A+42*k+58=2^(24*k+25)) :
    ¬ CounterReach 1 1 t A (3*A+1) := by
  intro hr
  apply interval_excludes h hl hh
  have hc := dangerous_cross (s:=0) hA (by omega) (by omega) hr
  simpa using hc

#print axioms safe_sound
#print axioms interval_excludes
#print axioms interval_farOne_unreachable

end BB6.Agent2VirtualRay
