import VirtualOffsetCheck

namespace BB6.Agent2VirtualRay
open BB6.Agent31F321MovingTarget
open BB6.Agent31F321Density
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Fail-closed uniform threshold checker, retaining exact affine guards. -/
def safeDepth (bound : Nat) : Nat → Nat → Nat → Ray → Bool
  | 0,_,hi,R => decide (hi≤R.r)
  | fuel+1,p,hi,R =>
    if hi≤R.r then true else if bound≤p then false else
    let qH := period R.d (hmod p)
    let qF := period R.b (fmod p)
    allBelow qH (fun j =>
      if (R.c+R.d*j)%hmod p=0 then safeDepth bound fuel (p+1) hi (highRay R j qH)
      else true) &&
    allBelow qF (fun j =>
      if (R.a+R.b*j)%fmod p=0 then safeDepth bound fuel (p+2) hi (farRay R j qF)
      else true)

theorem safeDepth_sound {bound fuel p hi : Nat} {R : Ray} {t n : Nat}
    (h : safeDepth bound fuel p hi R=true) (hk : param R t<hi)
    (hs : (x R t+y R t)%2=p%2) (hc : Cross n (x R t) (y R t)) :
    p+n<bound := by
  induction fuel generalizing p hi R t n with
  | zero =>
    simp [safeDepth] at h
    unfold param at hk
    omega
  | succ fuel ih =>
    have hbase : R.r≤param R t := by unfold param; omega
    have hr : R.r<hi := by omega
    have hp : p<bound := by
      by_cases hbad : bound≤p
      · simp [safeDepth,Nat.not_le.mpr hr,hbad] at h
      · omega
    simp only [safeDepth,if_neg (Nat.not_le.mpr hr),if_neg (Nat.not_le.mpr hp),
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
        if (R.c+R.d*j)%hmod p=0 then safeDepth bound fuel (p+1) hi (highRay R j q)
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
        if (R.a+R.b*j)%fmod p=0 then safeDepth bound fuel (p+2) hi (farRay R j q)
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

/-- Uniform depth bound for the entire offset ray, independently of k. -/
theorem offset_depth_lt {bound fuel lo hi k s n : Nat}
    (h : safeDepth bound fuel 0 hi (offsetInitial lo s)=true)
    (hl : lo≤k) (hh : k<hi)
    (hc : Cross n (42*k+44) (126*k+146+14*s)) : n<bound := by
  let t := k-lo
  have hp : param (offsetInitial lo s) t=k := by
    simp [param,offsetInitial,t]; omega
  have hx : x (offsetInitial lo s) t=42*k+44 := by
    simp [x,offsetInitial,t]; omega
  have hy : y (offsetInitial lo s) t=126*k+146+14*s := by
    simp [y,offsetInitial,t]; omega
  have hcross : Cross n (x (offsetInitial lo s) t) (y (offsetInitial lo s) t) := by
    rw [hx,hy]; exact hc
  have hs : (x (offsetInitial lo s) t+y (offsetInitial lo s) t)%2=0%2 := by rw [hx,hy]; omega
  have hb := safeDepth_sound h (by rw [hp]; exact hh) hs hcross
  omega

#print axioms safeDepth_sound
#print axioms offset_depth_lt
end BB6.Agent2VirtualRay
