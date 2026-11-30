import VirtualAffineCheck

namespace BB6.Agent2VirtualRay
open BB6.Agent31F321MovingTarget
open BB6.Agent31F321Density
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def offsetInitial (lo s : Nat) : Ray :=
  ⟨lo,1,42*lo+44,42,126*lo+146+14*s,126⟩

theorem offset_interval_excludes {fuel lo hi k s : Nat}
    (h : safe fuel 0 hi (offsetInitial lo s)=true) (hl : lo≤k) (hh : k<hi) :
    ¬ Cross (24*k+18) (42*k+44) (126*k+146+14*s) := by
  intro hc
  let t := k-lo
  have hp : param (offsetInitial lo s) t=k := by
    simp [param,offsetInitial,t]; omega
  have hx : x (offsetInitial lo s) t=42*k+44 := by
    simp [x,offsetInitial,t]; omega
  have hy : y (offsetInitial lo s) t=126*k+146+14*s := by
    simp [y,offsetInitial,t]; omega
  have hcross : Cross (24*k+18) (x (offsetInitial lo s) t) (y (offsetInitial lo s) t) := by
    rw [hx,hy]; exact hc
  have hs : (x (offsetInitial lo s) t+y (offsetInitial lo s) t)%2=0%2 := by rw [hx,hy]; omega
  have hb := safe_sound h (by rw [hp]; exact hh) hs hcross
  rw [hp] at hb
  omega

theorem offset_interval_unreachable {fuel lo hi k s A D t : Nat}
    (h : safe fuel 0 hi (offsetInitial lo s)=true) (hl : lo≤k) (hh : k<hi)
    (hA : 7*A+42*k+58=2^(24*k+25))
    (hD : D+2*s=3*A+1) (hlo : A+1≤D) :
    ¬ CounterReach 1 1 t A D := by
  intro hr
  exact offset_interval_excludes h hl hh (dangerous_cross hA hD hlo hr)

theorem offset_rectangle_unreachable {fuel lo hi bound k j A D t : Nat}
    (h : allBelow bound (fun j => safe fuel 0 hi (offsetInitial lo (3*j)))=true)
    (hl : lo≤k) (hh : k<hi) (hj : j<bound)
    (hA : 7*A+42*k+58=2^(24*k+25))
    (hD : D+2*(3*j)=3*A+1) (hlo : A+1≤D) :
    ¬ CounterReach 1 1 t A D :=
  offset_interval_unreachable (allBelow_apply h hj) hl hh hA hD hlo

#print axioms offset_rectangle_unreachable
end BB6.Agent2VirtualRay
