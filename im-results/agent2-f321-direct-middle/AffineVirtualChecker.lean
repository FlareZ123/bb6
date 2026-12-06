import FrontierVirtual
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent2F321DirectMiddleVirtual

/-- A finite affine ray of virtual coordinates, with natural slopes. -/
structure Ray where
  count : Nat
  x : Nat
  dx : Nat
  y : Nat
  dy : Nat
deriving Repr

def xAt (r : Ray) (t : Nat) := r.x+r.dx*t
def yAt (r : Ray) (t : Nat) := r.y+r.dy*t
def splitRay (r : Ray) (j m : Nat) : Ray :=
  ⟨(r.count+m-1-j)/m,xAt r j,r.dx*m,yAt r j,r.dy*m⟩

theorem split_x (r : Ray) (j m u : Nat) :
    xAt (splitRay r j m) u = xAt r (j+m*u) := by
  simp [splitRay,xAt,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
theorem split_y (r : Ray) (j m u : Nat) :
    yAt (splitRay r j m) u = yAt r (j+m*u) := by
  simp [splitRay,yAt,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

/-- Every branch has exactly the indices j+m*u lying in the original ray. -/
theorem split_count {r : Ray} {j m u : Nat} (hm : 0<m) (hj : j<m) :
    u < (splitRay r j m).count ↔ j+m*u<r.count := by
  simp only [splitRay]
  rw [Nat.lt_div_iff_mul_lt hm, Nat.mul_comm u m]
  omega

def hPeriod (r : Ray) := if r.dy%2=0 then 1 else 2
def fPeriod (r : Ray) := if r.dx%4=0 then 1 else if r.dx%2=0 then 2 else 4

theorem hPeriod_pos (r : Ray) : 0<hPeriod r := by
  unfold hPeriod; split <;> decide
theorem fPeriod_pos (r : Ray) : 0<fPeriod r := by
  unfold fPeriod; split <;> try decide
  split <;> decide

theorem hPeriod_dvd (r : Ray) : 2 ∣ r.dy*hPeriod r := by
  unfold hPeriod
  rw [Nat.dvd_iff_mod_eq_zero]
  split <;> rename_i hh <;> omega
theorem fPeriod_dvd (r : Ray) : 4 ∣ r.dx*fPeriod r := by
  unfold fPeriod
  rw [Nat.dvd_iff_mod_eq_zero]
  split <;> rename_i hh
  · omega
  · split <;> omega

private theorem affine_div {d B S u : Nat} (hd : 0<d) (hs : d∣S) :
    (B+S*u)/d=B/d+(S/d)*u := by
  obtain ⟨s,rfl⟩ := hs
  rw [Nat.mul_assoc,Nat.add_mul_div_left B (s*u) hd,Nat.mul_div_cancel_left s hd]

private theorem affine_mod {d B S u : Nat} (hs : d∣S) :
    (B+S*u)%d=B%d := by
  obtain ⟨s,rfl⟩ := hs
  rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]

def hChild (r : Ray) (j : Nat) : Ray :=
  let s := splitRay r j (hPeriod r)
  ⟨s.count,s.x+s.y/2+7,s.dx+s.dy/2,s.y/2,s.dy/2⟩
def fChild (r : Ray) (j : Nat) : Ray :=
  let s := splitRay r j (fPeriod r)
  ⟨s.count,s.x/4,s.dx/4,s.y+3*(s.x/4)+42,s.dy+3*(s.dx/4)⟩

theorem h_y (r : Ray) (j u : Nat) :
    yAt (hChild r j) u = yAt r (j+hPeriod r*u)/2 := by
  rw [←split_y]
  change (yAt r j)/2 + (r.dy*hPeriod r/2)*u =
    (yAt r j+r.dy*hPeriod r*u)/2
  exact (affine_div (by decide) (hPeriod_dvd r)).symm

theorem h_x (r : Ray) (j u : Nat) :
    xAt (hChild r j) u = xAt r (j+hPeriod r*u)+yAt r (j+hPeriod r*u)/2+7 := by
  rw [←split_x,←h_y]
  simp [hChild,splitRay,xAt,yAt,Nat.add_mul]
  omega

theorem f_x (r : Ray) (j u : Nat) :
    xAt (fChild r j) u = xAt r (j+fPeriod r*u)/4 := by
  rw [←split_x]
  change (xAt r j)/4 + (r.dx*fPeriod r/4)*u =
    (xAt r j+r.dx*fPeriod r*u)/4
  exact (affine_div (by decide) (fPeriod_dvd r)).symm

theorem f_y (r : Ray) (j u : Nat) :
    yAt (fChild r j) u = yAt r (j+fPeriod r*u)+3*(xAt r (j+fPeriod r*u)/4)+42 := by
  rw [←split_y,←f_x]
  simp [fChild,splitRay,xAt,yAt,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  omega

theorem h_guard (r : Ray) (j u : Nat) :
    yAt r (j+hPeriod r*u)%2 = yAt r j%2 := by
  rw [←split_y]
  exact affine_mod (hPeriod_dvd r)
theorem f_guard (r : Ray) (j u : Nat) :
    xAt r (j+fPeriod r*u)%4 = xAt r j%4 := by
  rw [←split_x]
  exact affine_mod (fPeriod_dvd r)

def safe : Nat → Ray → Bool
  | 0,r => r.count==0
  | n+1,r => if r.count=0 then true else
    (List.range (hPeriod r)).all (fun j => if yAt r j %2=0 then safe n (hChild r j) else true) &&
    (List.range (fPeriod r)).all (fun j => if xAt r j %4=0 then safe (n-1) (fChild r j) else true)
termination_by n _ => n
decreasing_by all_goals omega

/-- A successful affine-ray check rejects every point, not just its endpoints.
    No unproved pruning rule or probabilistic sampling is used. -/
theorem safe_sound {n : Nat} {r : Ray} (hs : safe n r = true) :
    ∀ t<r.count, ¬ accepts n (xAt r t) (yAt r t) := by
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    intro t ht ha
    cases n with
    | zero => simp [safe] at hs; omega
    | succ n =>
      rw [safe] at hs
      simp only [if_neg (by omega : r.count≠0),Bool.and_eq_true] at hs
      obtain ⟨hh,hf⟩ := hs
      rw [accepts] at ha
      rcases ha with ⟨hy,ha⟩ | ⟨hx,ha⟩
      · let m := hPeriod r
        let j := t%m
        let u := t/m
        have hj : j<m := Nat.mod_lt _ (hPeriod_pos r)
        have he : j+m*u=t := Nat.mod_add_div t m
        have hg : yAt r j %2=0 := by
          rw [←h_guard r j u,he]; exact hy
        have hc := List.all_eq_true.mp hh j (List.mem_range.mpr hj)
        rw [if_pos hg] at hc
        have hn : u < (hChild r j).count :=
          (split_count (hPeriod_pos r) hj).mpr (by rw [he]; exact ht)
        apply ih n (by omega) hc u hn
        rw [h_x,h_y,he]
        exact ha
      · let m := fPeriod r
        let j := t%m
        let u := t/m
        have hj : j<m := Nat.mod_lt _ (fPeriod_pos r)
        have he : j+m*u=t := Nat.mod_add_div t m
        have hg : xAt r j %4=0 := by
          rw [←f_guard r j u,he]; exact hx
        have hc := List.all_eq_true.mp hf j (List.mem_range.mpr hj)
        rw [if_pos hg] at hc
        have hn : u < (fChild r j).count :=
          (split_count (fPeriod_pos r) hj).mpr (by rw [he]; exact ht)
        apply ih (n-1) (by omega) hc u hn
        rw [f_x,f_y,he]
        exact ha

/-- Completeness of the checker: all rejected points imply acceptance
    by the checker, so false is a genuine virtual survivor. -/
theorem safe_complete {n : Nat} {r : Ray}
    (hs : ∀ t<r.count, ¬ accepts n (xAt r t) (yAt r t)) :
    safe n r = true := by
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    cases n with
    | zero =>
      rw [safe]
      have h : r.count=0 := by
        by_cases hn : r.count=0
        · exact hn
        · exact False.elim (hs 0 (by omega) (by rw [accepts]; trivial))
      simp [h]
    | succ n =>
      rw [safe]
      by_cases hz : r.count=0
      · simp [hz]
      simp only [if_neg hz,Bool.and_eq_true]
      constructor
      · apply List.all_eq_true.mpr
        intro j hj
        have hj' := List.mem_range.mp hj
        split
        next hg =>
          apply ih n (by omega)
          intro u hu ha
          have ht : j+hPeriod r*u<r.count :=
            (split_count (hPeriod_pos r) hj').mp hu
          apply hs _ ht
          rw [accepts]
          left
          rw [h_guard]
          refine ⟨hg,?_⟩
          rwa [h_x,h_y] at ha
        next => rfl
      · apply List.all_eq_true.mpr
        intro j hj
        have hj' := List.mem_range.mp hj
        split
        next hg =>
          apply ih (n-1) (by omega)
          intro u hu ha
          have ht : j+fPeriod r*u<r.count :=
            (split_count (fPeriod_pos r) hj').mp hu
          apply hs _ ht
          rw [accepts]
          right
          rw [f_guard]
          refine ⟨hg,?_⟩
          rwa [f_x,f_y] at ha
        next => rfl

theorem safe_iff {n : Nat} {r : Ray} :
    safe n r = true ↔ ∀ t<r.count, ¬ accepts n (xAt r t) (yAt r t) :=
  ⟨safe_sound,safe_complete⟩

#print axioms safe_iff
#print axioms safe_sound
end BB6.Agent2F321DirectMiddleVirtual
