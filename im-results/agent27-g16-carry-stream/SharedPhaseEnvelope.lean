import G16MassWords

namespace G16SharedPhase
open G16MassWords

def low (L u : Nat) : Nat := (L+u-1)/2
def state (x u : Nat) : Nat := (x+u-2+5*((x+u)%2))/2
def rankNext (p r : Nat) : Nat :=
  if p=0 ∧ r=5 then 5 else (3*r+2*p)%5

theorem state_eq (x u : Nat) : state x u = (step x u).1 := by
  unfold state step
  by_cases h : (x+u)%2=0
  · simp [h]
  · have hh : (x+u)%2=1 := by omega
    simp [hh]

theorem low_valid (L u : Nat) (hL : 2≤L) (hu : 4≤u) :
    2≤low L u := by unfold low; omega

theorem low_gap (a b u k : Nat) (ha : 2≤a) (hab : a≤b) (hu : 4≤u)
    (hgap : b≤a+2*k) :
    low a u≤low b u ∧ low b u≤low a u+k := by
  unfold low
  omega

theorem rank_step (L u r : Nat) (hL : 2≤L) (hu : 4≤u) (hr : r≤5) :
    state (L+r) u=low L u+rankNext ((L+u)%2) r := by
  have hp : (L+u)%2=0 ∨ (L+u)%2=1 := by omega
  have hr' : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
  rcases hp with hp|hp <;> rcases hr' with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [state,low,rankNext,hp] <;> omega

theorem rank_bound (p r : Nat) : rankNext p r≤5 := by
  unfold rankNext
  split <;> omega

theorem rank_bound4 (p r : Nat) (hr : r≤4) : rankNext p r≤4 := by
  have h : ¬ (p=0 ∧ r=5) := by omega
  simp [rankNext,h]
  omega

theorem active_rank (L u r : Nat) :
    (step (L+r) u).2.1=false ↔ (((L+u)%2)+r)%2=0 := by
  unfold step
  simp
  omega

def lowRun (L : Nat) : List Nat → Nat
  | [] => L
  | u::us => lowRun (low L u) us

def stateRun (x : Nat) : List Nat → Nat
  | [] => x
  | u::us => stateRun (state x u) us

theorem stateRun_source (x a : Nat) (us : List Nat) :
    stateRun x us=(run x a us).1 := by
  induction us generalizing x a with
  | nil => rfl
  | cons u us ih =>
    simp only [stateRun,run,state_eq]
    rcases h : step x u with ⟨y,e,m⟩
    cases e
    · simp only [h,Bool.false_eq_true,if_false]
      rcases hh : run y 0 us with ⟨z,b,vs⟩
      simpa [hh] using ih y 0
    · simp only [h,if_true]
      exact ih y (a+m)

theorem lowRun_gap (us : List Nat) (a b k : Nat)
    (ha : 2≤a) (hab : a≤b) (hu : ∀u∈us,4≤u)
    (hg : b≤a+2^us.length*k) :
    lowRun a us≤lowRun b us ∧ lowRun b us≤lowRun a us+k := by
  induction us generalizing a b with
  | nil => simp [lowRun] at hg ⊢; omega
  | cons u us ih =>
    have hu0 := hu u (by simp)
    have ht : ∀v∈us,4≤v := fun v hv => hu v (by simp [hv])
    have hg' : b≤a+2*(2^us.length*k) := by
      simpa [List.length_cons,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hg
    have hs := low_gap a b u (2^us.length*k) ha hab hu0 hg'
    exact ih (low a u) (low b u) (low_valid a u ha hu0) hs.1 ht hs.2

theorem window4_step (L x u : Nat) (hL : 2≤L) (hu : 4≤u)
    (hx : L≤x ∧ x≤L+4) :
    low L u≤state x u ∧ state x u≤low L u+4 := by
  let r := x-L
  have hr : r≤4 := by dsimp [r]; omega
  have he : x=L+r := by dsimp [r]; omega
  have h := rank_step L u r hL hu (by omega)
  rw [←he] at h
  have hb := rank_bound4 ((L+u)%2) r hr
  omega

theorem window4_run (us : List Nat) (L x : Nat) (hL : 2≤L)
    (hx : L≤x ∧ x≤L+4) (hu : ∀u∈us,4≤u) :
    lowRun L us≤stateRun x us ∧ stateRun x us≤lowRun L us+4 := by
  induction us generalizing L x with
  | nil => exact hx
  | cons u us ih =>
    have hu0 := hu u (by simp)
    have ht : ∀v∈us,4≤v := fun v hv => hu v (by simp [hv])
    exact ih (low L u) (state x u) (low_valid L u hL hu0)
      (window4_step L x u hL hu0 hx) ht

/-- A canonical envelope initialized at 2 covers every initial state
    after a word long enough to halve its initial displacement to <=1.
    No periodicity or recurrent-state assumption is used. -/
theorem canonical_window (us : List Nat) (x : Nat) (hx : 2≤x)
    (hu : ∀u∈us,4≤u) (hsize : x≤2+2^us.length) :
    lowRun 2 us≤(run x 0 us).1 ∧ (run x 0 us).1≤lowRun 2 us+5 := by
  rw [←stateRun_source]
  have hg := lowRun_gap us 2 x 1 (by decide) hx hu (by simpa using hsize)
  have hw := window4_run us x x hx (by omega) hu
  omega

theorem canonical_window_128 (us : List Nat) (x : Nat) (hx : 2≤x)
    (hu : ∀u∈us,4≤u) (hlen : us.length=128) (hsize : x<2^127) :
    lowRun 2 us≤(run x 0 us).1 ∧ (run x 0 us).1≤lowRun 2 us+5 := by
  apply canonical_window us x hx hu
  rw [hlen]
  omega

/-- The extra endpoint 5 is silent until the first odd-envelope phase,
    when it merges with rank zero. -/
theorem extra_endpoint :
    rankNext 0 5=5 ∧ rankNext 1 5=rankNext 1 0 ∧
    (0+5)%2=1 ∧ (1+5)%2=0 := by decide

/-- Every active rank is reconstructed from the common affine offset
    and a power of three; the six-state exception is handled separately. -/
theorem rank_affine (p r : Nat) (hr : r≤4) :
    rankNext p r=(3*r+2*p)%5 := by
  have h : ¬ (p=0 ∧ r=5) := by omega
  simp [rankNext,h]

#print axioms state_eq
#print axioms rank_step
#print axioms active_rank
#print axioms stateRun_source
#print axioms lowRun_gap
#print axioms window4_run
#print axioms canonical_window
#print axioms canonical_window_128
#print axioms extra_endpoint
#print axioms rank_affine

end G16SharedPhase
