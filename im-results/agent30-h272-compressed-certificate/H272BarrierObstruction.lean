import H272NumericRoute

namespace H272BarrierObstruction
open H272RankBound H272Affine H272DRun H272EndpointRLE

/-- A deterministic path ending at an absent macro transition bounds the rank
    of every reachable state, not merely states on a selected certificate. -/
theorem terminal_rank {a b c d n r : Int} (h : Reach a b c d n r)
    (halt : aStep c d = none) {e f m s : Int} (g : Reach a b e f m s) : e+f ≤ c+d := by
  induction h generalizing e f m s with
  | refl a b =>
    cases g with
    | refl => omega
    | step hg _ => rw [halt] at hg; contradiction
  | step hs ht ih =>
    cases g with
    | refl => have hr := reach_rank (Reach.step hs ht); omega
    | step hg gt =>
      rw [hs] at hg
      simp only [Option.some.injEq,Prod.mk.injEq] at hg
      obtain ⟨rfl,rfl,rfl⟩ := hg
      exact ih halt gt

def rank (s : State) : Int := s.1+s.2

def Unbounded (s : State) : Prop := ∀ M : Int, ∃ t, Rch s t ∧ M < rank t

theorem unbounded_no_terminal {s : State} (h : Unbounded s) {t : State}
    (halt : aStep t.1 t.2 = none) : ¬ Rch s t := by
  intro ht
  obtain ⟨u,hu,hr⟩ := h (rank t)
  obtain ⟨n,r,ht⟩ := ht
  obtain ⟨m,c,hu⟩ := hu
  have hh := terminal_rank ht halt hu
  unfold rank at hr
  omega

theorem unbounded_of_rch {s t : State} (h : Rch s t) (ht : Unbounded t) : Unbounded s := by
  intro M
  obtain ⟨u,hu,hr⟩ := ht M
  exact ⟨u,rch_trans h hu,hr⟩

theorem one_numeric {l : Letter} {s : State} (h : guard l s = true) : Rch s (applyLetter l s) := by
  let p : Line := (⟨s.1,0⟩,⟨s.2,0⟩)
  have hp : p.at 0 = s := by simp [p,Line.at,Aff.at]
  have h' : guard l (p.at 0) = true := by rw [hp]; exact h
  have hr := letter_sound l p 0 (guard_at l p 0 h')
  rw [←applyLetter_at,hp] at hr
  exact hr

def ray (a : Int) : State := (a,2*a+18)

/-- The exact nonreset word D,U,D,V translates this entire ray by (8,16). -/
theorem ray_cycle (a : Int) (ha : 14 ≤ a) (hm : a%4=2) : Rch (ray a) (ray (a+8)) := by
  have hd : Rch (ray a) (2*a+6,a+15) := by
    have h := d_one (ray a) (by simp [ray]; omega)
    have he : (2*(ray a).1+6,(ray a).2-(ray a).1-3) = (2*a+6,a+15) := by simp [ray]; omega
    rw [he] at h
    exact h
  have hu : Rch (2*a+6,a+15) (a+2,2*a+26) := by
    have hg : guard .U (2*a+6,a+15) = true := by
      simp [H272EndpointRLE.guard]; omega
    have h := one_numeric hg
    have he : applyLetter .U (2*a+6,a+15) = (a+2,2*a+26) := by simp [applyLetter]; omega
    rw [he] at h
    exact h
  have hd' : Rch (a+2,2*a+26) (2*a+10,a+21) := by
    have h := d_one (a+2,2*a+26) (by simp; omega)
    have he : (2*(a+2)+6,2*a+26-(a+2)-3) = (2*a+10,a+21) := by simp; constructor <;> omega
    rw [he] at h
    exact h
  have hv : Rch (2*a+10,a+21) (ray (a+8)) := by
    have hg : guard .V (2*a+10,a+21) = true := by
      simp [H272EndpointRLE.guard]; omega
    have h := one_numeric hg
    have he : applyLetter .V (2*a+10,a+21) = ray (a+8) := by simp [applyLetter,ray]; constructor <;> omega
    rw [he] at h
    exact h
  exact rch_trans hd (rch_trans hu (rch_trans hd' hv))

theorem ray_path (a : Int) (ha : 14 ≤ a) (hm : a%4=2) (n : Nat) : Rch (ray a) (ray (a+8*n)) := by
  induction n with
  | zero => simpa using rch_refl (ray a)
  | succ n ih =>
    have h := ray_cycle (a+8*n) (by omega) (by omega)
    have he : a+8*((n+1:Nat):Int) = a+8*n+8 := by omega
    rw [he]
    exact rch_trans ih h

theorem ray_unbounded (a : Int) (ha : 14 ≤ a) (hm : a%4=2) : Unbounded (ray a) := by
  intro M
  refine ⟨ray (a+8*(M.toNat+1:Nat)),ray_path a ha hm _,?_⟩
  simp [rank,ray]
  omega

def seed (k : Nat) : State := (22,28*(3*(2:Int)^k-1)+6-3*(k:Int))
def rayA (k : Nat) : Int := 28*(2:Int)^k-6

theorem pow2_ge (k : Nat) : (k:Int)+1 ≤ (2:Int)^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

theorem seed_dState (k : Nat) : dState (seed k) k = ray (rayA k) := by
  simp [dState,seed,ray,rayA]
  omega

theorem seed_to_ray (k : Nat) : Rch (seed k) (ray (rayA k)) := by
  have he := seed_dState k
  rw [←he]
  cases k with
  | zero => simpa using rch_refl (seed 0)
  | succ k =>
    have hp := pow2_ge (k+1)
    have hb : 1 ≤ (dState (seed (k+1)) (k+1)).2 := by
      rw [seed_dState]
      simp [ray,rayA]
      omega
    rw [dState_succ] at hb
    exact d_path_succ _ (by simp [seed]) k (by omega)

theorem seed_unbounded (k : Nat) : Unbounded (seed k) := by
  apply unbounded_of_rch (seed_to_ray k)
  have hp := pow2_ge k
  apply ray_unbounded <;> simp [rayA] <;> omega

/-- Every rank threshold admits a canonical-residue reset seed with no
    reachable terminal. This is not a claim about the authentic blank orbit. -/
theorem arbitrary_high_reset_obstruction (M : Int) :
    ∃ b : Int, 1 ≤ b ∧ b%4=2 ∧ M < 22+b ∧
      ∀ t : State, aStep t.1 t.2 = none → ¬ Rch (22,b) t := by
  let k := 4*(M.toNat+1)
  have hp := pow2_ge k
  refine ⟨(seed k).2,?_,?_,?_,?_⟩
  · simp [seed]; omega
  · simp [seed,k]; omega
  · simp [seed]; dsimp [k] at hp ⊢; omega
  · intro t ht
    exact unbounded_no_terminal (seed_unbounded k) ht

/-- A canonical X output is not merely a syntactically permitted residue:
    the obstruction seeds have actual invariant-preserving predecessors. -/
theorem x_predecessor (b : Int) (hb : 6 ≤ b) (hm : b%4=2) :
    H272RankBound.Inv b 2 ∧ Rch (b,2) (22,b) := by
  constructor
  · unfold H272RankBound.Inv; omega
  · have hg : H272EndpointRLE.guard .X (b,2) = true := by
      simp [H272EndpointRLE.guard]; omega
    have h := one_numeric hg
    simpa [applyLetter] using h

def seedSix (k : Nat) : State := (6,12*(3*(2:Int)^k-1)+6-3*(k:Int))
def rayASix (k : Nat) : Int := 12*(2:Int)^k-6

theorem seedSix_dState (k : Nat) : dState (seedSix k) k = ray (rayASix k) := by
  simp [dState,seedSix,ray,rayASix]
  omega

theorem seedSix_to_ray (k : Nat) : Rch (seedSix k) (ray (rayASix k)) := by
  rw [←seedSix_dState]
  cases k with
  | zero => simpa using rch_refl (seedSix 0)
  | succ k =>
    have hp := pow2_ge (k+1)
    have hb : 1 ≤ (dState (seedSix (k+1)) (k+1)).2 := by
      rw [seedSix_dState]
      simp [ray,rayASix]
      omega
    rw [dState_succ] at hb
    exact d_path_succ _ (by simp [seedSix]) k (by omega)

theorem seedSix_unbounded (k : Nat) (hk : 1 ≤ k) : Unbounded (seedSix k) := by
  apply unbounded_of_rch (seedSix_to_ray k)
  have hp := pow2_ge k
  apply ray_unbounded <;> simp [rayASix] <;> omega

theorem w_predecessor (b : Int) (hb : 15 ≤ b) (hm : b%4=1) :
    H272RankBound.Inv (b-9) 2 ∧ Rch (b-9,2) (6,b) := by
  constructor
  · unfold H272RankBound.Inv; omega
  · have hg : H272EndpointRLE.guard .W (b-9,2) = true := by
      simp [H272EndpointRLE.guard]; omega
    have h := one_numeric hg
    have he : applyLetter .W (b-9,2) = (6,b) := by simp [applyLetter]; omega
    rw [he] at h
    exact h

/-- The same obstruction occurs for both ordinary high-rank reset branches. -/
theorem both_reset_images_obstruction (M : Int) :
    (∃ b : Int, b%4=2 ∧ M < 22+b ∧ H272RankBound.Inv b 2 ∧ Rch (b,2) (22,b) ∧ Unbounded (22,b)) ∧
    (∃ b : Int, b%4=1 ∧ M < 6+b ∧ H272RankBound.Inv (b-9) 2 ∧ Rch (b-9,2) (6,b) ∧ Unbounded (6,b)) := by
  let k := 4*(M.toNat+1)
  let j := k+3
  have hk := pow2_ge k
  have hj := pow2_ge j
  have hb : 6 ≤ (seed k).2 := by simp [seed]; omega
  have hm : (seed k).2%4=2 := by simp [seed,k]; omega
  have hs : M < 22+(seed k).2 := by simp [seed]; dsimp [k] at hk ⊢; omega
  have hc : 15 ≤ (seedSix j).2 := by simp [seedSix]; dsimp [j,k] at hj ⊢; omega
  have hn : (seedSix j).2%4=1 := by simp [seedSix,j,k]; omega
  have ht : M < 6+(seedSix j).2 := by simp [seedSix]; dsimp [j,k] at hj ⊢; omega
  obtain ⟨hi,hr⟩ := x_predecessor _ hb hm
  obtain ⟨hi',hr'⟩ := w_predecessor _ hc hn
  refine ⟨⟨_,hm,hs,hi,hr,seed_unbounded k⟩,⟨_,hn,ht,hi',hr',seedSix_unbounded j ?_⟩⟩
  simp [j,k]

#print axioms both_reset_images_obstruction
#print axioms terminal_rank
#print axioms ray_cycle
#print axioms arbitrary_high_reset_obstruction
end H272BarrierObstruction
