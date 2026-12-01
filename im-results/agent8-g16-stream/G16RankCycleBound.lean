import G16CarryMultiplicity

namespace G16RankCycleBound
open G16CarryMultiplicity

abbrev Rank := Fin 5

def rankStep (p : Bool) (r : Rank) : Rank :=
  ⟨(3*r.val+(if p then 2 else 0))%5,Nat.mod_lt _ (by decide)⟩

def fires (p : Bool) (r : Rank) : Nat :=
  if (r.val+(if p then 1 else 0))%2=0 then 1 else 0

def rankRun : List Bool → Rank → Rank
  | [],r => r
  | p::ps,r => rankRun ps (rankStep p r)

def rankCount : List Bool → Rank → Nat
  | [],_ => 0
  | p::ps,r => fires p r + rankCount ps (rankStep p r)

def members (b : Mask) : List Rank :=
  ([0,1,2,3,4] : List Rank).filter (fun r => bit b r.val==1)

theorem members_card : ∀ b : Mask, (members b).length=card b := by decide +kernel

theorem members_weight : ∀ (p : Bool) (b : Mask),
    ((members b).map (fires p)).sum=weight p b := by decide +kernel

theorem members_image : ∀ (p : Bool) (b : Mask),
    List.Perm ((members b).map (rankStep p)) (members (image p b)) := by decide +kernel

theorem sum_add_map {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

/-- The mask transducer's aggregate is precisely the sum of genuine rank
    trajectories, not a separate upper-bound approximation. -/
theorem mask_count (ps : List Bool) (b : Mask) :
    ((members b).map (rankCount ps)).sum=(run ps b).2 := by
  induction ps generalizing b with
  | nil => induction members b with
    | nil => rfl
    | cons r rs ih => simp [rankCount,run,ih]
  | cons p ps ih =>
    simp only [rankCount,run,sum_add_map,members_weight]
    have h := (members_image p b).map (rankCount ps)
    rw [List.map_map] at h
    rw [h.sum_eq,ih]

theorem mask_transport (ps : List Bool) (b : Mask) :
    List.Perm ((members b).map (rankRun ps)) (members (run ps b).1) := by
  induction ps generalizing b with
  | nil => simp [rankRun,run]
  | cons p ps ih =>
    have h := (members_image p b).map (rankRun ps)
    rw [List.map_map] at h
    exact h.trans (ih (image p b))

/-- Multipliers are indexed by the exponent of 3 in F5. -/
def multiplier (c : Fin 4) : Nat :=
  if c.val=0 then 1 else if c.val=1 then 3 else if c.val=2 then 4 else 2

def affine (c : Fin 4) (b r : Rank) : Rank :=
  ⟨(multiplier c*r.val+b.val)%5,Nat.mod_lt _ (by decide)⟩

def next (c : Fin 4) : Fin 4 := ⟨(c.val+1)%4,Nat.mod_lt _ (by decide)⟩

theorem affine_prepend : ∀ (p : Bool) (c : Fin 4) (b r : Rank),
    affine c b (rankStep p r)=affine (next c) (affine c b (rankStep p 0)) r := by decide +kernel

theorem affine_zero : ∀ r : Rank, affine 0 0 r=r := by decide +kernel

def summary : List Bool → Fin 4 × Rank
  | [] => (0,0)
  | p::ps =>
    let t := summary ps
    (next t.1,affine t.1 t.2 (rankStep p 0))

theorem summary_rank (ps : List Bool) (r : Rank) :
    rankRun ps r=affine (summary ps).1 (summary ps).2 r := by
  induction ps generalizing r with
  | nil => exact (affine_zero r).symm
  | cons p ps ih =>
    simp only [rankRun,summary]
    rw [ih,affine_prepend]

theorem summary_length (ps : List Bool) : (summary ps).1.val=ps.length%4 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [summary,next,ih]; omega

def iter (f : Rank → Rank) : Nat → Rank → Rank
  | 0,r => r
  | n+1,r => f (iter f n r)

def cycleLen (c : Fin 4) (b r : Rank) : Nat :=
  if affine c b r=r then 1 else
  if iter (affine c b) 2 r=r then 2 else
  if iter (affine c b) 4 r=r then 4 else 5

def cycle (c : Fin 4) (b r : Rank) : List Rank :=
  (List.range (cycleLen c b r)).map (fun n => iter (affine c b) n r)

def maskOf (xs : List Rank) : Mask :=
  ⟨((if xs.contains 0 then 1 else 0)+(if xs.contains 1 then 2 else 0)+
      (if xs.contains 2 then 4 else 0)+(if xs.contains 3 then 8 else 0)+
      (if xs.contains 4 then 16 else 0))%32,Nat.mod_lt _ (by decide)⟩

theorem cycle_members : ∀ (c : Fin 4) (b r : Rank),
    List.Perm (cycle c b r) (members (maskOf (cycle c b r))) := by decide +kernel

theorem cycle_return : ∀ (c : Fin 4) (b r : Rank),
    iter (affine c b) (cycleLen c b r) r=r := by decide +kernel

theorem cycle_invariant : ∀ (c : Fin 4) (b r : Rank),
    List.Perm ((cycle c b r).map (affine c b)) (cycle c b r) := by decide +kernel

theorem cycle_sizes : ∀ (c : Fin 4) (b r : Rank),
    let n := cycleLen c b r
    n=1 ∨ (n=2 ∧ c.val=2) ∨ (n=4 ∧ (c.val=1 ∨ c.val=3)) ∨
      (n=5 ∧ c.val=0 ∧ b.val≠0) := by decide +kernel

theorem cycle_card : ∀ (c : Fin 4) (b r : Rank),
    card (maskOf (cycle c b r))=cycleLen c b r := by decide +kernel

theorem members_injective : ∀ (a b : Mask), List.Perm (members a) (members b) → a=b := by decide +kernel

theorem one_weight : ∀ (p : Bool) (b : Mask), card b=1 → weight p b≤1 := by decide +kernel

theorem one_bound (ps : List Bool) (b : Mask) (hc : card b=1) :
    (run ps b).2≤ps.length := by
  induction ps generalizing b with
  | nil => simp [run]
  | cons p ps ih =>
    have h1 := one_weight p b hc
    have h2 := ih (image p b) (by rwa [image_card])
    simp only [run,List.length_cons]
    omega

theorem all_mask : ∀ b : Mask, card b=5 → b=31 := by decide +kernel

theorem zero_odd_summary (ps : List Bool) (h : oddCount ps=0) :
    (summary ps).2=0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp [oddCount] at h
    · simp [summary,rankStep,affine,ih h]
    · omega

/-- Actual cycle-size bounds for any binary envelope parity word. -/
theorem cycle_bound (ps : List Bool) (r : Rank) :
    let c := (summary ps).1
    let b := (summary ps).2
    let n := cycleLen c b r
    let C := ((cycle c b r).map (rankCount ps)).sum
    (n=1 ∧ C≤ps.length) ∨
    (n=2 ∧ ps.length%4=2 ∧ 2*C≤3*ps.length) ∨
    (n=4 ∧ (ps.length%4=1 ∨ ps.length%4=3) ∧ 2*C≤5*ps.length) ∨
    (n=5 ∧ ps.length%4=0 ∧ C+1≤3*ps.length) := by
  dsimp only
  let c := (summary ps).1
  let b := (summary ps).2
  let n := cycleLen c b r
  let m := maskOf (cycle c b r)
  let C := ((cycle c b r).map (rankCount ps)).sum
  change (n=1 ∧ C≤ps.length) ∨
    (n=2 ∧ ps.length%4=2 ∧ 2*C≤3*ps.length) ∨
    (n=4 ∧ (ps.length%4=1 ∨ ps.length%4=3) ∧ 2*C≤5*ps.length) ∨
    (n=5 ∧ ps.length%4=0 ∧ C+1≤3*ps.length)
  have hc : card m=n := cycle_card c b r
  have hcnt : C=(run ps m).2 := ((cycle_members c b r).map (rankCount ps)).sum_eq.trans (mask_count ps m)
  have hcl : (run ps m).1=m := by
    apply members_injective
    have h1 := (cycle_members c b r).map (rankRun ps)
    have h2 := (mask_transport ps m).symm
    have h3 : List.Perm ((cycle c b r).map (rankRun ps)) (cycle c b r) := by
      have hh : rankRun ps=affine c b := by funext x; exact summary_rank ps x
      rw [hh]
      exact cycle_invariant c b r
    exact h2.trans (h1.symm.trans (h3.trans (cycle_members c b r)))
  have hlen : c.val=ps.length%4 := summary_length ps
  rcases cycle_sizes c b r with h|⟨h,hk⟩|⟨h,hk⟩|⟨h,hk,hb⟩
  · exact Or.inl ⟨h,by rw [hcnt]; exact one_bound ps m (hc.trans h)⟩
  · exact Or.inr (Or.inl ⟨h,hlen.symm.trans hk,by rw [hcnt]; exact two_closed ps m (hc.trans h) hcl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h,by simpa [hlen] using hk,by rw [hcnt]; exact four_closed ps m (hc.trans h) hcl⟩))
  · have hm : m=31 := all_mask m (hc.trans h)
    have ho : 0<oddCount ps := by
      by_contra hn
      have hz := zero_odd_summary ps (by omega)
      have hz' : b.val=0 := congrArg Fin.val hz
      exact hb hz'
    exact Or.inr (Or.inr (Or.inr ⟨h,hlen.symm.trans hk,by rw [hcnt,hm]; exact five_nonzero_odd ps ho⟩))

#print axioms mask_count
#print axioms mask_transport
#print axioms summary_rank
#print axioms cycle_bound
end G16RankCycleBound
