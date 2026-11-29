import D0Return
namespace BB6.Agent14Holdout11

/-- Every finite binary stack begins with a finite run of ones and then a zero,
    including an implicit zero beyond the represented tape. -/
theorem pre_decomp (a : Nat) : ∃ n t, a = pre n (2*t) := by
  by_cases h : a%2=0
  · exact ⟨0,a/2,by simp [pre]; omega⟩
  · have hp : 0<a := by omega
    have hlt : a/2<a := Nat.div_lt_self hp (by decide)
    obtain ⟨n,t,ht⟩ := pre_decomp (a/2)
    exact ⟨n+1,t,by simp only [pre]; omega⟩
termination_by a

/-- D0 sections reached by these rules always satisfy this simple domain condition. -/
def d0Valid (l r : Nat) : Prop := r%2=1 ∨ l%4=3

def d0Bad (_l r : Nat) : Prop := r%16=11

/-- Seven successful symbolic return branches; n is the exact number of primitive queries. -/
inductive D0Step : Nat → Nat → Nat → Nat → Nat → Prop
  | triple (a b : Nat) : D0Step a (8*b+7) 7 (8*a+3) b
  | single (a b : Nat) : D0Step a (4*b+1) 8 (4*a+3) b
  | gap (a b : Nat) : D0Step a (32*b+3) 5 (32*a+7) b
  | merge (a b : Nat) : D0Step a (32*b+19) 9 (2*a) (16*b+15)
  | odd (m a b : Nat) : D0Step (pre (2*m+3) (2*a)) (2*b) (2*m+8) (4*a+3) (2*(4^m*(4*b+3)))
  | even (m a b : Nat) : D0Step (pre (2*m+4) (2*a)) (2*b) (2*m+10) (8*a+7) (2*(4^m*(4*b+3)))
  | back (h a b : Nat) : D0Step (pre 2 (2*pre h (2*a))) (2*b) (12+h) a (pre (5+h) b)

theorem D0Step.sound {l r n u v : Nat} (h : D0Step l r n u v) :
    nrun n (d0 l r) = some (d0 u v) := by
  cases h with
  | triple => apply d0Triple
  | single => apply d0Single
  | gap => apply d0Gap
  | merge => apply d0Merge
  | odd => apply d0Odd
  | even => apply d0Even
  | back => apply d0Back

theorem D0Step.pos {l r n u v : Nat} (h : D0Step l r n u v) : 0<n := by cases h <;> omega

theorem D0Step.valid {l r n u v : Nat} (h : D0Step l r n u v) : d0Valid u v := by
  cases h <;> simp only [d0Valid]
  case back =>
    left
    rw [Nat.add_comm 5]
    simp only [pre]
    omega
  all_goals omega

theorem d0_bad_halts {l r : Nat} (h : d0Bad l r) : nrun 5 (d0 l r) = none := by
  unfold d0Bad at h
  have he : r=16*(r/16)+11 := by omega
  rw [he]; exact d0Hazard l (r/16)

theorem d0_total (l r : Nat) (hv : d0Valid l r) :
    d0Bad l r ∨ ∃ n u v, D0Step l r n u v := by
  by_cases hr : r%2=1
  · by_cases h4 : r%4=1
    · right
      rw [show r=4*(r/4)+1 by omega]
      exact ⟨_,_,_,D0Step.single l (r/4)⟩
    by_cases h8 : r%8=7
    · right
      rw [show r=8*(r/8)+7 by omega]
      exact ⟨_,_,_,D0Step.triple l (r/8)⟩
    by_cases h16 : r%16=11
    · exact Or.inl h16
    by_cases h32 : r%32=3
    · right
      rw [show r=32*(r/32)+3 by omega]
      exact ⟨_,_,_,D0Step.gap l (r/32)⟩
    · right
      rw [show r=32*(r/32)+19 by omega]
      exact ⟨_,_,_,D0Step.merge l (r/32)⟩
  · have he : r=2*(r/2) := by omega
    have hl : l%4=3 := hv.resolve_left hr
    have hle : l=4*(l/4)+3 := by omega
    obtain ⟨k,a,ha⟩ := pre_decomp (l/4)
    have hpre : l=pre (k+2) (2*a) := by rw [pre_two,←ha]; exact hle
    right
    by_cases hk : k=0
    · have hz : l/4=2*a := by simpa [hk,pre] using ha
      obtain ⟨h,t,ht⟩ := pre_decomp a
      have hL : l=pre 2 (2*pre h (2*t)) := by rw [pre_two,←ht,←hz]; exact hle
      rw [hL,he]
      exact ⟨_,_,_,D0Step.back h t (r/2)⟩
    · by_cases hp : k%2=1
      · have hK : k+2=2*(k/2)+3 := by omega
        rw [hK] at hpre
        rw [hpre,he]
        exact ⟨_,_,_,D0Step.odd (k/2) a (r/2)⟩
      · have hK : k+2=2*(k/2-1)+4 := by omega
        rw [hK] at hpre
        rw [hpre,he]
        exact ⟨_,_,_,D0Step.even (k/2-1) a (r/2)⟩

/-- Reachability at D0 return boundaries, from the actual blank-start section. -/
inductive D0Reach : Nat → Nat → Prop
  | seed : D0Reach 7 0
  | next {l r n u v} : D0Reach l r → D0Step l r n u v → D0Reach u v

theorem D0Reach.valid {l r : Nat} (h : D0Reach l r) : d0Valid l r := by
  cases h with
  | seed => simp [d0Valid]
  | next h s => exact s.valid

theorem D0Reach.sound {l r : Nat} (h : D0Reach l r) : ∃ n, nrun n blankN = some (d0 l r) := by
  induction h with
  | seed => exact ⟨3, seed_run⟩
  | @next l r n u v h s ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+n,by rw [nrun_add,hk,Option.bind_some,s.sound]⟩

theorem avoid_d0_hazard_iff : (∀ n, nrun n blankN ≠ none) ↔
    ∀ l r, D0Reach l r → ¬ d0Bad l r := by
  constructor
  · intro h l r hr hb
    obtain ⟨n,hn⟩ := hr.sound
    exact h (n+5) (by rw [nrun_add,hn,Option.bind_some,d0_bad_halts hb])
  · intro h
    have runs : ∀ k, ∃ n l r, k≤n ∧ D0Reach l r ∧ nrun n blankN=some (d0 l r) := by
      intro k
      induction k with
      | zero => exact ⟨3,7,0,by decide,D0Reach.seed,seed_run⟩
      | succ k ih =>
        obtain ⟨n,l,r,hn,hr,hs⟩ := ih
        rcases d0_total l r hr.valid with hb | ⟨m,u,v,hm⟩
        · exact False.elim (h l r hr hb)
        · exact ⟨n+m,u,v,by have := hm.pos; omega,D0Reach.next hr hm,
            by rw [nrun_add,hs,Option.bind_some,hm.sound]⟩
    intro n hn
    obtain ⟨m,l,r,hm,hr,hs⟩ := runs n
    rw [show m=n+(m-n) by omega,nrun_add,hn] at hs
    contradiction

#print axioms d0_total
#print axioms avoid_d0_hazard_iff
end BB6.Agent14Holdout11
