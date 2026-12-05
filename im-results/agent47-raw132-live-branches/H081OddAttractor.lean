import H081BalancedRoot

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump Agent50Zipper

def oddNext (n m : Nat) : Nat × Nat :=
  (m-1+n/4+(if n%4=3 then 1 else 0),3*(n/4+2))

theorem oddNext_live (n m : Nat) (hb : BalancedPair n m) (ho : n%2=1) :
    ∃ t, 0<t ∧ BalancedPair (oddNext n m).1 (oddNext n m).2 ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [(oddNext n m).1,(oddNext n m).2]) := by
  let q := n/4
  let b := m-1
  have hb' : 0<b := by unfold BalancedPair at hb; omega
  have hm : b+1=m := by omega
  by_cases hn : n%4=1
  · have hn' : 4*q+1=n := by omega
    obtain ⟨t,ht,hl⟩ := pair_odd_one q b hb'
    have hbal := balanced_odd_one q b (by rwa [hn',hm])
    rw [hn',hm] at hl
    have hA : (oddNext n m).1=b+q := by simp only [oddNext,show n%4≠3 by omega,ite_false,Nat.add_zero,b,q]
    have hB : (oddNext n m).2=3*(q+2) := rfl
    exact ⟨t,ht,by rwa [hA,hB],by rwa [hA,hB]⟩
  · have hn' : 4*q+3=n := by omega
    obtain ⟨t,ht,hl⟩ := pair_odd_three q b hb'
    have hbal := balanced_odd_three q b (by rwa [hn',hm])
    rw [hn',hm] at hl
    have hA : (oddNext n m).1=b+q+1 := by simp only [oddNext,show n%4=3 by omega,ite_true,b,q]
    have hB : (oddNext n m).2=3*(q+2) := rfl
    exact ⟨t,ht,by rwa [hA,hB],by rwa [hA,hB]⟩

/-- Two exact translating rays for the odd-first map. Their union is a
genuine nonhalting basin, independent of the unproved hard-pair cases. -/
def OddAttractor (n m : Nat) : Prop :=
  (∃ q, n=4*q+1 ∧ m=3*q) ∨ (∃ q, n=4*q+3 ∧ m=3*(q+3))

theorem oddAttractor_odd {n m : Nat} (h : OddAttractor n m) : n%2=1 := by
  rcases h with ⟨q,h1,h2⟩|⟨q,h1,h2⟩ <;> omega

theorem oddAttractor_next {n m : Nat} (h : OddAttractor n m) (hb : BalancedPair n m) :
    OddAttractor (oddNext n m).1 (oddNext n m).2 := by
  rcases h with ⟨q,rfl,rfl⟩|⟨q,rfl,rfl⟩
  · have hq : 0<q := by unfold BalancedPair at hb; omega
    right
    refine ⟨q-1,?_,?_⟩ <;> simp only [oddNext,show (4*q+1)%4≠3 by omega,ite_false,Nat.add_zero] <;> omega
  · left
    refine ⟨q+2,?_,?_⟩ <;> simp only [oddNext,show (4*q+3)%4=3 by omega,ite_true] <;> omega

/-- Distance of the signed imbalance 4*(m/3)-n from four. Nat
subtraction in both directions avoids any appeal to real arithmetic. -/
def oddDistance (n m : Nat) : Nat :=
  (4*(m/3)-(n+4))+((n+4)-4*(m/3))

/-- If two consecutive pairs have odd first runs and the first pair is
not in the translating attractor, the distance strictly decreases.
This is the discrete contraction, including the small imbalance cases. -/
theorem oddDistance_decreases (n m : Nat) (hb : BalancedPair n m)
    (ho : n%2=1) (hno : ¬OddAttractor n m)
    (ho' : (oddNext n m).1%2=1) :
    oddDistance (oddNext n m).1 (oddNext n m).2 < oddDistance n m := by
  have hm : m%3=0 := hb.2.2.1
  have hp : 0<m := hb.2.1
  by_cases hn : n%4=1
  · have hx : 4*(m/3) + 1 ≠ n := by
      intro he
      apply hno
      exact Or.inl ⟨n/4,by omega,by omega⟩
    simp only [oddDistance,oddNext,show n%4≠3 by omega,ite_false,Nat.add_zero] at ho' ⊢
    omega
  · have hx : 4*(m/3) ≠ n+9 := by
      intro he
      apply hno
      exact Or.inr ⟨n/4,by omega,by omega⟩
    simp only [oddDistance,oddNext,show n%4=3 by omega,ite_true] at ho' ⊢
    omega

/-- Every odd excursion ends at an even first run or in the explicit
infinite translating basin. No numerical iteration cutoff is used. -/
theorem odd_chain_normalizes (n m : Nat) (hb : BalancedPair n m) (ho : n%2=1) :
    ∃ t a b, BalancedPair a b ∧ (a%2=0 ∨ OddAttractor a b) ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b]) := by
  by_cases hc : OddAttractor n m
  · exact ⟨0,n,m,hb,Or.inr hc,live_exact rfl⟩
  obtain ⟨t,ht,hb',hl⟩ := oddNext_live n m hb ho
  by_cases he : (oddNext n m).1%2=0
  · exact ⟨t,_,_,hb',Or.inl he,hl⟩
  have ho' : (oddNext n m).1%2=1 := by omega
  obtain ⟨u,a,b,hb'',hh,h2⟩ := odd_chain_normalizes (oddNext n m).1 (oddNext n m).2 hb' ho'
  exact ⟨t+u,a,b,hb'',hh,live_join hl h2⟩
termination_by oddDistance n m
decreasing_by exact oddDistance_decreases n m hb ho hc ho'

theorem odd_attractor_long (n m : Nat) (hb : BalancedPair n m) (ho : OddAttractor n m) (k : Nat) :
    ∃ t a b, k≤t ∧ BalancedPair a b ∧ OddAttractor a b ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b]) := by
  induction k with
  | zero => exact ⟨0,n,m,by omega,hb,ho,live_exact rfl⟩
  | succ k ih =>
    obtain ⟨t,a,b,ht,hbal,hattr,hl⟩ := ih
    obtain ⟨u,hu,hbal',h2⟩ := oddNext_live a b hbal (oddAttractor_odd hattr)
    exact ⟨t+u,_,_,by omega,hbal',oddAttractor_next hattr hbal,live_join hl h2⟩

theorem never_of_odd_attractor_reached (t n m : Nat) (hb : BalancedPair n m) (ha : OddAttractor n m)
    (hr : LiveAt t ⟨0,[],[]⟩ (sect [] 1 [n,m]))
    (M : Machine) (hm : compatible p M) : NeverHalts M := by
  apply never_of_long_prefixes _ M hm
  intro k
  obtain ⟨u,a,b,hu,_,_,h2⟩ := odd_attractor_long n m hb ha k
  obtain ⟨z,hz,_⟩ := live_join hr h2
  exact ⟨t+u,z,by omega,hz⟩

def RayPair (n m : Nat) : Prop :=
  BalancedPair n m ∧ (m+3=3*n ∨ m+6=3*n)

/-- Authentic entry to the one-parameter ray family. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem ray_entry_run :
    markedSectionRun 2576 initialSection = some (341992,⟨[],1,[67,198]⟩) := by rfl

theorem ray_entry : LiveAt 341993 ⟨0,[],[]⟩ (sect [] 1 [67,198]) :=
  live_join sect_entry (markedSectionRun_live ray_entry_run)

def RayOrAttractor (n m : Nat) : Prop :=
  BalancedPair n m ∧ (m+3=3*n ∨ m+6=3*n ∨ OddAttractor n m)

def RayClosure : Prop :=
  ∀ n m, RayPair n m →
    ∃ t a b, 0<t ∧ RayOrAttractor a b ∧ LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b])

theorem ray_or_attractor_step (hc : RayClosure) (n m : Nat) (h : RayOrAttractor n m) :
    ∃ t a b, 0<t ∧ RayOrAttractor a b ∧ LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b]) := by
  obtain ⟨hb,hr|hr|ha⟩ := h
  · exact hc n m ⟨hb,Or.inl hr⟩
  · exact hc n m ⟨hb,Or.inr hr⟩
  · obtain ⟨t,ht,hbal,hl⟩ := oddNext_live n m hb (oddAttractor_odd ha)
    exact ⟨t,_,_,ht,⟨hbal,Or.inr (Or.inr (oddAttractor_next ha hb))⟩,hl⟩

theorem ray_long_prefix (hc : RayClosure) (k : Nat) :
    ∃ t a b, k≤t ∧ RayOrAttractor a b ∧ LiveAt t ⟨0,[],[]⟩ (sect [] 1 [a,b]) := by
  induction k with
  | zero => exact ⟨341993,67,198,by omega,by unfold RayOrAttractor BalancedPair; decide,ray_entry⟩
  | succ k ih =>
    obtain ⟨t,a,b,ht,hb,hl⟩ := ih
    obtain ⟨u,A,B,hu,hb',h2⟩ := ray_or_attractor_step hc a b hb
    exact ⟨t+u,A,B,by omega,hb',live_join hl h2⟩

/-- A one-parameter arithmetic closure, rather than a two-parameter
balanced cone closure, is sufficient for all 25 compatible machines. -/
theorem never_of_ray_closure (hc : RayClosure) (M : Machine) (hm : compatible p M) : NeverHalts M := by
  apply never_of_long_prefixes _ M hm
  intro k
  obtain ⟨t,a,b,ht,_,z,hz,_⟩ := ray_long_prefix hc k
  exact ⟨t,z,ht,hz⟩

#print axioms oddNext_live
#print axioms oddDistance_decreases
#print axioms odd_chain_normalizes
#print axioms never_of_odd_attractor_reached
#print axioms ray_entry
#print axioms never_of_ray_closure
end BB6Coverage.Agent47H081
