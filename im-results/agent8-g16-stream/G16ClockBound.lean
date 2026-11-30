import G16OrbitBridge

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace G16ClockBound
open G16CountedFamily G16CountedOrbit G16OrbitBridge G16Bridge

/-- Entrywise upper bounds common to the sixteen verified primitive clocks. -/
structure Bounded (c : Clock) : Prop where
  round : c.round≤21
  even : c.even≤28
  odd : c.odd≤21
  cross : c.cross≤9
  tail : c.tail≤353
  top : c.top≤16
  ls : c.ls≤19
  ls1 : c.ls1≤20
  ls2 : c.ls2≤47
  ls3 : c.ls3≤17
  start : c.start≤1411

theorem zig_le {c : Clock} (H : Bounded c) (M k b : Nat)
    (hM : 20≤M) (hk : b+2*k≤M+2) :
    zigCost c k b≤(6*M)*k := by
  induction k with
  | zero => simp [zigCost]
  | succ k ih =>
    rw [zigCost,Nat.mul_succ]
    have h := ih (by omega)
    have hr : roundCost c (b+2*k)≤6*M := by
      unfold roundCost
      have h0 := H.round
      omega
    omega

theorem even_local {c : Clock} (H : Bounded c) (fam : Bool)
    (M x j : Nat) (hM : 20≤M) (hx : 3≤x) (hU : 2*j+2+x≤M) :
    evenStageCost c fam x j + crossCost c (j+1) ≤ (16*M)*(j+3) := by
  have hk : j+pick fam 0 2≤j+2 := by cases fam <;> simp [pick]
  have hb : pick fam 1 0+2*(j+pick fam 0 2)≤M+2 := by
    cases fam <;> simp [pick] <;> omega
  have hz := Nat.le_trans (zig_le H M _ _ hM hb)
    (Nat.mul_le_mul_left (6*M) hk)
  have he : evenCost c fam (pick fam (x+j-2) (x+j+1))≤4*M := by
    have h0 := H.even
    cases fam <;> simp [evenCost,pick] <;> omega
  have hc : crossCost c (j+1)≤2*M := by
    have h0 := H.cross
    unfold crossCost
    omega
  have hs : evenStageCost c fam x j+crossCost c (j+1)≤(6*M)*(j+2)+6*M := by
    unfold evenStageCost
    omega
  calc
    _ ≤ (6*M)*(j+2)+6*M := hs
    _ = (6*M)*(j+3) := by simp only [Nat.mul_add]; omega
    _ ≤ (16*M)*(j+3) := Nat.mul_le_mul_right _ (by omega)

theorem final_local {c : Clock} (H : Bounded c) (fam : Bool)
    (M x j : Nat) (hM : 20≤M) (hU : 2*j+2+x≤M) :
    topStageCost c fam x j+crossCost c (j+1)≤(16*M)*(j+1) := by
  have hk : j+pick fam 0 2≤j+2 := by cases fam <;> simp [pick]
  have hb : pick fam 1 0+2*(j+pick fam 0 2)≤M+2 := by
    cases fam <;> simp [pick] <;> omega
  have hz := Nat.le_trans (zig_le H M _ _ hM hb)
    (Nat.mul_le_mul_left (6*M) hk)
  have ht : topCost c (x+j+pick fam 0 1)≤2*M := by
    have h0 := H.top
    cases fam <;> simp [topCost,pick] <;> omega
  have hc : crossCost c (j+1)≤2*M := by
    have h0 := H.cross
    unfold crossCost
    omega
  have hs : topStageCost c fam x j+crossCost c (j+1)≤(6*M)*(j+2)+4*M := by
    unfold topStageCost
    omega
  have hm : (6*M)*j≤(16*M)*j := Nat.mul_le_mul_right _ (by omega)
  simp only [Nat.mul_add] at hs ⊢
  omega

theorem odd_local {c : Clock} (H : Bounded c) (fam : Bool)
    (M j : Nat) (rr : List Nat) (hM : 20≤M) (hU : 2*j+3≤M) :
    oddStageCost c fam j rr≤(16*M)*(2*j+3)+passCost c rr := by
  have hk : j+pick fam 0 2≤j+2 := by cases fam <;> simp [pick]
  have hb : pick fam 2 1+2*(j+pick fam 0 2)≤M+2 := by
    cases fam <;> simp [pick] <;> omega
  have hz := Nat.le_trans (zig_le H M _ _ hM hb)
    (Nat.mul_le_mul_left (6*M) hk)
  have ho : oddCost c (j+pick fam 2 3)≤3*M := by
    have h0 := H.odd
    cases fam <;> simp [oddCost,pick] <;> omega
  have hs : oddStageCost c fam j rr≤(6*M)*(j+2)+3*M+passCost c rr := by
    unfold oddStageCost
    omega
  have hm : (6*M)*j≤(16*M)*j := Nat.mul_le_mul_right _ (by omega)
  simp only [Nat.mul_add,← Nat.mul_assoc] at hs ⊢
  have hm2 : (16*M)*j≤((16*M)*2)*j := Nat.mul_le_mul_right _ (by omega)
  omega

theorem lsEven_local {c : Clock} (H : Bounded c) (fam : Bool)
    (M j : Nat) (hM : 20≤M) (hU : 2*j+4≤M) :
    lsEvenCost c fam j+crossCost c (j+1)≤(16*M)*(j+3) := by
  have hk : j+pick fam 0 1≤j+1 := by cases fam <;> simp [pick]
  have hb : pick fam 1 0+2*(j+pick fam 0 1)≤M+2 := by
    cases fam <;> simp [pick] <;> omega
  have hz := Nat.le_trans (zig_le H M _ _ hM hb)
    (Nat.mul_le_mul_left (6*M) hk)
  have hl : lsCost c (2*j+pick fam 0 1)≤2*M := by
    have h0 := H.ls
    cases fam <;> simp [lsCost,pick] <;> omega
  have ht : topCost c (j+pick fam 0 1)≤2*M := by
    have h0 := H.top
    cases fam <;> simp [topCost,pick] <;> omega
  have hc : crossCost c (j+1)≤2*M := by
    have h0 := H.cross
    unfold crossCost
    omega
  have hs : lsEvenCost c fam j+crossCost c (j+1)≤(6*M)*(j+1)+6*M := by
    unfold lsEvenCost
    omega
  have hm : (6*M)*j≤(16*M)*j := Nat.mul_le_mul_right _ (by omega)
  simp only [Nat.mul_add] at hs ⊢
  omega

theorem lsOdd_local {c : Clock} (H : Bounded c) (fam : Bool)
    (M j : Nat) (hM : 20≤M) (hU : 2*j+1≤M) :
    lsOddCost c fam j ≤ (16*M)*(2*j+1) := by
  cases fam with
  | false =>
    cases j with
    | zero =>
      simp [lsOddCost]
      have h0 := H.ls1
      omega
    | succ k =>
      have hb : 1+2*k≤M+2 := by omega
      have hz := zig_le H M k 1 hM hb
      have hl : lsCost c (2*k)≤2*M := by
        have h0 := H.ls
        unfold lsCost
        omega
      have ho : oddCost c (k+2)≤3*M := by
        have h0 := H.odd
        unfold oddCost
        omega
      simp only [lsOddCost, Bool.false_eq_true, ite_false]
      have hm : (6*M)*k≤(16*M)*k := Nat.mul_le_mul_right _ (by omega)
      have hm2 : (16*M)*k≤((16*M)*2)*k := Nat.mul_le_mul_right _ (by omega)
      rw [show 2*(k+1)+1=2*k+3 by omega,Nat.mul_add,← Nat.mul_assoc]
      omega
  | true =>
    cases j with
    | zero =>
      simp [lsOddCost]
      have h0 := H.ls1
      omega
    | succ j =>
      cases j with
      | zero =>
        simp [lsOddCost]
        have h0 := H.ls3
        omega
      | succ k =>
        have hb : 2+2*k≤M+2 := by omega
        have hz := zig_le H M k 2 hM hb
        have hl : lsCost c (2*k+1)≤2*M := by
          have h0 := H.ls
          unfold lsCost
          omega
        have ho : oddCost c (k+2)≤3*M := by
          have h0 := H.odd
          unfold oddCost
          omega
        simp only [lsOddCost,ite_true]
        have hm : (6*M)*k≤(16*M)*k := Nat.mul_le_mul_right _ (by omega)
        have hm2 : (16*M)*k≤((16*M)*2)*k := Nat.mul_le_mul_right _ (by omega)
        rw [show 2*(k+1+1)+1=2*k+5 by omega,Nat.mul_add,← Nat.mul_assoc]
        omega

/-- Charge every stored run's eventual cross cost when it is created. The
    remaining fuel decreases by the size of the processed carry; telescoping
    avoids multiplying the worst per-round cost by the worst depth. -/
theorem top_cost {c : Clock} (H : Bounded c) (fam : Bool)
    (M fuel p : Nat) (rr : List Nat) (hM : 20≤M)
    (hf : p≤fuel) (hp : 1≤p) (hU : p≤M) :
    (clockTop c fam fuel p rr).cost≤(16*M)*p+passCost c rr := by
  induction fuel generalizing p rr with
  | zero => omega
  | succ fuel ih =>
    rw [clockTop]
    by_cases h2 : p=2
    · subst p
      simp only [ite_true]
      have hl := H.ls2
      omega
    · rw [if_neg h2]
      by_cases he : p%2=0
      · rw [if_pos he]
        let j := p/2-2
        have hj : p=2*j+4 := by dsimp [j]; omega
        have hrec := ih (p/2-1) ((p/2+1)::rr) (by omega) (by omega) (by omega)
        have hloc := lsEven_local H fam M j hM (by omega)
        have hpred : p/2-1=j+1 := by dsimp [j]; omega
        have hcross : p/2+1-2=j+1 := by dsimp [j]; omega
        simp only [passCost,hcross] at hrec
        change lsEvenCost c fam j+(clockTop c fam fuel (p/2-1) ((p/2+1)::rr)).cost≤_
        rw [hpred] at hrec ⊢
        have hsum : (16*M)*(j+1)+(16*M)*(j+3)=(16*M)*p := by rw [← Nat.mul_add]; congr 1; omega
        omega
      · rw [if_neg he]
        let j := (p-1)/2
        have hj : p=2*j+1 := by dsimp [j]; omega
        have hloc := lsOdd_local H fam M j hM (by omega)
        change lsOddCost c fam j+passCost c rr≤_
        rw [← hj] at hloc
        omega

theorem carry_cost {c : Clock} (H : Bounded c) (fam : Bool)
    (M r x : Nat) (t rr : List Nat) (hM : 20≤M)
    (hr : 2≤r) (hv : Valid (x::t)) (hU : r+x+t.sum≤M) :
    (clockCarry c fam r (x::t) rr).cost≤
      (16*M)*(r+x+t.sum)+passCost c rr := by
  induction t generalizing r x rr with
  | nil =>
    rw [clockCarry]
    by_cases he : r%2=0
    · rw [if_pos he]
      let j := r/2-1
      have hj : r=2*j+2 := by dsimp [j]; omega
      have hloc := final_local H fam M x j hM (by simp at hU; omega)
      have htop := top_cost H fam M (x+r/2) (x+r/2) ((r/2+2)::rr)
        hM (by omega) (by omega) (by simp at hU; omega)
      have hc : r/2+2-2=j+1 := by dsimp [j]; omega
      simp only [passCost,hc] at htop
      change topStageCost c fam x j+(clockTop c fam (x+r/2) (x+r/2) ((r/2+2)::rr)).cost≤_
      have hsum : (16*M)*(x+r/2)+(16*M)*(j+1)=(16*M)*(r+x+[].sum) := by
        rw [← Nat.mul_add]; congr 1; simp; omega
      omega
    · rw [if_neg he]
      let j := (r-3)/2
      have hj : r=2*j+3 := by dsimp [j]; omega
      have hloc := odd_local H fam M j rr hM (by simp at hU; omega)
      change oddStageCost c fam j rr≤_
      have hmono : (16*M)*(2*j+3)≤(16*M)*(r+x+[].sum) := Nat.mul_le_mul_left _ (by simp; omega)
      omega
  | cons q ll ih =>
    rw [clockCarry]
    by_cases he : r%2=0
    · rw [if_pos he]
      let j := r/2-1
      have hj : r=2*j+2 := by dsimp [j]; omega
      have hx : 3≤x := hv.1
      have hU' : r+x+q+ll.sum≤M := by simp only [List.sum_cons] at hU; omega
      have hloc := even_local H fam M x j hM hx (by omega)
      have hrec := ih (x+r/2-2) q ((r/2+2)::rr) (by omega) hv.2 (by omega)
      have hc : r/2+2-2=j+1 := by dsimp [j]; omega
      simp only [passCost,hc] at hrec
      change evenStageCost c fam x j+(clockCarry c fam (x+r/2-2) (q::ll) ((r/2+2)::rr)).cost≤_
      have hsum : (16*M)*(x+r/2-2+q+ll.sum)+(16*M)*(j+3)=
          (16*M)*(r+x+(q::ll).sum) := by
        rw [← Nat.mul_add]; congr 1; simp only [List.sum_cons]; omega
      omega
    · rw [if_neg he]
      let j := (r-3)/2
      have hj : r=2*j+3 := by dsimp [j]; omega
      have hloc := odd_local H fam M j rr hM (by omega)
      change oddStageCost c fam j rr≤_
      have hmono : (16*M)*(2*j+3)≤(16*M)*(r+x+(q::ll).sum) := Nat.mul_le_mul_left _ (by omega)
      omega

theorem section_cost {c : Clock} (H : Bounded c) (fam : Bool)
    (s : List Nat) (hv : Valid s) (hl : 2≤s.length) :
    (clockStep c fam s).cost+1≤32*(s.sum+20)*(s.sum+20) := by
  cases s with
  | nil => simp at hl
  | cons x t =>
    cases t with
    | nil => simp at hl
    | cons q ll =>
      let M := (x::q::ll).sum+20
      have hM : 20≤M := by dsimp [M]; omega
      have hU : x+2+q+ll.sum≤M := by dsimp [M]; omega
      have hcarry := carry_cost H fam M (x+2) q ll [] hM (by omega) hv.2 hU
      have htail : tailCost c fam (x-3)≤20*M := by
        have ht := H.tail
        cases fam <;> simp [tailCost,pick] <;> omega
      have hpass : passCost c []≤33 := by
        have hc := H.cross
        simp [passCost,crossCost]
        omega
      change tailCost c fam (x-3)+(clockCarry c fam (x+2) (q::ll) []).cost+1≤32*M*M
      have hm : (16*M)*(x+2+q+ll.sum)≤(16*M)*M := Nat.mul_le_mul_left _ hU
      have hm2 : (16*M)*M≤(32*M)*M := Nat.mul_le_mul_right _ (by omega)
      have hm3 : (16*M)*20≤(16*M)*M := Nat.mul_le_mul_left _ hM
      have hsum : (16*M)*M+(16*M)*M=(32*M)*M := by rw [← Nat.add_mul]; congr 1; omega
      omega

/-- The sum of the arithmetic stack is exactly linear until the first hit. -/
theorem top_mass (fuel p : Nat) (hf : p≤fuel) (hp : 1≤p) (hn : noPower p) :
    (top fuel p).sum=p+4 := by
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    rw [top]
    by_cases he : p%2=0
    · rw [if_pos he]
      have h2 : p≠2 := fun h => hn ⟨2,by simp [h]⟩
      have hr := ih (p/2-1) (by omega) (by omega) (noPower_even he hn)
      simp only [List.sum_cons,hr]
      omega
    · rw [if_neg he]
      simp
      omega

theorem carry_mass (r x : Nat) (t : List Nat) (hr : 2≤r)
    (hv : Valid (x::t)) (hs : safe (specCarry r (x::t)).2) :
    (specCarry r (x::t)).1.sum=r+x+t.sum+6 := by
  induction t generalizing r x with
  | nil =>
    by_cases he : r%2=0
    · have hn : noPower (x+r/2) := by simpa [specCarry,he,safe] using hs
      have h := top_mass (x+r/2) (x+r/2) (by omega) (by omega) hn
      simp only [specCarry,he,ite_true,List.sum_cons,List.sum_nil,h]
      omega
    · simp [specCarry,he]
      omega
  | cons q ll ih =>
    by_cases he : r%2=0
    · have hx : 3≤x := hv.1
      have hn : safe (specCarry (x+r/2-2) (q::ll)).2 := by
        simpa [specCarry,he] using hs
      have h := ih (x+r/2-2) q (by omega) hv.2 hn
      simp only [specCarry,he,ite_true]
      change ((r/2+2)::(specCarry (x+r/2-2) (q::ll)).1).sum=_
      simp only [List.sum_cons,h]
      omega
    · simp [specCarry,he]
      omega

theorem step_mass (s : List Nat) (hv : Valid s) (hl : 2≤s.length)
    (hs : safe (specStep s).2) : (specStep s).1.sum=s.sum+8 := by
  cases s with
  | nil => simp at hl
  | cons x t =>
    cases t with
    | nil => simp at hl
    | cons q ll =>
      have h := carry_mass (x+2) q ll (by omega) hv.2 hs
      change (specCarry (x+2) (q::ll)).1.sum=(x::q::ll).sum+8
      rw [h]
      simp only [List.sum_cons]
      omega

theorem at_mass (n : Nat) (hs : PrefixSafe n) : (sAt n).sum=19+8*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : PrefixSafe n := fun i hi => hs i (by omega)
    have hv := atValid n hp
    have h := step_mass _ hv.1 hv.2 (hs n (by omega))
    rw [sAt,h,ih hp]
    omega

theorem section_at {c : Clock} (H : Bounded c) (fam : Bool) (n : Nat)
    (hs : PrefixSafe n) :
    (clockStep c fam (sAt n)).cost+1≤32*(39+8*n)*(39+8*n) := by
  have hv := atValid n hs
  have h := section_cost H fam (sAt n) hv.1 hv.2
  rw [at_mass n hs,show 19+8*n+20=39+8*n by omega] at h
  exact h

/-- Bound every cumulative clock by the maximum section charge times
    the number of sections. This is valid at the first unsafe section too. -/
theorem time_bound {c : Clock} (H : Bounded c) (fam : Bool) (n : Nat)
    (hs : PrefixSafe n) :
    timeAt c fam (n+1)+1≤1411+(n+1)*(32*(39+8*n)*(39+8*n)) := by
  let P := fun i : Nat => 32*(39+8*i)*(39+8*i)
  have hmono : ∀ i j, i≤j → P i≤P j := by
    intro i j h
    have hb : 39+8*i≤39+8*j := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 32 hb) hb
  change timeAt c fam (n+1)+1≤1411+(n+1)*P n
  induction n with
  | zero =>
    have h := section_at H fam 0 hs
    have h0 := H.start
    change timeAt c fam 0+(clockStep c fam (sAt 0)).cost+1≤_
    rw [timeAt]
    simp only [Nat.zero_add,Nat.one_mul]
    change (clockStep c fam (sAt 0)).cost+1≤P 0 at h
    omega
  | succ n ih =>
    have hp : PrefixSafe n := fun i hi => hs i (by omega)
    have h := ih hp
    have hsec := section_at H fam (n+1) hs
    change (clockStep c fam (sAt (n+1))).cost+1≤P (n+1) at hsec
    have hm := Nat.mul_le_mul_left (n+1) (hmono n (n+1) (by omega))
    rw [timeAt]
    rw [show n+1+1=n+1+1 by rfl,Nat.add_mul,Nat.one_mul]
    omega

#print axioms at_mass
#print axioms time_bound

#print axioms section_cost
end G16ClockBound
