import PeriodExtraction
import SignedPeriodType
import SignedPrimitivePowerNoGo
import SignedDoubledGapNoGo

namespace SignedPairMacroBridge
open PeriodicMacro FiniteCyclicValuation BB429PeriodExtraction

/-- The repository's finite cyclic predecessor satisfies the modular
    translation identity required by least_period_separates. -/
private theorem predIter_mod {p : Nat} (hp : 0<p) (k : Nat) (a : Fin p) :
    ((predIter hp k a).val+k)%p=a.val := by
  induction k with
  | zero => simp [predIter,Nat.mod_eq_of_lt a.isLt]
  | succ k ih =>
    let b := predIter hp k a
    change ((pred hp b).val+(k+1))%p=a.val
    change (b.val+k)%p=a.val at ih
    unfold pred
    split
    · rename_i hzero
      have heq : p-1+(k+1)=p+(b.val+k) := by omega
      rw [Fin.val_mk,heq,Nat.add_mod_left,ih]
    · rename_i hne
      have heq : b.val-1+(k+1)=b.val+k := by omega
      rw [Fin.val_mk,heq,ih]

/-- Extract exactly the source letters from consecutive pair indices. -/
def sourceWord (g : Nat → Nat) (t : Nat → Bool) (a : Nat) : Nat → List Letter
  | 0 => []
  | n+1 => ⟨g a,t a⟩ :: sourceWord g t (a+1) n

@[simp] theorem sourceWord_length (g : Nat → Nat) (t : Nat → Bool)
    (a n : Nat) : (sourceWord g t a n).length=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [sourceWord,ih]

theorem sourceWord_getD (g : Nat → Nat) (t : Nat → Bool)
    (a n i : Nat) (hi : i<n) :
    (sourceWord g t a n).getD i defaultLetter=⟨g (a+i),t (a+i)⟩ := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [sourceWord]
    | succ i =>
      simp only [sourceWord,List.getD_cons_succ]
      rw [ih (a+1) i (by omega)]
      congr 1 <;> congr 1 <;> omega

theorem sourceWord_mem (g : Nat → Nat) (t : Nat → Bool)
    (a n : Nat) (x : Letter) (hx : x∈sourceWord g t a n) :
    ∃ i, i<n ∧ x=⟨g (a+i),t (a+i)⟩ := by
  induction n generalizing a with
  | zero => simp [sourceWord] at hx
  | succ n ih =>
    simp only [sourceWord,List.mem_cons] at hx
    rcases hx with he | ht
    · exact ⟨0,by omega,by simpa using he⟩
    · obtain ⟨i,hi,he⟩ := ih (a+1) ht
      refine ⟨i+1,by omega,?_⟩
      rw [he]
      congr 1 <;> congr 1 <;> omega

theorem sourceWord_at_mem (g : Nat → Nat) (t : Nat → Bool)
    (a n i : Nat) (hi : i<n) :
    (⟨g (a+i),t (a+i)⟩ : Letter)∈sourceWord g t a n := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [sourceWord]
    | succ i =>
      apply List.mem_cons.mpr
      right
      have he : a+(i+1)=a+1+i := by omega
      rw [he]
      exact ih (a+1) i (by omega)

theorem sourceWord_walk (g : Nat → Nat) (t : Nat → Bool)
    (u D : Nat → Nat)
    (h : ∀ i, PairRun (t i) (g i) (u i) (D i) (u (i+1)) (D (i+1)))
    (a n : Nat) : SourceWalk (sourceWord g t a n)
      (u a) (D a) (u (a+n)) (D (a+n)) := by
  induction n generalizing a with
  | zero => simpa [sourceWord] using SourceWalk.nil (u a) (D a)
  | succ n ih =>
    have he : a+n.succ=a+1+n := by omega
    rw [he]
    exact SourceWalk.cons (h a) (ih (a+1))

theorem sourceWord_append (g : Nat → Nat) (t : Nat → Bool)
    (a p q : Nat) : sourceWord g t a (p+q)=
      sourceWord g t a p ++ sourceWord g t (a+p) q := by
  induction p generalizing a with
  | zero => simp [sourceWord]
  | succ p ih =>
    rw [Nat.succ_add]
    simp only [sourceWord,List.cons_append]
    rw [ih]
    have he : a+1+p=a+(p+1) := by omega
    rw [he]

theorem sourceWord_period (g : Nat → Nat) (t : Nat → Bool) (p : Nat)
    (hg : ∀ i, g (i+p)=g i) (ht : ∀ i, t (i+p)=t i)
    (a n : Nat) : sourceWord g t (a+p) n=sourceWord g t a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [sourceWord,hg,ht]
    have he : a+p+1=a+1+p := by omega
    rw [he,ih]

theorem sourceWord_flip (g : Nat → Nat) (t : Nat → Bool) (p : Nat)
    (hg : ∀ i, g (i+p)=g i) (ht : ∀ i, t (i+p)= !(t i))
    (a n : Nat) : sourceWord g t (a+p) n=flipWord (sourceWord g t a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [sourceWord,hg,ht,flipWord,List.map_cons,flipLetter]
    have he : a+p+1=a+1+p := by omega
    rw [he,ih]
    rfl

/-- Every finite block of a periodic typed letter stream is identically
    repeated at aligned indices. -/
theorem sourceWord_repeat (g : Nat → Nat) (t : Nat → Bool) (p : Nat)
    (hg : ∀ i, g (i+p)=g i) (ht : ∀ i, t (i+p)=t i)
    (i : Nat) : sourceWord g t (p*i) p=sourceWord g t 0 p := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,sourceWord_period g t p hg ht,ih]

theorem sourceWord_repeat_walk (g : Nat → Nat) (t : Nat → Bool)
    (u D : Nat → Nat) (p : Nat)
    (h : ∀ i, PairRun (t i) (g i) (u i) (D i) (u (i+1)) (D (i+1)))
    (hg : ∀ i, g (i+p)=g i) (ht : ∀ i, t (i+p)=t i) (i : Nat) :
    SourceWalk (sourceWord g t 0 p)
      (u (p*i)) (D (p*i)) (u (p*(i+1))) (D (p*(i+1))) := by
  have hw := sourceWord_walk g t u D h (p*i) p
  rwa [sourceWord_repeat g t p hg ht i,← Nat.mul_succ] at hw

/-- Primitive positive period of the exponent function gives precisely the
    finite cyclic primitivity required by the existing no-go theorem. -/
theorem sourceWord_primitive (g : Nat → Nat) (t : Nat → Bool) (p : Nat)
    (hp : Period g p) (hm : ∀ d, 0<d → d<p → ¬ Period g d) :
    CyclicPrimitive (by simpa using hp.1 : 0<(sourceWord g t 0 p).length)
      (slopeExponentFun (sourceWord g t 0 p)) := by
  have he : (sourceWord g t 0 p).length=p := sourceWord_length g t 0 p
  -- Transporting the finite index type along length equality is best
  -- handled by an abstract list with the same length and access rule.
  have aux : ∀ (w : List Letter) (hw : w.length=p)
      (hget : ∀ i, i<p → (w.getD i defaultLetter).j=g i),
      CyclicPrimitive (by rw [hw]; exact hp.1 : 0<w.length) (slopeExponentFun w) := by
    intro w hw hget
    -- Substitute p using the exact word length; the periodicity hypotheses
    -- now refer directly to the Fin type used by the packing theorem.
    subst p
    intro a b hab
    obtain ⟨k,hk,hkle,hneq⟩ := least_period_separates hp hm
      (predIter hp.1) (predIter_mod hp.1) a b hab
    refine ⟨k,hk,hkle,?_⟩
    simpa only [slopeExponentFun,hget _ (Fin.isLt _)] using hneq
  apply aux _ he
  intro i hi
  rw [sourceWord_getD g t 0 p i hi]
  simp

/-- Source pair guards provide the exact type automaton. -/
theorem pair_type_rule (g : Nat → Nat) (t : Nat → Bool) (u D : Nat → Nat)
    (h : ∀ i, PairRun (t i) (g i) (u i) (D i) (u (i+1)) (D (i+1))) :
    ∀ i, t (i+1)=if g i%2=0 then t i else !(t i) := by
  intro i
  have ht := successive_pair_type_parity (h i) (h (i+1))
  by_cases he : g i%2=0
  · simp [he,(ht.mpr he).symm]
  · have hne : t i≠t (i+1) := fun h => he (ht.mp h)
    cases h0:t i <;> cases h1:t (i+1) <;> simp_all

private theorem pairRun_positive {b : Bool} {j u D v d' : Nat}
    (h : PairRun b j u D v d') : 0<j := by
  cases h <;> assumption

private theorem pairRun_even {b : Bool} {j u D v d' : Nat}
    (h : PairRun b j u D v d') : D%2=0 := by
  cases h <;> omega

/-- A whole one-sided exact pair-run orbit with a positive F gap cannot have
    a periodic exponent schedule. The finite source power obstructions
    are applied only to actual extracted consecutive source blocks. -/
theorem source_no_periodic_pair_orbit
    (g : Nat → Nat) (t : Nat → Bool) (u D : Nat → Nat)
    (h : ∀ i, PairRun (t i) (g i) (u i) (D i) (u (i+1)) (D (i+1)))
    (hlarge : ∃ i, 1<g i) (p0 : Nat) (hp0 : Period g p0) : False := by
  obtain ⟨p,hp,hmin⟩ := least_period g p0 hp0
  have hpos : ∀ i, 0<g i := fun i => pairRun_positive (h i)
  have hpPos := hp.1
  cases p with
  | zero => omega
  | succ k =>
    let p := k+1
    let x : Letter := ⟨g 0,t 0⟩
    let xs := sourceWord g t 1 k
    let core := sourceWord g t 0 p
    have hc : core=x::xs := rfl
    have hlen : core.length=p := sourceWord_length g t 0 p
    have hj : ∀ y : Letter, y∈core → 0<y.j := by
      intro y hy
      obtain ⟨i,_,he⟩ := sourceWord_mem g t 0 p y hy
      rw [he]
      exact hpos _
    have hlg : ∃ y : Letter, y∈core ∧ 1<y.j := by
      obtain ⟨i,hi⟩ := hlarge
      let z := i%p
      have hz : z<p := Nat.mod_lt _ hp.1
      refine ⟨⟨g z,t z⟩,?_,?_⟩
      · simpa [core] using sourceWord_at_mem g t 0 p z hz
      · rw [value_mod hp i] at hi
        exact hi
    have hprim := sourceWord_primitive g t p hp hmin
    have hj' : ∀ y : Letter, y∈x::xs → 0<y.j := hj
    have hlg' : ∃ y : Letter, y∈x::xs ∧ 1<y.j := hlg
    have hprim' : CyclicPrimitive (by simp : 0<(x::xs).length)
        (slopeExponentFun (x::xs)) := hprim
    let r0 := (6*u 0+D 0)/2
    have hD0 : D 0%2=0 := pairRun_even (h 0)
    have hr0 : 6*u 0+D 0=2*r0 := by dsimp [r0]; omega
    have htype := pair_type_rule g t u D h
    have hM : 4≤M (x::xs) := M_ge_four x xs (hj' x (by simp))
    rcases type_period_or_flip hp htype with hs | hf
    · obtain ⟨n,hn⟩ := exists_power_above (by omega : 2≤M (x::xs))
          (B := 2*((r0+2*T (x::xs))/3))
      apply source_no_primitive_finite_power x xs
        (fun i => u (p*i)) (fun i => D (p*i)) n r0
      · intro i _
        have hw := sourceWord_repeat_walk g t u D p h hp.2 hs i
        change SourceWalk core _ _ _ _ at hw
        simpa [hc] using hw
      · simpa using hr0
      · exact hn
      · exact hj'
      · exact hlg'
      · exact hprim'
    · let q := p+p
      let full := (x::xs)++flipWord (x::xs)
      have hqg : ∀ i, g (i+q)=g i := by
        intro i
        dsimp [q]
        rw [← Nat.add_assoc,hp.2,hp.2]
      have hqt : ∀ i, t (i+q)=t i := flip_double_period hf
      have hword : sourceWord g t 0 q=full := by
        dsimp [q,full]
        rw [sourceWord_append,show 0+p=p by omega]
        have he := sourceWord_flip g t p hp.2 hf 0 p
        simp only [Nat.zero_add] at he
        rw [he]
        change core++flipWord core=(x::xs)++flipWord (x::xs)
        rw [hc]
      have hMF : 4≤M full := by
        change 4≤M (x::(xs++flipWord (x::xs)))
        exact M_ge_four x _ (hj' x (by simp))
      obtain ⟨n,hn⟩ := exists_power_above (by omega : 2≤M full)
          (B := 2*((r0+2*T full)/3))
      apply source_no_doubled_gap_finite_power x xs
        (fun i => u (q*i)) (fun i => D (q*i)) n r0
      · intro i _
        have hw := sourceWord_repeat_walk g t u D q h hqg hqt i
        rw [hword] at hw
        exact hw
      · simpa using hr0
      · exact hn
      · exact hj'
      · exact hlg'
      · exact hprim'

/-- Eventual periodicity is ruled out on every tail that has a genuine F gap.
    The existing infinite signed compression theorem supplies infinitely many
    F blocks, so its only remaining integration obligation is to extract
    the exact pair-indexed trajectory. -/
theorem source_no_eventually_periodic_pair_orbit
    (g : Nat → Nat) (t : Nat → Bool) (u D : Nat → Nat)
    (h : ∀ i, PairRun (t i) (g i) (u i) (D i) (u (i+1)) (D (i+1)))
    (hlarge : ∀ N, ∃ i, N≤i ∧ 1<g i) (N p : Nat) (hp : 0<p)
    (hper : ∀ i, g (N+i+p)=g (N+i)) : False := by
  obtain ⟨i,hi,hgi⟩ := hlarge N
  have hh : ∀ k, PairRun (t (N+k)) (g (N+k)) (u (N+k)) (D (N+k))
      (u (N+(k+1))) (D (N+(k+1))) := by
    intro k
    simpa [Nat.add_assoc] using h (N+k)
  have hl : ∃ k, 1<g (N+k) := ⟨i-N,by rw [show N+(i-N)=i by omega]; exact hgi⟩
  exact source_no_periodic_pair_orbit (fun k => g (N+k)) (fun k => t (N+k))
    (fun k => u (N+k)) (fun k => D (N+k)) hh hl p ⟨hp,fun i => by simpa [Nat.add_assoc] using hper i⟩

#print axioms source_no_periodic_pair_orbit
#print axioms source_no_eventually_periodic_pair_orbit

end SignedPairMacroBridge
