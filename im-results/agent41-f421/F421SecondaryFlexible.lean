import F421SecondaryInduction

namespace BB6Coverage.Agent41F421.EpochWords
open F421TertiaryGuard (Cell drain QBudget)

/-- Frame invariants, independent of positional P divisibility. -/
def sFrame (a b : Nat) (cs : List PC) : Prop :=
  a=2*2^cs.length-1 ∧ 3*2^cs.length-1≤b ∧ pLower 3 cs ∧ QBudget 1 1 cs ∧ 1≤cs.length

/-- A safe A-drain may have arbitrary even terminal deletions, provided
surviving P-runs are large enough for the subsequent crossing. -/
def sDrainSafe (cs : List PC) : Prop :=
  guarded 0 (dec cs) ∧ pLower 3 (drain 0 0 (dec cs)).1

def sFlexNext (a b : Nat) (cs : List PC) : Nat × Nat × List PC :=
  let (as,A,rA) := drain 0 0 (dec cs)
  let D := 2^as.length
  (4*D-1,6*D-1,trimQ 1 as++[⟨a+3+2*A,b+1+A+rA-D⟩])

/-- General secondary cycle, including non-full-horizon even deletions. -/
theorem secondaryFlexibleCycle (a b x y : Nat) (cs : List PC) (lo hi : List TC) (c : TC) (U : List Bool)
    (hg : sFrame a b cs) (hsafe : sDrainSafe cs) (hx : 4≤x) (hy : 3≤y)
    (hxs : stailGood (lo++c::hi)) (hlo : clear lo) (hc : c.f=true) :
    let (a',b',ds) := sFlexNext a b cs
    sFrame a' b' ds ∧ reaches 1 (sbody a b x y cs (lo++c::hi) U)
      (sbody a' b' (x-1) (y-1) ds (sTouch lo++sTarget c::hi) U) := by
  rcases hg with ⟨ha,hb,hpp,hq,hlen⟩
  let M := 2^cs.length
  have hM : 2≤M := Nat.pow_le_pow_right (n:=2) (by decide) hlen
  have hv := validOf _ hpp 1 1 hq
  have hA := F421TertiaryGuard.drainQ (dec cs) 1 1 1 0 0 (by decide) (by decide) (decQBudget 1 1 cs hq)
  rcases eA : drain 0 0 (dec cs) with ⟨as,A,rA⟩
  rw [eA] at hA
  obtain ⟨hqA,hlenA,hAc⟩ := hA
  have gA := hsafe.1
  have hpAlow : pLower 3 as := by simpa [eA] using hsafe.2
  let D := 2^as.length
  have hDM : D≤M := Nat.pow_le_pow_right (n:=2) (by decide) (by simpa [dec] using hlenA)
  have hDpos : 0<D := Nat.pow_pos (by decide)
  have hAc' : D≤A+1 := by simpa [D] using hAc
  have vA := validOf _ hpAlow 2 1 hqA
  let aA := a+2+2*A
  let bA := b+1+A+rA
  let inputB := crossDirect bA (x-1) as
  have hcrossB : crossFar bA (x-1) as=inputB := crossFarEq _ _ _
  have hbudgetB : strictBudget 1 inputB := by
    dsimp [inputB]
    apply strictCrossOne
    · omega
    · exact hpAlow
    · exact qBudgetDouble 1 as hqA
    · change 2*D+2≤bA
      dsimp [bA,M] at *; omega
  have hDrainB := strictDrain 1 inputB (by decide) hbudgetB
  let outputB := strictFinish 1 inputB
  have eLenB : outputB.length=as.length+1 := by
    rw [show outputB=strictFinish 1 inputB from rfl,finishLength,show inputB=crossFar bA (x-1) as from hcrossB.symm,crossLength]
  let N := 2*D
  have hN : 2^inputB.length=N := by
    rw [←hcrossB,crossLength,Nat.pow_succ]; simp [N,D,Nat.mul_comm]
  have eB : drain 0 0 (crossFar bA (x-1) as)=(outputB,N-1,0) := by
    rw [hcrossB]; simpa [outputB,hN] using hDrainB.2
  have gB : guarded 0 (crossFar bA (x-1) as) := by rw [hcrossB]; exact hDrainB.1
  have pB : pLower 3 outputB := finishLower 1 inputB (by decide) hbudgetB
  have qB : QBudget 1 1 outputB := finishQBudget 1 inputB hbudgetB
  have vB := validOf outputB pB 1 1 qB
  cases he : outputB with
  | nil => simp [he] at eLenB
  | cons cB bs =>
    have hqB : cB.q=x-1 := by
      cases as with
      | nil =>
        simp only [outputB,inputB,crossDirect,strictFinish,List.cons.injEq,List.nil_eq] at he
        have h := congrArg F421TertiaryGuard.Cell.q he.1
        simp at h; omega
      | cons t ts =>
        simp only [outputB,inputB,crossDirect,strictFinish,List.cons.injEq] at he
        have h := congrArg F421TertiaryGuard.Cell.q he.1
        simp at h; omega
    let bB := aA+1+(N-1)
    let inputC := crossDirect bB cB.p bs
    have hcrossC : crossFar bB cB.p bs=inputC := crossFarEq _ _ _
    have hlenC : inputC.length=as.length+1 := by
      rw [←hcrossC,crossLength]; simp only [he,List.length_cons] at eLenB; omega
    have hNC : 2^inputC.length=N := by rw [hlenC,Nat.pow_succ]; simp [N,D,Nat.mul_comm]
    have hbudgetC : strictBudget 1 inputC := by
      dsimp [inputC]; apply strictCrossOne
      · exact pB cB (by rw [he]; simp)
      · exact fun t ht => pB t (by rw [he]; simp [ht])
      · rw [he] at qB; exact qB.2
      · have hh : 2*1*2^bs.length=N := by
          have hlen' : bs.length=as.length := by rw [he] at eLenB; simp at eLenB; exact eLenB
          simp [hlen',N,D]
        rw [hh]
        dsimp [bB,aA,M] at *; omega
    let ds := strictFinish 1 inputC
    have hDrainC := strictDrain 1 inputC (by decide) hbudgetC
    have eC : drain 0 0 (crossFar bB cB.p bs)=(ds,N-1,0) := by rw [hcrossC]; simpa [ds,hNC] using hDrainC.2
    have gC : guarded 0 (crossFar bB cB.p bs) := by rw [hcrossC]; exact hDrainC.1
    have lenDs : ds.length=as.length+1 := by rw [show ds=strictFinish 1 inputC from rfl,finishLength,hlenC]
    have hDs : ds=trimQ 1 as++[⟨a+3+2*A,bA-D⟩] := by
      have h := crossTwiceEq 1 bA bB (x-1) as (by decide) (fun t ht => by have hh := hpAlow t ht; omega) hqA (by dsimp [bA,M,D]; omega)
      change (match outputB with | [] => [] | c::ds => strictFinish 1 (crossDirect bB c.p ds))=_ at h
      rw [he] at h
      change ds=_ at h
      rw [h]
      simp only [Nat.one_mul]
      have hh : bB-(2*D-1)=a+3+2*A := by dsimp [bB,aA,N]; omega
      rw [show 2*2^as.length=2*D from rfl,hh]
    let a' := 1+2*(N-1)
    let b' := 1+2*(N-1)+1+(N-1)+0
    have ha' : a'=2*2^ds.length-1 := by rw [lenDs,Nat.pow_succ]; dsimp [a',N,D]; omega
    have hb' : 3*2^ds.length-1≤b' := by rw [lenDs,Nat.pow_succ]; dsimp [b',N,D]; omega
    have hqnew : QBudget 1 D [⟨a+3+2*A,bA-D⟩] := by
      refine ⟨?_,trivial⟩
      change 2+1*D≤bA-D
      dsimp [bA,M] at *; omega
    have hp' : pLower 3 ds := finishLower 1 inputC (by decide) hbudgetC
    have hq' : QBudget 1 1 ds := by rw [hDs]; apply sQAppend _ _ _ _ (trimQGood _ _ hqA); simpa [trimLength,D] using hqnew
    have htail := stailValid _ hxs
    have hxs' : svalid (lo++c::hi) := fun t ht => by have h := htail t ht; omega
    have hzh : ∀ t∈lo, 2≤t.z := fun t ht => (htail t (by simp [ht])).1
    have hcc := htail c (by simp)
    have hhi : svalid hi := fun t ht => by have h := htail t (by simp [ht]); omega
    have step := secondaryCycleSource a b x y cs as bs ds cB lo hi c U A (N-1) (N-1) rA 0 0
      (by change 3*M-1≤b at hb; omega) (by omega) (by omega) hv hxs' hlo hzh hc (by omega) (by omega) hhi
      gA eA vA gB (he ▸ eB) (he ▸ vB) gC eC
    rw [hqB] at step
    have hh : sFlexNext a b cs = (a',b',ds) := by
      unfold sFlexNext
      rw [eA]
      change (4*D-1,6*D-1,trimQ 1 as++[⟨a+3+2*A,b+1+A+rA-D⟩]) = _
      rw [hDs]
      change (4*D-1,6*D-1,trimQ 1 as++[⟨a+3+2*A,bA-D⟩]) = (a',b',trimQ 1 as++[⟨a+3+2*A,bA-D⟩])
      dsimp [a',b',N]
      congr 2 <;> omega
    rw [hh]
    exact ⟨⟨ha',hb',hp',hq',by rw [lenDs]; omega⟩,reachesWeak (by omega) step⟩

#print axioms secondaryFlexibleCycle
/-!
## Exact P-only quotient for flexible secondary cycles

The A-drain safety condition is not a property of the Q coordinates. Once
QBudget 1 1 supplies the required Q lower bound, it is exactly a recursive
condition on the P projection. The successor below is the exact P projection
of sFlexNext, including its nonstandard terminal ghost.
-/

/-- P coordinates of a paired source list. -/
def flexPValues (cs : List PC) : List Nat := cs.map Cell.p

/-- The P-coordinate projection of the marked drain, with its final clock. -/
def pOnlyDrain (h : Nat) : List Nat → List Nat × Nat
  | [] => ([], h)
  | p :: ps =>
      if p ≤ 2*h+1 then
        pOnlyDrain (h+(p+1)/2) ps
      else
        let (ys,H) := pOnlyDrain (2*h+1) ps
        ((p-(2*h+1)) :: ys, H)

/-- Exact one-drain safety: terminal rows are odd and surviving rows retain
    the strict lower bound needed by the next source crossing. -/
def pOnlyDrainSafe (h : Nat) : List Nat → Prop
  | [] => True
  | p :: ps =>
      1 ≤ p ∧
      (p ≤ 2*h+1 → p%2=1) ∧
      (2*h+1 < p → 3 ≤ p-(2*h+1)) ∧
      pOnlyDrainSafe (h+(min p (2*h+1)+1)/2) ps

/-- The paired drain's P projection is exactly pOnlyDrain; Q affects only
    the carry coordinate, not the P list or terminal clock. -/
theorem pOnlyDrainProjection (h carry : Nat) (cs : List PC) :
    (pOnlyDrain h (flexPValues cs)).1 =
        (drain h carry cs).1.map Cell.p ∧
    (pOnlyDrain h (flexPValues cs)).2 =
        (drain h carry cs).2.1 := by
  induction cs generalizing h carry with
  | nil => simp [pOnlyDrain, flexPValues, drain]
  | cons c cs ih =>
    by_cases hd : c.p ≤ 2*h+1
    · simpa [pOnlyDrain, flexPValues, drain, hd] using
        ih (h+(c.p+1)/2) (carry+c.q+(c.p+1)/2)
    · simpa [pOnlyDrain, flexPValues, drain, hd] using
        ih (2*h+1) 0

/-- P-only characterization of the marked-drain guard together with the
    strict lower bound on every survivor. -/
theorem pOnlyDrainSafe_iff (h carry : Nat) (cs : List PC)
    (hq : ∀ c ∈ cs, 2 ≤ c.q) :
    guarded h cs ∧ pLower 3 (drain h carry cs).1 ↔
      pOnlyDrainSafe h (flexPValues cs) := by
  induction cs generalizing h carry with
  | nil => simp [MergedDrain.guarded, pOnlyDrainSafe, flexPValues, pLower, drain]
  | cons c cs ih =>
    have hqc : 2 ≤ c.q := hq c (by simp)
    have hqt : ∀ d ∈ cs, 2 ≤ d.q := by
      intro d hd
      exact hq d (by simp [hd])
    by_cases hd : c.p ≤ 2*h+1
    · have hm : min c.p (2*h+1)=c.p := Nat.min_eq_left hd
      have hnext : h+(min c.p (2*h+1)+1)/2 =
          h+(c.p+1)/2 := by simp [hm]
      have hrec := ih (h+(min c.p (2*h+1)+1)/2)
        (carry+c.q+(c.p+1)/2) hqt
      constructor
      · rintro ⟨⟨_, hp, hpar, htailG⟩, hlow⟩
        have htailL :
            pLower 3
              (drain (h+(min c.p (2*h+1)+1)/2)
                (carry+c.q+(c.p+1)/2) cs).1 := by
          simpa [pLower, drain, hd, hnext] using hlow
        have htail := hrec.mp ⟨htailG, htailL⟩
        refine ⟨hp, hpar, ?_, htail⟩
        intro hbad
        omega
      · rintro ⟨hp, hpar, hsurv, htail⟩
        have htail' := hrec.mpr htail
        refine ⟨⟨hqc, hp, hpar, htail'.1⟩, ?_⟩
        simpa [pLower, drain, hd, hnext] using htail'.2
    · have hm : min c.p (2*h+1)=2*h+1 :=
        Nat.min_eq_right (Nat.le_of_not_ge hd)
      have hnext : h+(min c.p (2*h+1)+1)/2=2*h+1 := by
        rw [hm]
        omega
      have hrec := ih (h+(min c.p (2*h+1)+1)/2) 0 hqt
      have hstrict : 2*h+1 < c.p := by omega
      constructor
      · rintro ⟨⟨_, hp, hpar, htailG⟩, hlow⟩
        have hlow' :
            3 ≤ c.p-(2*h+1) ∧
              pLower 3
                (drain (h+(min c.p (2*h+1)+1)/2) 0 cs).1 := by
          simpa [pLower, drain, hd, hnext] using hlow
        have htail := hrec.mp ⟨htailG, hlow'.2⟩
        refine ⟨hp, ?_, ?_, htail⟩
        · intro hle
          omega
        · intro _
          exact hlow'.1
      · rintro ⟨hp, hpar, hsurv, htail⟩
        have htail' := hrec.mpr htail
        refine ⟨⟨hqc, hp, ?_, htail'.1⟩, ?_⟩
        · intro hle
          omega
        · simpa [pLower, drain, hd, hnext] using
            And.intro (hsurv hstrict) htail'.2

/-- Every cell of a Q-budgeted list has the advertised lower bound. -/
theorem qBudget_allLower (k B : Nat) :
    ∀ {cs : List PC}, QBudget k B cs →
      ∀ c ∈ cs, 2+k*B ≤ c.q := by
  intro cs hq
  induction cs generalizing B with
  | nil =>
    intro c hc
    simp at hc
  | cons c cs ih =>
    simp only [QBudget] at hq
    rcases hq with ⟨hc, htail⟩
    intro d hd
    rcases List.mem_cons.mp hd with hEq | hMem
    · subst d
      exact hc
    · have h := ih (2*B) htail d hMem
      have hm : k*B≤k*(2*B) := Nat.mul_le_mul_left k (by omega)
      omega

/-- Exact P-only form of sDrainSafe, using the Q budget only to discharge
    the irrelevant Q-coordinate guard. -/
theorem sDrainSafe_iff_pOnlyDrainSafe (cs : List PC)
    (hq : QBudget 1 1 cs) :
    sDrainSafe cs ↔
      pOnlyDrainSafe 0 ((flexPValues cs).map (fun p => p-1)) := by
  have hqd : QBudget 1 1 (dec cs) := decQBudget 1 1 cs hq
  have hqdec : ∀ c ∈ dec cs, 2 ≤ c.q := by
    intro c hc
    have hb := qBudget_allLower 1 1 hqd c hc
    omega
  have hsafe := pOnlyDrainSafe_iff 0 0 (dec cs) hqdec
  have hdec : flexPValues (dec cs) =
      (flexPValues cs).map (fun p => p-1) := by
    simp [flexPValues, dec, List.map_map, Function.comp_def]
  simpa [sDrainSafe, hdec] using hsafe

/-- P-only successor of a flexible secondary cycle. -/
def pOnlyFlexStep (a : Nat) (ps : List Nat) : Nat × List Nat :=
  let (ys,H) := pOnlyDrain 0 (ps.map (fun p => p-1))
  (4*2^ys.length-1, ys ++ [a+3+2*H])

/-- The exact finite-horizon safety certificate for iterating the flexible
    cycle, expressed only in terms of P-run lengths. The canonical leading
    counter is 2*2^|ps|-1, as supplied by sFrame. -/
def pOnlyFlexSafeIter : Nat → List Nat → Prop
  | 0, _ => True
  | n+1, ps =>
      pOnlyDrainSafe 0 (ps.map (fun p => p-1)) ∧
        pOnlyFlexSafeIter n
          (pOnlyFlexStep (2*2^ps.length-1) ps).2

def pOnlyDrainSafeDecidable (h : Nat) :
    (ps : List Nat) → Decidable (pOnlyDrainSafe h ps)
  | [] => isTrue trivial
  | p :: ps => by
      let h' := h+(min p (2*h+1)+1)/2
      letI : Decidable (pOnlyDrainSafe h' ps) :=
        pOnlyDrainSafeDecidable h' ps
      change Decidable
        (1 ≤ p ∧
          (p ≤ 2*h+1 → p%2=1) ∧
          (2*h+1 < p → 3 ≤ p-(2*h+1)) ∧
          pOnlyDrainSafe h' ps)
      exact inferInstance

instance (h : Nat) (ps : List Nat) :
    Decidable (pOnlyDrainSafe h ps) :=
  pOnlyDrainSafeDecidable h ps

def pOnlyFlexSafeIterDecidable :
    (n : Nat) → (ps : List Nat) → Decidable (pOnlyFlexSafeIter n ps)
  | 0, _ => isTrue trivial
  | Nat.succ n, ps => by
      let ps' := (pOnlyFlexStep (2*2^ps.length-1) ps).2
      letI : Decidable (pOnlyDrainSafe 0 (ps.map fun p => p-1)) :=
        pOnlyDrainSafeDecidable 0 (ps.map fun p => p-1)
      letI : Decidable (pOnlyFlexSafeIter n ps') :=
        pOnlyFlexSafeIterDecidable n ps'
      change Decidable
        (pOnlyDrainSafe 0 (ps.map fun p => p-1) ∧ pOnlyFlexSafeIter n ps')
      exact inferInstance

instance (n : Nat) (ps : List Nat) :
    Decidable (pOnlyFlexSafeIter n ps) :=
  pOnlyFlexSafeIterDecidable n ps

theorem trimQ_pValues (B : Nat) (cs : List PC) :
    (trimQ B cs).map Cell.p=cs.map Cell.p := by
  induction cs generalizing B with
  | nil => rfl
  | cons c cs ih => simp [trimQ,ih]

/-- The P-only successor exactly projects sFlexNext; no Q coordinate is
    needed to compute its P list or the next leading counter. -/
theorem sFlexNext_pOnlyProjection (a b : Nat) (cs : List PC) :
    pOnlyFlexStep a (flexPValues cs) =
      (let (a',b',ds) := sFlexNext a b cs; (a',flexPValues ds)) := by
  unfold pOnlyFlexStep sFlexNext
  rcases h : drain 0 0 (dec cs) with ⟨as,A,rA⟩
  have hp := pOnlyDrainProjection 0 0 (dec cs)
  rw [h] at hp
  have hd : flexPValues (dec cs) =
      (flexPValues cs).map (fun p => p-1) := by
    simp [flexPValues, dec, List.map_map, Function.comp_def]
  rw [← hd]
  simp only [flexPValues] at hp
  simp only [flexPValues]
  rw [hp.1,hp.2]
  simp [trimQ_pValues]

#print axioms pOnlyDrainProjection
#print axioms sDrainSafe_iff_pOnlyDrainSafe
#print axioms sFlexNext_pOnlyProjection
end BB6Coverage.Agent41F421.EpochWords
