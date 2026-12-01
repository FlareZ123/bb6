import G16MassWords

namespace G16AllPassChain
open G16BoundedPeriods G16MassWords

/-- Exact conservation in a finite grouped trace. -/
theorem Run_mass {x0 a0 x a : Int} {us : List Nat} {es : List Bool} {vs : List Nat}
    (h : Run x0 a0 us es vs x a) :
    x+a+(vs.sum:Int)=x0+a0+(us.sum:Int) := by
  induction h with
  | nil => simp
  | even h hu hy hv ih => simp [List.sum_append]; omega
  | odd h hu hy hb ih => simp [List.sum_append]; omega

/-- Bridge the snoc exact relation to the executable prefix transducer. -/
theorem Run_function {x0 a0 x a : Int} {us : List Nat} {es : List Bool} {vs : List Nat}
    (h : Run x0 a0 us es vs x a) (hx0 : 0≤x0) (ha0 : 0≤a0) :
    run x0.toNat a0.toNat us=(x.toNat,a.toNat,vs) := by
  induction h with
  | nil => rfl
  | @even us es vs x a y u v h hu hy hv ih =>
    have hg := h.good hx0 ha0
    have hy0 : 0≤y := by omega
    have he : (x.toNat+u)%2=0 := by omega
    rw [run_append,ih]
    simp only [run,Int.toNat_zero]
    rw [even_step _ _ hu he]
    simp
    omega
  | @odd us es vs x a y b u h hu hy hb ih =>
    have hg := h.good hx0 ha0
    have hy0 : 0≤y := by omega
    have hb0 : 0≤b := by omega
    have he : (x.toNat+u)%2=1 := by omega
    rw [run_append,ih]
    simp only [run]
    rw [odd_step _ _ hu he]
    simp
    omega

theorem Run_all_even_length {x0 a0 x a : Int} {us : List Nat} {es : List Bool} {vs : List Nat}
    (h : Run x0 a0 us es vs x a) (he : ∀e∈es,e=false) : vs.length=us.length := by
  induction h with
  | nil => rfl
  | even h hu hy hv ih =>
    simp only [List.length_append,List.length_singleton]
    rw [ih (fun e he' => he e (by simp [he']))]
  | odd h hu hy hb ih =>
    have hh := he true (by simp)
    contradiction

theorem run_length_le (x a : Nat) (us : List Nat) : (run x a us).2.2.length≤us.length := by
  induction us generalizing x a with
  | nil => simp [run]
  | cons u us ih =>
    simp only [run]
    rcases step x u with ⟨y,e,m⟩
    cases e
    · simp
      exact ih y 0
    · simp
      have hh := ih y (a+m)
      omega

theorem run_first_even (u : Nat) (us : List Nat) (hu : 5≤u)
    (hlen : (run 0 0 (u::us)).2.2.length=(u::us).length) : u%2=0 := by
  by_cases he : u%2=0
  · exact he
  · have ho : (0+u)%2=1 := by omega
    simp only [run] at hlen
    rw [odd_step _ _ hu ho] at hlen
    simp at hlen
    have hh := run_length_le ((u+3)/2) ((u+3)/2-3) us
    omega

theorem good_append_const (p : List Nat) (M n : Nat) (hp : GoodWord p) (hM : 6≤M) :
    GoodWord (p++List.replicate n M) := by
  cases p with
  | nil =>
    cases n with
    | zero => trivial
    | succ n => simp [GoodWord,List.replicate_succ]; omega
  | cons u us =>
    change 5≤u ∧ ∀v∈us,6≤v at hp
    change 5≤u ∧ ∀v∈us++List.replicate n M,6≤v
    refine ⟨hp.1,?_⟩
    intro v hv
    simp only [List.mem_append] at hv
    rcases hv with hv|hv
    · exact hp.2 v hv
    · have h := List.eq_of_mem_replicate hv
      omega

theorem good_all_five (p : List Nat) (hp : GoodWord p) : ∀u∈p,5≤u := by
  cases p with
  | nil => simp
  | cons v vs =>
    intro u hu
    change 5≤v ∧ ∀w∈vs,6≤w at hp
    simp only [List.mem_cons] at hu
    rcases hu with rfl|hu
    · exact hp.1
    · have hh := hp.2 u hu
      omega

theorem good_prefix_first (p q : List Nat) (u : Nat) (h : p=u::q) (hp : GoodWord p) :
    5≤u ∧ ∀v∈q,6≤v := by subst p; exact hp

theorem run_fixed (M n : Nat) (hM : 6≤M) :
    run (M-2) 0 (List.replicate n M)=(M-2,0,List.replicate n M) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [run]
    rw [even_step _ _ (by omega) (by omega)]
    have h : (M-2+M-2)/2=M-2 := by omega
    rw [h]
    simp [ih]
    omega

theorem run_exception_one (M n : Nat) (hM : 6≤M) :
    run 0 0 ((2*M-2)::List.replicate n M)=(M-2,0,List.replicate (n+1) M) := by
  simp only [run]
  rw [even_step _ _ (by omega) (by omega)]
  have h : (0+(2*M-2)-2)/2=M-2 := by omega
  rw [h]
  simp [run_fixed M n hM,List.replicate_succ]
  omega

theorem run_exception_two (M n : Nat) (hM : 6≤M) :
    run 0 0 (8::(2*M-5)::List.replicate n M)=(M-2,0,5::List.replicate (n+1) M) := by
  simp only [run]
  rw [even_step 0 8 (by decide) (by decide)]
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceDiv,Bool.false_eq_true,ite_false,Nat.zero_add]
  rw [even_step 3 (2*M-5) (by omega) (by omega)]
  have h : (3+(2*M-5)-2)/2=M-2 := by omega
  rw [h]
  simp [run_fixed M n hM,List.replicate_succ]
  omega

theorem trimmed_unique (p q : List Nat) (M n k : Nat) (hp : Trimmed p M) (hq : Trimmed q M)
    (h : p++List.replicate n M=q++List.replicate k M) : p=q := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simpa using h
    | succ k =>
      rw [padded_snoc] at h
      simp at h
      exact False.elim (hp (q++List.replicate k M) (by simpa [List.append_assoc] using h))
  | succ n ih =>
    cases k with
    | zero =>
      rw [padded_snoc] at h
      simp at h
      exact False.elim (hq (p++List.replicate n M) (by simpa [List.append_assoc] using h.symm))
    | succ k =>
      rw [padded_snoc,padded_snoc] at h
      exact ih k (snoc_inj h).1

structure Settles (M : Nat) (p q : List Nat) : Prop where
  goodIn : GoodWord p
  goodOut : GoodWord q
  trimIn : Trimmed p M
  trimOut : Trimmed q M
  trace : ∃ n k es, Run 0 0 (p++List.replicate n M) es (q++List.replicate k M) ((M:Int)-2) 0

def Overshoot (M : Nat) (p : List Nat) : Prop :=
  ∃ (pre : List Nat) (v : Nat), p=pre++[v] ∧ 2*(M:Int)-5≤(v:Int)

def Special (p : List Nat) : Prop := p=[] ∨ p=[5]

def Exceptional (M : Nat) (p : List Nat) : Prop := p=[2*M-2] ∨ p=[8,2*M-5]

theorem settles_dichotomy (M : Nat) (p q : List Nat) (hM : 6≤M) (h : Settles M p q) :
    q.length<p.length ∨ Overshoot M q := by
  obtain ⟨n,k,es,hr⟩ := h.trace
  exact descend_or_overshoot p q M n k es hM h.trimOut hr

/-- In a settled response from an overshooting input, the parity code
    must vanish and only the two exceptional input shapes survive. -/
theorem overshoot_exceptional (M : Nat) (p q : List Nat) (hM : 6≤M)
    (h : Settles M p q) (ho : Overshoot M p) : Exceptional M p := by
  obtain ⟨pre,v,hp,hv⟩ := ho
  obtain ⟨n,k,es,hr⟩ := h.trace
  have hw := run_code p M n es _ hr
  rw [hp] at hw
  have hmem : ∀u∈pre,5≤u := by
    intro u hu
    exact good_all_five p h.goodIn u (by simp [hp,hu])
  have hz := overshoot_code_zero pre v M (parityValue es) hv hmem hw
  have he := parityValue_zero es hz
  have hlen := Run_all_even_length hr he
  have hf := Run_function hr (by decide) (by decide)
  have hqo := good_append_const q M k h.goodOut hM
  have hfirst : ∀u us, pre=u::us → 8≤u ∧ ∀w∈us,6≤w := by
    intro u us hpre
    have hpu : p=u::(us++[v]) := by simp [hp,hpre]
    have hgood := good_prefix_first p (us++[v]) u hpu h.goodIn
    have hu := hgood.1
    have hrlen : (run 0 0 (u::(us++[v]++List.replicate n M))).2.2.length =
        (u::(us++[v]++List.replicate n M)).length := by
      rw [←List.cons_append,←hpu]
      change (run 0 0 (p++List.replicate n M)).2.2.length=(p++List.replicate n M).length
      rw [show run 0 0 (p++List.replicate n M)=(((M:Int)-2).toNat,0,q++List.replicate k M) from hf]
      exact hlen
    have hpar := run_first_even u (us++[v]++List.replicate n M) hu hrlen
    have hff := hf
    rw [hpu] at hff
    simp only [List.cons_append,run,Int.toNat_zero] at hff
    rw [even_step 0 u hu (by simpa using hpar)] at hff
    simp at hff
    have hhead : (q++List.replicate k M).head?=some ((u-2)/2+2) := by
      rw [←hff.2.2]
      simp
    have hmass : 5≤(u-2)/2+2 := by
      cases hh : q++List.replicate k M with
      | nil => simp [hh] at hhead
      | cons a as =>
        rw [hh] at hqo hhead
        simp [GoodWord] at hqo
        simp at hhead
        omega
    refine ⟨by omega,?_⟩
    intro w hw'
    exact hgood.2 w (by simp [hw'])
  have hshape := overshoot_shape pre v M hv hfirst (by omega : weight (pre++[v]) M=0)
  rcases hshape with ⟨heq,hv'⟩|⟨heq,hv'⟩
  · left
    have hh : v=2*M-2 := by omega
    simp [hp,heq,hh]
  · right
    have hh : v=2*M-5 := by omega
    simp [hp,heq,hh]

theorem exceptional_special (M : Nat) (p q : List Nat) (hM : 6≤M)
    (h : Settles M p q) (he : Exceptional M p) : Special q := by
  obtain ⟨n,k,es,hr⟩ := h.trace
  have hf := Run_function hr (by decide) (by decide)
  rcases he with hp|hp
  · subst p
    simp only [Int.toNat_zero,List.singleton_append] at hf
    rw [run_exception_one M n hM] at hf
    have hq : []++List.replicate (n+1) M=q++List.replicate k M := by
      simpa using congrArg (fun r : Nat×Nat×List Nat => r.2.2) hf
    exact Or.inl (trimmed_unique [] q M (n+1) k (trimmed_nil M) h.trimOut hq).symm
  · subst p
    simp only [Int.toNat_zero,List.cons_append,List.nil_append] at hf
    rw [run_exception_two M n hM] at hf
    have hq : [5]++List.replicate (n+1) M=q++List.replicate k M := by
      simpa using congrArg (fun r : Nat×Nat×List Nat => r.2.2) hf
    exact Or.inr (trimmed_unique [5] q M (n+1) k (trimmed_five M hM) h.trimOut hq).symm

/-- Split at the first active output; all preceding passive mass is in v. -/
theorem run_first_split (x a : Nat) (us : List Nat) (z b v : Nat) (vs : List Nat)
    (h : run x a us=(z,b,v::vs)) :
    ∃ p s y, us=p++s ∧ p≠[] ∧ run x a p=(y,0,[v]) ∧ run y 0 s=(z,b,vs) := by
  induction us generalizing x a z b v vs with
  | nil => simp [run] at h
  | cons u us ih =>
    simp only [run] at h
    rcases hs : step x u with ⟨y,e,m⟩
    rw [hs] at h
    cases e
    · rcases hr : run y 0 us with ⟨z',b',ws⟩
      simp [hr] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      refine ⟨[u],us,y,rfl,by simp,?_,hr⟩
      simp [run,hs]
    · simp at h
      obtain ⟨p,s,t,hps,hpn,hp,ht⟩ := ih y (a+m) z b v vs h
      refine ⟨u::p,s,t,by simp [hps],by simp,?_,ht⟩
      simp [run,hs,hp]

theorem run_mass (x a : Nat) (us : List Nat) (hu : ∀u∈us,5≤u) :
    (run x a us).1+(run x a us).2.1+(run x a us).2.2.sum=x+a+us.sum := by
  induction us generalizing x a with
  | nil => simp [run]
  | cons u us ih =>
    have hm := hu u (by simp)
    have ht : ∀u∈us,5≤u := fun v hv => hu v (by simp [hv])
    have hstep : (step x u).1+(step x u).2.2=x+u := by
      by_cases he : (x+u)%2=0
      · rw [even_step x u hm he]; simp; omega
      · rw [odd_step x u hm (by omega)]; simp; omega
    simp only [run]
    rcases hs : step x u with ⟨y,e,m⟩
    rw [hs] at hstep
    simp only at hstep
    cases e
    · simp
      have hh := ih y 0 ht
      rcases hr : run y 0 us with ⟨z,b,vs⟩
      rw [hr] at hh
      simp at hh ⊢
      omega
    · simp
      have hh := ih y (a+m) ht
      omega

theorem run_above (x a M : Nat) (us : List Nat) (hM : 6≤M) (hx : M-2<x)
    (hu : ∀u∈us,M≤u) : M-2<(run x a us).1 := by
  induction us generalizing x a with
  | nil => simpa [run] using hx
  | cons u us ih =>
    have hm := hu u (by simp)
    have ht : ∀u∈us,M≤u := fun v hv => hu v (by simp [hv])
    have hstep : M-2<(step x u).1 := by
      by_cases he : (x+u)%2=0
      · rw [even_step x u (by omega) he]; simp; omega
      · rw [odd_step x u (by omega) (by omega)]; simp; omega
    simp only [run]
    rcases hs : step x u with ⟨y,e,m⟩
    rw [hs] at hstep
    cases e
    · simp; exact ih y 0 hstep ht
    · simp; exact ih y (a+m) hstep ht

theorem run_tail_cap (y a M z b : Nat) (s vs : List Nat) (hM : 6≤M)
    (hs : ∀u∈s,M≤u) (h : run y a s=(z,b,vs)) (hz : z=M-2) : y≤M-2 := by
  by_cases hy : y≤M-2
  · exact hy
  · have hh := run_above y a M s hM (by omega) hs
    rw [h] at hh
    simp at hh
    omega

theorem sum_replicate (M n : Nat) : (List.replicate n M).sum=n*M := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]

theorem unpad_output (p q : List Nat) (M n k : Nat) (es : List Bool)
    (hM : 6≤M) (hlen : p.length≤q.length)
    (h : Run 0 0 (p++List.replicate n M) es (q++List.replicate k M) ((M:Int)-2) 0) :
    ∃ n' es', Run 0 0 (p++List.replicate n' M) es' q ((M:Int)-2) 0 := by
  induction n generalizing k es with
  | zero =>
    have hl := h.length_le
    simp at hl
    have hk : k=0 := by omega
    subst k
    exact ⟨0,es,by simpa using h⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨n+1,es,by simpa using h⟩
    | succ k =>
      have hp := h.pop_constant M hM (padded_snoc p M n) rfl rfl
      rcases hp with ⟨es',vs',h',hv⟩|⟨pre,v,hv,hbound⟩
      · rw [padded_snoc q M k] at hv
        obtain ⟨hh,_⟩ := snoc_inj hv
        rw [←hh] at h'
        exact ih k es' h'
      · rw [padded_snoc q M k] at hv
        obtain ⟨_,hh⟩ := snoc_inj hv
        omega

/-- First output mass and state from a constant-tail prefix of a virgin
    run, with initial prefix either empty or the single odd mass 5. -/
theorem constant_first_data (M n z b v : Nat) (vs : List Nat) (hM : 6≤M)
    (h : run 0 0 (List.replicate n M)=(z,b,v::vs)) (hz : z=M-2) :
    ∃ (j y : Nat), 1≤j ∧ y≤M-2 ∧ j*M=v+y ∧ (j=1 → 2*y=M-2) := by
  obtain ⟨p,s,y,hps,hpn,hp,hs⟩ := run_first_split 0 0 _ z b v vs h
  have hpm : ∀u∈p,u=M := by
    intro u hu
    apply List.eq_of_mem_replicate (n:=n)
    rw [hps]
    simp [hu]
  have hsm : ∀u∈s,M≤u := by
    intro u hu
    have hh : u∈List.replicate n M := by rw [hps]; simp [hu]
    have hh' := List.eq_of_mem_replicate hh
    omega
  have hcap := run_tail_cap y 0 M z b s vs hM hsm hs hz
  have hmass := run_mass 0 0 p (fun u hu => by have hh := hpm u hu; omega)
  rw [hp] at hmass
  simp at hmass
  have hrep := List.eq_replicate_of_mem hpm
  have hsum : p.sum=p.length*M := by exact (congrArg List.sum hrep).trans (sum_replicate M p.length)
  refine ⟨p.length,y,by have hh:=List.length_pos_iff.mpr hpn; omega,hcap,by omega,?_⟩
  intro hj
  have hp' : p=[M] := by simpa [hj,List.replicate_succ] using hrep
  rw [hp'] at hp
  by_cases he : M%2=0
  · simp only [run] at hp
    rw [even_step 0 M (by omega) (by omega)] at hp
    simp [run] at hp
    omega
  · simp only [run] at hp
    rw [odd_step 0 M (by omega) (by omega)] at hp
    simp [run] at hp

theorem five_first_data (M n z b v : Nat) (vs : List Nat) (hM : 6≤M)
    (h : run 0 0 (5::List.replicate n M)=(z,b,v::vs)) (hz : z=M-2) :
    ∃ (j y : Nat), 1≤j ∧ y≤M-2 ∧ 5+j*M=v+y ∧ (j=1 → 2*y=M+2) := by
  have h' : run 4 1 (List.replicate n M)=(z,b,v::vs) := by simpa [run,step] using h
  obtain ⟨p,s,y,hps,hpn,hp,hs⟩ := run_first_split 4 1 _ z b v vs h'
  have hpm : ∀u∈p,u=M := by
    intro u hu
    apply List.eq_of_mem_replicate (n:=n)
    rw [hps]
    simp [hu]
  have hsm : ∀u∈s,M≤u := by
    intro u hu
    have hh : u∈List.replicate n M := by rw [hps]; simp [hu]
    have hh' := List.eq_of_mem_replicate hh
    omega
  have hcap := run_tail_cap y 0 M z b s vs hM hsm hs hz
  have hmass := run_mass 4 1 p (fun u hu => by have hh := hpm u hu; omega)
  rw [hp] at hmass
  simp at hmass
  have hrep := List.eq_replicate_of_mem hpm
  have hsum : p.sum=p.length*M := by exact (congrArg List.sum hrep).trans (sum_replicate M p.length)
  refine ⟨p.length,y,by have hh:=List.length_pos_iff.mpr hpn; omega,hcap,by omega,?_⟩
  intro hj
  have hp' : p=[M] := by simpa [hj,List.replicate_succ] using hrep
  rw [hp'] at hp
  by_cases he : (4+M)%2=0
  · simp only [run] at hp
    rw [even_step 4 M (by omega) he] at hp
    simp [run] at hp
    omega
  · simp only [run] at hp
    rw [odd_step 4 M (by omega) (by omega)] at hp
    simp [run] at hp

theorem five_no_empty (M n k : Nat) (es : List Bool) (hM : 6≤M)
    (h : Run 0 0 ([5]++List.replicate n M) es (List.replicate k M) ((M:Int)-2) 0) : False := by
  induction n generalizing k es with
  | zero =>
    have hf := Run_function h (by decide) (by decide)
    simp [run,step] at hf
  | succ n ih =>
    have hp := h.pop_constant M hM (padded_snoc [5] M n) rfl rfl
    rcases hp with ⟨es',vs',h',hv⟩|⟨pre,v,hv,hbound⟩
    · cases k with
      | zero => simp at hv
      | succ k =>
        rw [rep_snoc] at hv
        obtain ⟨hh,_⟩ := snoc_inj hv
        rw [←hh] at h'
        exact ih k es' h'
    · cases k with
      | zero => simp at hv
      | succ k =>
        rw [rep_snoc] at hv
        obtain ⟨_,hm⟩ := snoc_inj hv
        omega

theorem constant_no_two (M : Nat) (q r : List Nat) (hM : 6≤M)
    (h : Settles M [] q) (h' : Settles M q r) : False := by
  have ho : Overshoot M q := by
    rcases settles_dichotomy M [] q hM h with hh|hh
    · simp at hh
    · exact hh
  have he := overshoot_exceptional M q r hM h' ho
  obtain ⟨n,k,es,hr⟩ := h.trace
  have hc := run_code [] M n es _ hr
  simp [weight] at hc
  have hmod : M%5=2 := by omega
  rcases he with hq|hq
  · subst q
    obtain ⟨j,es',hh⟩ := unpad_output [] [2*M-2] M n k es hM (by simp) hr
    have hl := hh.length_le
    have hj : 1≤j := by simpa using hl
    have hm := Run_mass hh
    simp [sum_replicate] at hm
    exact constant_first_exception M j hM hmod hj (by omega)
  · subst q
    have hf := Run_function hr (by decide) (by decide)
    simp only [Int.toNat_zero,List.nil_append,List.cons_append] at hf
    obtain ⟨j,y,hj,hy,hm,hs⟩ := constant_first_data M n (((M:Int)-2).toNat) 0 8 ((2*M-5)::List.replicate k M) hM hf (by omega)
    exact constant_second_exception M j y hM hmod hj (by omega) (by omega) (by intro h; have hh:=hs h; omega)

theorem five_no_two (M : Nat) (q r : List Nat) (hM : 6≤M)
    (h : Settles M [5] q) (h' : Settles M q r) : False := by
  obtain ⟨n,k,es,hr⟩ := h.trace
  have ho : Overshoot M q := by
    rcases settles_dichotomy M [5] q hM h with hh|hh
    · have hq : q=[] := by cases q <;> simp_all
      subst q
      exact False.elim (five_no_empty M n k es hM (by simpa using hr))
    · exact hh
  have he := overshoot_exceptional M q r hM h' ho
  have hc := run_code [5] M n es _ hr
  simp [weight] at hc
  have hmod : M%5=1 := by omega
  rcases he with hq|hq
  · subst q
    obtain ⟨j,es',hh⟩ := unpad_output [5] [2*M-2] M n k es hM (by simp) hr
    have hm := Run_mass hh
    simp [sum_replicate] at hm
    have hj : 1≤j := by
      by_cases h0 : 1≤j
      · exact h0
      · have hj' : j=0 := by omega
        subst j
        simp at hm
        omega
    exact five_first_exception M j hM hmod hj (by omega)
  · subst q
    have hf := Run_function hr (by decide) (by decide)
    simp only [Int.toNat_zero,List.singleton_append,List.cons_append] at hf
    obtain ⟨j,y,hj,hy,hm,hs⟩ := five_first_data M n (((M:Int)-2).toNat) 0 8 ((2*M-5)::List.replicate k M) hM hf (by omega)
    exact five_second_exception M j y hM hmod hj (by omega) (by omega) (by intro h; have hh:=hs h; omega)

theorem special_no_two (M : Nat) (p q r : List Nat) (hM : 6≤M)
    (hs : Special p) (h : Settles M p q) (h' : Settles M q r) : False := by
  rcases hs with hp|hp <;> subst p
  · exact constant_no_two M q r hM h h'
  · exact five_no_two M q r hM h h'

def Chain (M : Nat) (p : List Nat) : Nat → Prop
  | 0 => True
  | n+1 => ∃q, Settles M p q ∧ Chain M q n

theorem overshoot_chain_bound (M : Nat) (p : List Nat) (n : Nat) (hM : 6≤M)
    (ho : Overshoot M p) (h : Chain M p n) : n≤2 := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨q,h1,r,h2,s,h3,_⟩ := h
        have hs := exceptional_special M p q hM h1 (overshoot_exceptional M p q hM h1 ho)
        exact False.elim (special_no_two M q r s hM hs h2 h3)

/-- At most |p|+3 consecutive virgin all-pass lifts of the same eventual
    constant mass are possible, regardless of the constant and transient. -/
theorem chain_bound (M : Nat) (p : List Nat) (n : Nat) (hM : 6≤M)
    (h : Chain M p n) : n≤p.length+3 := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    obtain ⟨q,hs,hq⟩ := h
    rcases settles_dichotomy M p q hM hs with hd|ho
    · have hb := ih q hq
      omega
    · have hb := overshoot_chain_bound M q n hM ho hq
      omega

theorem chain_of_sequence (M : Nat) (p : Nat → List Nat)
    (h : ∀i, Settles M (p i) (p (i+1))) (i n : Nat) : Chain M (p i) n := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih => exact ⟨p (i+1),h i,ih (i+1)⟩

theorem no_infinite_settles (M : Nat) (p : Nat → List Nat) (hM : 6≤M)
    (h : ∀i, Settles M (p i) (p (i+1))) : False := by
  have hc := chain_of_sequence M p h 0 ((p 0).length+4)
  have hb := chain_bound M (p 0) ((p 0).length+4) hM hc
  omega

#print axioms chain_bound
#print axioms no_infinite_settles

#print axioms Run_mass
#print axioms Run_function
#print axioms settles_dichotomy
#print axioms overshoot_exceptional
#print axioms exceptional_special

end G16AllPassChain
