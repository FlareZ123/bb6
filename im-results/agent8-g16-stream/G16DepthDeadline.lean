import G16Eventually
import G16CrossModels

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace G16DepthDeadline
open G16

abbrev Sig := Option G16.Signal
abbrev Word := List Sig

def mass : Sig → Nat
  | none => 0
  | some (.passive v) => v
  | some (.active u) => u+4

def flux (w : Word) : Nat := (w.map mass).sum

def OK (xs : List Nat) : Prop := ∀ x ∈ xs, 2≤x

private theorem trans_ok (x : Nat) (e : Sig) (hx : 2≤x) : 2≤(trans x e).1 := by
  cases e with
  | none => exact hx
  | some s =>
    cases s with
    | passive v => simp [G16.trans]; omega
    | active u => simp [G16.trans]; split <;> omega

private theorem trans_mass (x : Nat) (e : Sig) (hx : 2≤x) :
    (trans x e).1 + mass (trans x e).2 = x+mass e := by
  cases e with
  | none => simp [G16.trans,mass]
  | some s => cases s <;> simp [G16.trans,mass] <;> split <;> simp [mass] <;> omega

private theorem block_ok (x : Nat) (w : Word) (hx : 2≤x) : 2≤(block x w).1 := by
  induction w generalizing x with
  | nil => exact hx
  | cons e es ih => exact ih _ (trans_ok x e hx)

private theorem block_mass (x : Nat) (w : Word) (hx : 2≤x) :
    (block x w).1+flux (block x w).2=x+flux w := by
  induction w generalizing x with
  | nil => simp [block,flux]
  | cons e es ih =>
    have ht := trans_mass x e hx
    have hi := ih _ (trans_ok x e hx)
    simp only [block,flux,List.map_cons,List.sum_cons] at *
    omega

private theorem flux_append (u v : Word) : flux (u++v)=flux u+flux v := by
  simp [flux,List.sum_append]

private theorem budget_flux (w : Word) : budget w≤flux w+w.length := by
  induction w with
  | nil => decide
  | cons e es ih =>
    have he : allowance e≤mass e+1 := by
      cases e with
      | none => decide
      | some e => cases e <;> simp [allowance,mass]
    simp only [budget,flux,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

/-- Frozen ordinary prefix, stored in reverse order. Every level is ordinary;
    the dynamic top is not included. -/
def levels : List Nat → Word → List Nat × Word
  | [], w => ([],w)
  | x::xs, w =>
    let (ys,v) := levels xs w
    let (y,o) := block x v
    (y::ys,o)

private theorem levels_length (xs : List Nat) (w : Word) :
    (levels xs w).1.length=xs.length ∧ (levels xs w).2.length=w.length := by
  induction xs with
  | nil => simp [levels]
  | cons x xs ih => simp [levels,block_length,ih.1,ih.2]

private theorem levels_ok (xs : List Nat) (w : Word) (h : OK xs) : OK (levels xs w).1 := by
  induction xs with
  | nil => simp [levels,OK]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : OK xs := fun y hy => h y (by simp [hy])
    have hi := ih hs
    simp only [levels,OK,List.mem_cons] at *
    intro y hy
    rcases hy with rfl | hy
    · exact block_ok _ _ hx
    · exact hi _ hy

private theorem levels_mass (xs : List Nat) (w : Word) (h : OK xs) :
    (levels xs w).1.sum + flux (levels xs w).2 = xs.sum+flux w := by
  induction xs with
  | nil => simp [levels]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : OK xs := fun y hy => h y (by simp [hy])
    have hi := ih hs
    have hb := block_mass x (levels xs w).2 hx
    simp only [levels,List.sum_cons] at *
    omega

private theorem levels_nil (xs : List Nat) : levels xs []=(xs,[]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [levels,ih,block]

private theorem levels_append (xs : List Nat) (u v : Word) :
    levels xs (u++v) =
      ((levels (levels xs u).1 v).1, (levels xs u).2++(levels (levels xs u).1 v).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [levels,ih,block_append]

/-- The constant input at the bottom of the stack. -/
def base (n : Nat) : Word := List.replicate n (some (.active 4))

private theorem base_add (a b : Nat) : base (a+b)=base a++base b := by
  induction a with
  | zero => simp [base]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega]
    change (some (.active 4))::base (a+b) = ((some (.active 4))::base a)++base b
    rw [ih]; rfl

private theorem base_flux (n : Nat) : flux (base n)=8*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [base,List.replicate_succ,flux,List.map_cons,List.sum_cons,mass] at *; omega

private theorem base_length (n : Nat) : (base n).length=n := List.length_replicate

/-- State of the frozen prefix after t constant base signals. -/
def atState (xs : List Nat) (t : Nat) : List Nat := (levels xs (base t)).1

/-- The exact output from t through t+n-1. -/
def output (xs : List Nat) (t n : Nat) : Word := (levels (atState xs t) (base n)).2

private theorem atState_zero (xs : List Nat) : atState xs 0=xs := by simp [atState,base,levels_nil]

private theorem atState_add (xs : List Nat) (t n : Nat) :
    atState xs (t+n)=(levels (atState xs t) (base n)).1 := by
  simp only [atState,base_add,levels_append]

private theorem output_add (xs : List Nat) (t a b : Nat) :
    output xs t (a+b)=output xs t a++output xs (t+a) b := by
  simp only [output,base_add,levels_append,atState_add]

private theorem atState_ok (xs : List Nat) (t : Nat) (h : OK xs) : OK (atState xs t) := levels_ok _ _ h

private theorem atState_sum (xs : List Nat) (t : Nat) (h : OK xs) :
    (atState xs t).sum≤xs.sum+8*t := by
  have hm := levels_mass xs (base t) h
  rw [base_flux] at hm
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hm)

private theorem output_length (xs : List Nat) (t n : Nat) :
    (output xs t n).length=n := by
  unfold output
  rw [(levels_length _ _).2,base_length]

private theorem atState_cons (x : Nat) (xs : List Nat) (t : Nat) :
    atState (x::xs) t=(block x (levels xs (base t)).2).1::atState xs t := rfl

private theorem output_cons (x : Nat) (xs : List Nat) (t n : Nat) :
    output (x::xs) t n=(block (block x (levels xs (base t)).2).1 (output xs t n)).2 := rfl

def Period (xs : List Nat) (T P : Nat) : Prop := 0<P ∧ atState xs (T+P)=atState xs T

def Inactive (w : Word) : Prop := ∀ e∈w, active e=false

def QuietAfter (xs : List Nat) (T : Nat) : Prop := ∀ n, Inactive (output xs T n)

private theorem period_flux (xs : List Nat) (T P : Nat) (h : Period xs T P) (hv : OK xs) :
    flux (output xs T P)=8*P := by
  have hm := levels_mass (atState xs T) (base P) (atState_ok _ _ hv)
  rw [← atState_add,base_flux,h.2] at hm
  exact Nat.add_left_cancel hm

private theorem repeat_levels (xs : List Nat) (P : Nat) (h : (levels xs (base P)).1=xs) (k : Nat) :
    levels xs (base (k*P)) = (xs,repeatWord (levels xs (base P)).2 k) := by
  induction k with
  | zero => simp [levels_nil,base,repeatWord]
  | succ k ih =>
    rw [show (k+1)*P=P+k*P by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm],base_add,levels_append,h,ih]
    rfl

private theorem period_levels (xs : List Nat) (T P : Nat) (h : Period xs T P) (k : Nat) :
    levels (atState xs T) (base (k*P)) = (atState xs T,repeatWord (output xs T P) k) := by
  apply repeat_levels
  rw [← atState_add]; exact h.2

private theorem period_state (xs : List Nat) (T P : Nat) (h : Period xs T P) (k : Nat) :
    atState xs (T+k*P)=atState xs T := by
  rw [atState_add,period_levels xs T P h k]

private theorem period_output (xs : List Nat) (T P : Nat) (h : Period xs T P) (k : Nat) :
    output xs T (k*P)=repeatWord (output xs T P) k := by
  change (levels (atState xs T) (base (k*P))).2 = _
  rw [period_levels xs T P h k]

private theorem inactive_repeat (w : Word) (h : Inactive w) (k : Nat) : Inactive (repeatWord w k) := by
  induction k with
  | zero => simp [Inactive,repeatWord]
  | succ k ih =>
    intro e he
    rw [repeatWord,List.mem_append] at he
    exact he.elim (h e) (ih e)

private theorem quiet_of_period (xs : List Nat) (T P : Nat) (h : Period xs T P)
    (hi : Inactive (output xs T P)) : QuietAfter xs T := by
  intro n e he
  have hk : n≤n*P := by
    have hm := Nat.mul_le_mul_left n (show 1≤P from h.1)
    simpa using hm
  have hr := inactive_repeat _ hi n
  rw [← period_output xs T P h n] at hr
  have heq : n*P=n+(n*P-n) := by omega
  rw [heq,output_add] at hr
  exact hr e (List.mem_append_left _ he)

private theorem quiet_cons (xs : List Nat) (x T : Nat) (h : QuietAfter xs T) : QuietAfter (x::xs) T := by
  intro n
  rw [output_cons,block_passive _ _ (h n)]
  simp [Inactive,active]

private theorem block_repeat_state (w : Word) (x k : Nat) :
    (block x (repeatWord w k)).1=iterateBlock w k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [repeatWord,block_append,iterateBlock,stateBlock,ih]

private theorem extend_period_state (xs : List Nat) (x T P : Nat) (h : Period xs T P) (k : Nat) :
    atState (x::xs) (T+k*P)=
      iterateBlock (output xs T P) k ((block x (levels xs (base T)).2).1)::atState xs T := by
  rw [atState_add,atState_cons]
  change ((block (block x (levels xs (base T)).2).1 (levels (atState xs T) (base (k*P))).2).1 ::
    (levels (atState xs T) (base (k*P))).1) = _
  rw [period_levels xs T P h k,block_repeat_state]

private theorem extend_period (xs : List Nat) (x T P i p : Nat) (h : Period xs T P)
    (hp : 0<p) (hr : iterateBlock (output xs T P) p
      (iterateBlock (output xs T P) i ((block x (levels xs (base T)).2).1)) =
      iterateBlock (output xs T P) i ((block x (levels xs (base T)).2).1)) :
    Period (x::xs) (T+i*P) (p*P) := by
  refine ⟨Nat.mul_pos hp h.1,?_⟩
  rw [show T+i*P+p*P=T+(i+p)*P by rw [Nat.add_mul,Nat.add_assoc],extend_period_state _ _ _ _ h,extend_period_state _ _ _ _ h,iterate_add,hr]


/-- Conservative time budget for a depth m. It grows like m*5^m,
    not a tower in m. -/
def deadline (m : Nat) : Nat := 64*m*5^m

private theorem self_pow_two (m : Nat) : m≤2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    have hp : 0<2^m := Nat.pow_pos (by decide)
    omega

private theorem deadline_exp (m : Nat) : deadline m≤2^(4*m+6) := by
  have h5 : 5^m≤8^m := Nat.pow_le_pow_left (by decide) _
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 64 (self_pow_two m)) h5
  unfold deadline
  apply Nat.le_trans h
  rw [show (8:Nat)=2^3 by decide,← Nat.pow_mul]
  calc
    64*2^m*2^(3*m) = 2^6*(2^m*2^(3*m)) := by rw [← Nat.mul_assoc]
    _ = 2^(4*m+6) := by rw [← Nat.pow_add,← Nat.pow_add,show 6+(m+3*m)=4*m+6 by omega]
    _ ≤ _ := Nat.le_refl _

private theorem five_mono {i m : Nat} (h : i≤m) : 5^i≤5^m := Nat.pow_le_pow_right (by decide) h

private theorem bound_power (m T y B : Nat) (hm : 1≤m)
    (hT : T≤deadline m) (hy : y≤19+8*deadline m+8*T)
    (hB : B≤9*5^m) : max y (2*B)<2^(4*m+16) := by
  have he := deadline_exp m
  have hp : 0<2^(4*m+6) := Nat.pow_pos (by decide)
  have hpow : 2^(4*m+16)=1024*2^(4*m+6) := by
    rw [show 4*m+16=(4*m+6)+10 by omega,Nat.pow_add,Nat.mul_comm]
  have h5 : 5^m≤deadline m := by
    unfold deadline
    have h := Nat.mul_le_mul_right (5^m) (show 1≤64*m by omega)
    simpa using h
  rw [hpow]
  omega

/-- At every frozen depth, either the prefix has stopped emitting active
    signals, or all its ordinary states jointly recur. The transient is
    bounded by a linear factor times 5^depth. -/
theorem prefix_eventual (xs : List Nat) (m : Nat) (hm : 1≤m)
    (hl : xs.length≤m) (hv : OK xs) (hs : xs.sum≤19+8*deadline m) :
    ∃ T≤(4*m+37)*5^xs.length,
      QuietAfter xs T ∨ ∃ P≤5^xs.length, Period xs T P := by
  induction xs with
  | nil => exact ⟨0,by omega,Or.inr ⟨1,by decide,⟨by decide,rfl⟩⟩⟩
  | cons x xs ih =>
    have hlen : xs.length≤m := by simp at hl; omega
    have hvalid : OK xs := fun y hy => hv y (by simp [hy])
    simp only [List.sum_cons] at hs
    have hmass : xs.sum≤19+8*deadline m := by omega
    obtain ⟨T,hT,h⟩ := ih hlen hvalid hmass
    have h5 : 5^xs.length≤5^m := five_mono hlen
    have hscale : 4*m+37≤64*m := by omega
    have hTd : T≤deadline m := Nat.le_trans hT (Nat.mul_le_mul hscale h5)
    have hbig : (4*m+37)*5^xs.length≤(4*m+37)*5^(x::xs).length := by
      apply Nat.mul_le_mul_left; apply five_mono; simp
    rcases h with hquiet | ⟨P,hP,hperiod⟩
    · exact ⟨T,Nat.le_trans hT hbig,Or.inl (quiet_cons _ _ _ hquiet)⟩
    · by_cases ha : ∃ e∈output xs T P, active e=true
      · let w := output xs T P
        let y := (block x (levels xs (base T)).2).1
        have hy : 2≤y := block_ok _ _ (hv x (by simp))
        have hystate := atState_sum (x::xs) T hv
        rw [atState_cons] at hystate
        simp only [List.sum_cons] at hystate
        have hys : y≤19+8*deadline m+8*T := by dsimp [y]; omega
        have hb := budget_flux w
        change budget (output xs T P)≤flux (output xs T P)+(output xs T P).length at hb
        rw [period_flux _ _ _ hperiod hvalid,output_length] at hb
        have hB : budget w≤9*5^m := by dsimp [w]; omega
        have hbnd := bound_power m T y (budget w) hm hTd hys hB
        obtain ⟨i,p,hip,hper,hmul⟩ := eventual_period_log w y (4*m+16) hy ha hbnd
        have hp : p≤5 := by rcases hmul with h|h|h|h <;> omega
        have hp' : p*P≤5^(x::xs).length := by
          simp only [List.length_cons,Nat.pow_succ]
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul hP hp
        have hi : i*P≤(4*m+37)*5^xs.length := Nat.mul_le_mul (by omega) hP
        have hTi : T+i*P≤(4*m+37)*5^(x::xs).length := by
          simp only [List.length_cons,Nat.pow_succ]
          rw [← Nat.mul_assoc]
          omega
        exact ⟨T+i*P,hTi,Or.inr ⟨p*P,hp',extend_period xs x T P i p hperiod hper.1 hper.2.1⟩⟩
      · have hi : Inactive (output xs T P) := by
          intro e he
          cases hh : active e
          · rfl
          · exact False.elim (ha ⟨e,he,hh⟩)
        exact ⟨T,Nat.le_trans hT hbig,Or.inl (quiet_cons _ _ _ (quiet_of_period xs T P hperiod hi))⟩

private theorem quiet_shift (xs : List Nat) (T u : Nat) (h : QuietAfter xs T) : QuietAfter xs (T+u) := by
  intro n e he
  have hh := h (u+n)
  rw [output_add] at hh
  exact hh e (List.mem_append_right _ he)

/-- If the first deadline-length prefix of the output is inactive, the
    frozen ordinary stack will never emit another active signal. -/
theorem inactive_deadline (xs : List Nat) (m : Nat) (hm : 1≤m)
    (hl : xs.length≤m) (hv : OK xs) (hs : xs.sum≤19+8*deadline m)
    (hi : Inactive (output xs 0 (deadline m))) : QuietAfter xs 0 := by
  obtain ⟨T,hT,h⟩ := prefix_eventual xs m hm hl hv hs
  have h5 : 5^xs.length≤5^m := five_mono hl
  have hTd : T+5^xs.length≤deadline m := by
    have he : T+5^xs.length≤(4*m+38)*5^xs.length := by
      rw [show (4*m+38)=(4*m+37)+1 by omega,Nat.add_mul,Nat.one_mul]; omega
    exact Nat.le_trans he (Nat.mul_le_mul (by omega) h5)
  have hTbound : T≤deadline m := Nat.le_trans (Nat.le_add_right _ _) hTd
  have inactive_prefix (n : Nat) (hn : n≤deadline m) : Inactive (output xs 0 n) := by
    intro e he
    rw [show deadline m=n+(deadline m-n) by omega,output_add] at hi
    exact hi e (List.mem_append_left _ he)
  have hquiet : QuietAfter xs T := by
    rcases h with h | ⟨P,hP,hper⟩
    · exact h
    · apply quiet_of_period xs T P hper
      intro e he
      have hh := inactive_prefix (T+P) (by omega)
      rw [output_add,Nat.zero_add] at hh
      exact hh e (List.mem_append_right _ he)
  intro n e he
  by_cases hn : n≤T
  · exact inactive_prefix n (Nat.le_trans hn hTbound) e he
  · rw [show n=T+(n-T) by omega,output_add,Nat.zero_add] at he
    rcases List.mem_append.mp he with he|he
    · exact inactive_prefix T hTbound e he
    · exact hquiet (n-T) e he

#print axioms prefix_eventual
#print axioms inactive_deadline

/-- A one-tick ordinary prefix, exactly the singleton-word transduction. -/
def tick (xs : List Nat) (e : Sig) : List Nat × Sig :=
  ((levels xs [e]).1, (levels xs [e]).2.headD none)

private theorem levels_single (xs : List Nat) (e : Sig) : levels xs [e]=((tick xs e).1,[(tick xs e).2]) := by
  have h := (levels_length xs [e]).2
  unfold tick
  cases hh : (levels xs [e]).2 with
  | nil => simp [hh] at h
  | cons a t =>
    rw [hh] at h
    have ht : t=[] := by simpa using h
    subst t
    exact Prod.ext rfl (by rw [hh]; rfl)

private theorem tick_cons (x : Nat) (xs : List Nat) (e : Sig) :
    tick (x::xs) e=((G16.trans x (tick xs e).2).1::(tick xs e).1,(G16.trans x (tick xs e).2).2) := by
  unfold tick
  conv => lhs; simp only [levels]; rw [levels_single xs e]; simp [block]
  -- The singleton output and head coincide by the singleton lemma.
  rfl

private theorem network_prefix (xs ys : List Nat) (e : Sig) (hy : ys≠[]) :
    network e (xs.reverse++ys) =
      (((tick xs e).1).reverse++(network (tick xs e).2 ys).1,
        (network (tick xs e).2 ys).2) := by
  induction xs generalizing ys with
  | nil => simp [tick,levels]
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc]
    change network e (xs.reverse++(x::ys)) = _
    rw [ih (x::ys) (by simp),tick_cons]
    cases ys with
    | nil => contradiction
    | cons a t =>
      simp only [network,Prod.fst,Prod.snd,List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem tick_state (xs : List Nat) (t : Nat) :
    atState xs (t+1)=(tick (atState xs t) (some (.active 4))).1 := by
  rw [atState_add]; rfl

private theorem output_one (xs : List Nat) (t : Nat) :
    output xs t 1=[(tick (atState xs t) (some (.active 4))).2] := by
  change (levels (atState xs t) [some (.active 4)]).2=_
  exact congrArg Prod.snd (levels_single _ _)

private theorem state_length (xs : List Nat) (t : Nat) : (atState xs t).length=xs.length :=
  (levels_length _ _).1

private theorem orbit_add (s : List Nat) (t n : Nat) : orbit s (t+n)=orbit (orbit s t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show t+(n+1)=t+n+1 by omega,G16CrossModels.orbit33_snoc,ih,G16CrossModels.orbit33_snoc]

/-- Before the next top event, the complete frozen prefix is independent
    of the top value and retains its exact length. -/
theorem track_prefix (xs : List Nat) (a n : Nat) (hx : xs≠[])
    (hn : ∀ i<n, topP (orbit (xs.reverse++[a]) i)=none) :
    ∃ b, orbit (xs.reverse++[a]) n=(atState xs n).reverse++[b] := by
  induction n with
  | zero => exact ⟨a,by rw [atState_zero]; rfl⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih (fun i hi => hn i (by omega))
    have hlen : (atState xs n).reverse≠[] := by
      intro h
      have hl := congrArg List.length h
      rw [List.length_reverse,state_length] at hl
      exact hx (List.eq_nil_of_length_eq_zero hl)
    obtain ⟨u,us,hu⟩ := List.exists_cons_of_ne_nil hlen
    -- Use the network/source identity on the complete list, without an
    -- arbitrary head/tail convention.
    have heq : network (some (.active 4)) ((atState xs n).reverse++[b]) =
        (step ((atState xs n).reverse++[b]),topP ((atState xs n).reverse++[b])) := by
      rw [hu]
      cases us with
      | nil => exact network_step _ _ _
      | cons v vs => exact network_step _ _ _
    have h := network_prefix (atState xs n) [b] (some (.active 4)) (by simp)
    rw [heq] at h
    have hnone := hn n (by omega)
    rw [hb] at hnone
    have htop : (network (tick (atState xs n) (some (.active 4))).2 [b]).2=none := by
      rw [← hnone]; exact (congrArg Prod.snd h).symm
    rw [G16CrossModels.orbit33_snoc,hb,tick_state]
    have hstep := congrArg Prod.fst h
    simp only [Prod.fst] at hstep
    rw [hstep]
    cases ho : (tick (atState xs n) (some (.active 4))).2 with
    | none => exact ⟨b,rfl⟩
    | some e =>
      cases e with
      | passive v => exact ⟨b+v,rfl⟩
      | active u => simp [network,ho] at htop

private theorem event_output (xs : List Nat) (a n : Nat) (hx : xs≠[])
    (hn : ∀ i<n, topP (orbit (xs.reverse++[a]) i)=none) :
    (topP (orbit (xs.reverse++[a]) n)=none) ↔ Inactive (output xs n 1) := by
  obtain ⟨b,hb⟩ := track_prefix xs a n hx hn
  have hlen : (atState xs n).reverse≠[] := by
    intro h
    have hl := congrArg List.length h
    rw [List.length_reverse,state_length] at hl
    exact hx (List.eq_nil_of_length_eq_zero hl)
  obtain ⟨u,us,hu⟩ := List.exists_cons_of_ne_nil hlen
  have heq : network (some (.active 4)) ((atState xs n).reverse++[b]) =
      (step ((atState xs n).reverse++[b]),topP ((atState xs n).reverse++[b])) := by
    rw [hu]
    cases us with
    | nil => exact network_step _ _ _
    | cons v vs => exact network_step _ _ _
  have h := network_prefix (atState xs n) [b] (some (.active 4)) (by simp)
  rw [heq] at h
  have hsnd := congrArg Prod.snd h
  change topP ((atState xs n).reverse++[b]) = (network (tick (atState xs n) (some (.active 4))).2 [b]).2 at hsnd
  rw [hb,hsnd,output_one]
  cases ho : (tick (atState xs n) (some (.active 4))).2 with
  | none => simp [Inactive,active,network]
  | some e => cases e <;> simp [Inactive,active,network]

private theorem inactive_initial (xs : List Nat) (n : Nat)
    (h : ∀ i<n, Inactive (output xs i 1)) : Inactive (output xs 0 n) := by
  induction n with
  | zero =>
    have hl := output_length xs 0 0
    rw [List.eq_nil_of_length_eq_zero hl]
    simp [Inactive]
  | succ n ih =>
    have hn := ih (fun i hi => h i (by omega))
    rw [output_add,Nat.zero_add]
    intro e he
    rw [List.mem_append] at he
    exact he.elim (hn e) (h n (by omega) e)

/-- The first future top event, if it exists, lies within the depth budget.
    This statement is about the literal source orbit, not an isolated word. -/
theorem next_event_deadline (xs : List Nat) (a m n : Nat) (hx : xs≠[])
    (hm : 1≤m) (hl : xs.length≤m) (hv : OK xs) (hs : xs.sum≤19+8*deadline m)
    (hn : ∀ i<n, topP (orbit (xs.reverse++[a]) i)=none)
    (he : topP (orbit (xs.reverse++[a]) n)≠none) : n+1≤deadline m := by
  by_cases hb : n+1≤deadline m
  · exact hb
  · have hi : Inactive (output xs 0 (deadline m)) := by
      apply inactive_initial
      intro i hi
      have hin : i<n := by omega
      exact (event_output xs a i hx (fun j hj => hn j (by omega))).mp (hn i hin)
    have hq := inactive_deadline xs m hm hl hv hs hi
    have hqn := hq (n+1)
    rw [output_add,Nat.zero_add] at hqn
    have hii : Inactive (output xs n 1) := fun e he => hqn e (List.mem_append_right _ he)
    exact False.elim (he ((event_output xs a n hx hn).mpr hii))

#print axioms next_event_deadline

private theorem split_valid (s : List Nat) (hv : Agent27.G16.Valid s) :
    ∃ xs a, s=xs.reverse++[a] ∧ OK xs ∧ 1≤a := by
  induction s with
  | nil => exact False.elim hv
  | cons a t ih =>
    cases t with
    | nil => exact ⟨[],a,rfl,by simp [OK],hv⟩
    | cons b bs =>
      obtain ⟨xs,c,hc,hx,hcpos⟩ := ih hv.2
      refine ⟨xs++[a],c,?_,?_,hcpos⟩
      · rw [List.reverse_append,hc]; rfl
      · intro x hx'
        rw [List.mem_append] at hx'
        rcases hx' with h|h
        · exact hx x h
        · simp at h; subst x; exact hv.1

private theorem nonempty_prefix {xs : List Nat} {a : Nat} (h : 2≤(xs.reverse++[a]).length) : xs≠[] := by
  intro hnil; simp [hnil] at h

private theorem event_grows (s : List Nat) (hv : Agent27.G16.Valid s)
    (hl : 2≤s.length) (he : topP s≠none) (hs : G16Bridge.safe (topP s)) :
    s.length<(step s).length := by
  obtain ⟨xs,a,rfl,hx,ha⟩ := split_valid s hv
  have hn := nonempty_prefix hl
  obtain ⟨u,us,hu⟩ := List.exists_cons_of_ne_nil (show xs.reverse≠[] from by simpa using hn)
  have heq : network (some (.active 4)) (xs.reverse++[a]) =
      (step (xs.reverse++[a]),topP (xs.reverse++[a])) := by
    rw [hu]
    cases us with
    | nil => exact network_step _ _ _
    | cons v vs => exact network_step _ _ _
  have h := network_prefix xs [a] (some (.active 4)) (by simp)
  rw [heq] at h
  have hp := congrArg Prod.snd h
  have hstep := congrArg Prod.fst h
  change topP (xs.reverse++[a]) = (network (tick xs (some (.active 4))).2 [a]).2 at hp
  change step (xs.reverse++[a]) = (tick xs (some (.active 4))).1.reverse++(network (tick xs (some (.active 4))).2 [a]).1 at hstep
  rw [hp] at he hs
  rw [hstep]
  have htick : (tick xs (some (.active 4))).1.length=xs.length := (levels_length _ _).1
  cases ho : (tick xs (some (.active 4))).2 with
  | none => simp [network,ho] at he
  | some e =>
    cases e with
    | passive v => simp [network,ho] at he
    | active u =>
      have hnop : G16Bridge.noPower (a+u) := by simpa [network,ho,G16Bridge.safe] using hs
      have hg := G16Bridge.top_good (a+u) (a+u) (Nat.le_refl _) (by omega) hnop
      rw [← G16CrossModels.top27_eq,← G16CrossModels.top33_eq] at hg
      simp only [network,ho,List.length_append,List.length_reverse,List.length_singleton,htick,Prod.fst]
      omega

private def root (n : Nat) : List Nat := orbit [9,10] n

private theorem root_eq (n : Nat) : root n=G16OrbitBridge.sAt n := (G16CrossModels.orbit33_eq n).symm

private theorem root_succ (n : Nat) : root (n+1)=step (root n) := G16CrossModels.orbit33_snoc _ _

private theorem root_add (t n : Nat) : root (t+n)=orbit (root t) n := orbit_add [9,10] t n

private theorem root_event (n : Nat) : topP (root n)=(G16Bridge.specStep (G16OrbitBridge.sAt n)).2 := by
  rw [G16CrossModels.step33_eq,root_eq]

private theorem root_valid_mass (n : Nat) (hs : G16OrbitBridge.PrefixSafe n) :
    Agent27.G16.Valid (root n) ∧ 2≤(root n).length ∧ (root n).sum=19+8*n := by
  have hsafe : ∀ i<n, Agent27.G16.Safe (Agent27.G16.sourceOrbit i) := by
    intro i hi
    rw [← G16CrossModels.orbit27_eq]
    exact (G16CrossModels.safe27_eq _).mp (hs i hi)
  have h := Agent27.G16.orbit_valid_mass n hsafe
  rw [root_eq,G16CrossModels.orbit27_eq]
  exact h

private theorem deadline_mono {m d : Nat} (h : m≤d) : deadline m≤deadline d :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 64 h) (five_mono h)

private theorem deadline_double (m : Nat) : 2*deadline m≤deadline (m+1) := by
  unfold deadline
  rw [Nat.pow_succ]
  calc
    2*(64*m*5^m) = (128*m)*5^m := by rw [← Nat.mul_assoc,← Nat.mul_assoc]
    _ ≤ (64*(m+1)*5)*5^m := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ac_rfl

/-- First event after a birth whose time satisfies the inductive budget. -/
private theorem event_after_birth (n t : Nat) (ht : t≤n)
    (hb : t≤deadline (root t).length)
    (hn : ∀ i<n-t, topP (orbit (root t) i)=none)
    (hs : G16OrbitBridge.PrefixSafe n) (he : topP (root n)≠none) :
    n+1≤2*deadline (root n).length := by
  have hpre : G16OrbitBridge.PrefixSafe t := fun i hi => hs i (by omega)
  have hv := root_valid_mass t hpre
  obtain ⟨xs,a,hxs,hx,ha⟩ := split_valid _ hv.1
  have hl : (root t).length=xs.length+1 := by rw [hxs]; simp
  have hne : xs≠[] := nonempty_prefix (hxs ▸ hv.2.1)
  have hm : 1≤(root t).length := by have := hv.2.1; omega
  have hsum : xs.sum≤19+8*deadline (root t).length := by
    have h := hv.2.2
    rw [hxs,List.sum_append,List.sum_reverse] at h
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at h
    omega
  have hr : root n=orbit (root t) (n-t) := by
    conv => lhs; rw [show n=t+(n-t) by omega,root_add]
  have h0 : ∀ i<n-t, topP (orbit (xs.reverse++[a]) i)=none := by simpa [hxs] using hn
  have h1 : topP (orbit (xs.reverse++[a]) (n-t))≠none := by rw [← hxs,← hr]; exact he
  have hdel := next_event_deadline xs a (root t).length (n-t) hne hm (by omega) hx hsum h0 h1
  obtain ⟨b,hb'⟩ := track_prefix xs a (n-t) hne h0
  have hlength : (root n).length=(root t).length := by
    rw [hr,hxs,hb',List.length_append,List.length_reverse,state_length]
    simp
  rw [hlength]
  omega

/-- A safe root prefix always has a most recent growth entry whose time is
    at most the depth budget. No assumptions on future halting are used. -/
private theorem root_birth (n : Nat) (hs : G16OrbitBridge.PrefixSafe n) :
    ∃ t≤n, t≤deadline (root t).length ∧ ∀ i<n-t, topP (orbit (root t) i)=none := by
  induction n with
  | zero => exact ⟨0,by omega,by omega,fun i hi => by omega⟩
  | succ n ih =>
    have hpre : G16OrbitBridge.PrefixSafe n := fun i hi => hs i (by omega)
    obtain ⟨t,ht,hb,hn⟩ := ih hpre
    by_cases he : topP (root n)=none
    · refine ⟨t,by omega,hb,?_⟩
      intro i hi
      by_cases hj : i<n-t
      · exact hn i hj
      · have hij : i=n-t := by omega
        rw [hij,← root_add,show t+(n-t)=n by omega]
        exact he
    · have hbound := event_after_birth n t ht hb hn hpre he
      have hv := root_valid_mass n hpre
      have hsafe : G16Bridge.safe (topP (root n)) := by rw [root_event]; exact hs n (by omega)
      have hg := event_grows _ hv.1 hv.2.1 he hsafe
      rw [← root_succ] at hg
      have hd := Nat.le_trans (deadline_double (root n).length) (deadline_mono (show (root n).length+1≤(root (n+1)).length from hg))
      exact ⟨n+1,by omega,Nat.le_trans hbound hd,fun i hi => by omega⟩

/-- NEW: every authentic top event at depth m, including the first halting
    event, occurs by macro index 128*m*5^m. This avoids any numerical replay. -/
theorem root_event_deadline (n : Nat) (hs : G16OrbitBridge.PrefixSafe n)
    (he : (G16Bridge.specStep (G16OrbitBridge.sAt n)).2≠none) :
    n+1≤128*(G16OrbitBridge.sAt n).length*5^(G16OrbitBridge.sAt n).length := by
  obtain ⟨t,ht,hb,hn⟩ := root_birth n hs
  have h := event_after_birth n t ht hb hn hs (by rwa [root_event])
  rw [root_eq] at h
  unfold deadline at h
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at h
  exact h

/-- A first halting gate is necessarily a top event; thus depth controls the
    time even without knowing whether the authentic orbit ever halts. -/
theorem first_hit_depth (n : Nat) (hs : G16OrbitBridge.PrefixSafe n)
    (hb : ¬G16Bridge.safe (G16Bridge.specStep (G16OrbitBridge.sAt n)).2) :
    n+1≤128*(G16OrbitBridge.sAt n).length*5^(G16OrbitBridge.sAt n).length := by
  apply root_event_deadline n hs
  intro h; rw [h] at hb; exact hb trivial

#print axioms root_event_deadline
#print axioms first_hit_depth

private theorem step_length_of_noevent (s : List Nat) (hv : Agent27.G16.Valid s)
    (hl : 2≤s.length) (he : topP s=none) : (step s).length=s.length := by
  obtain ⟨xs,a,rfl,hx,ha⟩ := split_valid s hv
  have hn := nonempty_prefix hl
  obtain ⟨b,hb⟩ := track_prefix xs a 1 hn (by
    intro i hi
    have hi0 : i=0 := by omega
    subst i
    exact he)
  change step (xs.reverse++[a])=(atState xs 1).reverse++[b] at hb
  rw [hb,List.length_append,List.length_reverse,state_length]
  simp

/-- An orbit reaching its depth deadline without a hit and without
    sufficient growth has no future top event at all. The statement
    certifies infinite behavior using a finite root prefix. -/
theorem permanent_silence (n : Nat) (hs : G16OrbitBridge.PrefixSafe n)
    (hlate : 128*(G16OrbitBridge.sAt n).length*5^(G16OrbitBridge.sAt n).length≤n) :
    ∀ k, (G16Bridge.specStep (G16OrbitBridge.sAt (n+k))).2=none := by
  have hInv : ∀ k, G16OrbitBridge.PrefixSafe (n+k) ∧ (root (n+k)).length=(root n).length := by
    intro k
    induction k with
    | zero => simpa using And.intro hs (show (root n).length=(root n).length from rfl)
    | succ k ih =>
      have he : topP (root (n+k))=none := by
        by_cases hn : topP (root (n+k))=none
        · exact hn
        · have hb := root_event_deadline (n+k) ih.1 (by rwa [← root_event])
          rw [← root_eq,ih.2,root_eq] at hb
          omega
      have hnext : G16OrbitBridge.PrefixSafe (n+(k+1)) := by
        intro i hi
        by_cases hj : i<n+k
        · exact ih.1 i hj
        · have hi' : i=n+k := by omega
          subst i
          rw [← root_event,he]
          trivial
      have hv := root_valid_mass (n+k) ih.1
      refine ⟨hnext,?_⟩
      rw [show n+(k+1)=n+k+1 by omega,root_succ,step_length_of_noevent _ hv.1 hv.2.1 he,ih.2]
  intro k
  have hi := hInv k
  by_cases hn : (G16Bridge.specStep (G16OrbitBridge.sAt (n+k))).2=none
  · exact hn
  · have hb := root_event_deadline (n+k) hi.1 hn
    rw [← root_eq,hi.2,root_eq] at hb
    omega

/-- A finite verified prefix past the depth-dependent deadline is an
    unconditional nonhalting certificate, not a bounded nonhit result. -/
theorem allSafe_of_late_depth (n : Nat) (hs : G16OrbitBridge.PrefixSafe n)
    (hlate : 128*(G16OrbitBridge.sAt n).length*5^(G16OrbitBridge.sAt n).length≤n) :
    G16OrbitBridge.AllSafe := by
  intro i
  by_cases hi : i<n
  · exact hs i hi
  · rw [show i=n+(i-n) by omega,permanent_silence n hs hlate]
    trivial

#print axioms permanent_silence
#print axioms allSafe_of_late_depth

/-- Pure power-of-two envelope, useful for exact symbolic score comparisons. -/
theorem first_hit_exp (n : Nat) (hs : G16OrbitBridge.PrefixSafe n)
    (hb : ¬G16Bridge.safe (G16Bridge.specStep (G16OrbitBridge.sAt n)).2) :
    n+1≤2^(4*(G16OrbitBridge.sAt n).length+7) := by
  let m := (G16OrbitBridge.sAt n).length
  have h := first_hit_depth n hs hb
  change n+1≤128*m*5^m at h
  have hd : 2*deadline m≤2^(4*m+7) := by
    rw [show 4*m+7=(4*m+6)+1 by omega,Nat.pow_succ]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.mul_le_mul_right 2 (deadline_exp m))
  unfold deadline at hd
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at hd
  exact Nat.le_trans h hd

#print axioms first_hit_exp
end G16DepthDeadline
