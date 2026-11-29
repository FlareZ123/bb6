import SweepPumping

namespace BB6Coverage.Agent35.ScanInvariant
open BB6Coverage Agent31Pump
abbrev Bits := List Bool
structure DFA where
  next : Array (Nat × Nat)
  accept : Array Bool

def DFA.step (d : DFA) (i : Nat) (b : Bool) : Nat :=
  let p := d.next.getD i (0,0)
  if b then p.2 else p.1

def DFA.run (d : DFA) (i : Nat) : Bits → Nat
  | [] => i
  | b::w => d.run (d.step i b) w

def DFA.ok (d : DFA) (i : Nat) : Bool := d.accept.getD i false

theorem DFA.run_append (d : DFA) (i : Nat) (u v : Bits) :
    d.run i (u++v) = d.run (d.run i u) v := by
  induction u generalizing i with
  | nil => rfl
  | cons b u ih => exact ih (d.step i b)

theorem DFA.run_dead (d : DFA) (h0 : d.step 0 false = 0) (h1 : d.step 0 true = 0)
    (w : Bits) : d.run 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [DFA.run,h0,h1,ih]

structure Out where
  skip : Nat
  q : Nat
  deriving DecidableEq, Repr

def emit (d : DFA) (s : Out) : Bits → Option Out
  | [] => some s
  | b::w =>
    if s.skip = 0 then emit d ⟨0,d.step s.q b⟩ w
    else if b then none else emit d ⟨s.skip-1,s.q⟩ w

theorem emit_append (d : DFA) (s : Out) (u v : Bits) :
    emit d s (u++v) = (emit d s u).bind (fun t => emit d t v) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih =>
    simp only [List.cons_append,emit]
    split
    · exact ih _
    · split
      · rfl
      · exact ih _

theorem emit_zero (d : DFA) (q : Nat) (w : Bits) :
    emit d ⟨0,q⟩ w = some ⟨0,d.run q w⟩ := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => simpa only [emit,ite_true,DFA.run] using ih (d.step q b)

theorem emit_three (d : DFA) (q : Nat) (w : Bits) (o : Out)
    (h : emit d ⟨3,q⟩ w = some o) (hs : o.skip = 0) :
    ∃ tail, w = [false,false,false]++tail ∧ o.q = d.run q tail := by
  cases w with
  | nil => simp [emit] at h; subst o; contradiction
  | cons a w =>
    cases a
    · cases w with
      | nil => simp [emit] at h; subst o; contradiction
      | cons b w =>
        cases b
        · cases w with
          | nil => simp [emit] at h; subst o; contradiction
          | cons c w =>
            cases c
            · have hh : emit d ⟨0,q⟩ w = some o := h
              rw [emit_zero] at hh
              have ho := Option.some.inj hh
              subst o
              exact ⟨w,rfl,rfl⟩
            · simp [emit] at h
        · simp [emit] at h
    · simp [emit] at h

abbrev Tick := Nat → Bool → Option (Nat × Bits)
abbrev Finish := Nat → Option Bits
structure Row where
  i : Nat
  t : Nat
  o : Out
  deriving DecidableEq, Repr

def rowOK (d : DFA) (tick : Tick) (finish : Finish) (rs : List Row) (r : Row) : Bool :=
  (if d.ok r.i then
    match finish r.t with
    | none => false
    | some w => match emit d r.o w with
      | none => false
      | some o => o.skip == 0 && d.ok o.q
   else true) &&
  [false,true].all (fun b =>
    let j := d.step r.i b
    if j == 0 then true else
      match tick r.t b with
      | none => false
      | some (t,w) => match emit d r.o w with
        | none => false
        | some o => decide (⟨j,t,o⟩ ∈ rs))

/-- Finite product closure yields a total transduction into the output
    language for every accepted input. `sem` is instantiated by the
    actual raw Turing-machine scanner, with arbitrary untouched tails. -/
theorem invariant (d : DFA) (tick : Tick) (finish : Finish) (rs : List Row)
    (sem : Nat → Bits → Bits → Prop)
    (tick_sound : ∀ s b t u w v, tick s b = some (t,u) → sem t w v → sem s (b::w) (u++v))
    (finish_sound : ∀ s v, finish s = some v → sem s [] v)
    (h0 : d.step 0 false = 0) (h1 : d.step 0 true = 0) (hd : d.ok 0 = false)
    (hc : rs.all (rowOK d tick finish rs) = true)
    (r : Row) (hr : r ∈ rs) (w : Bits) (hw : d.ok (d.run r.i w) = true) :
    ∃ v o, sem r.t w v ∧ emit d r.o v = some o ∧ o.skip = 0 ∧ d.ok o.q = true := by
  induction w generalizing r with
  | nil =>
    have h := List.all_eq_true.mp hc r hr
    simp only [rowOK,Bool.and_eq_true] at h
    have hacc : d.ok r.i = true := hw
    rw [hacc,if_pos rfl] at h
    cases hf : finish r.t with
    | none => simp [hf] at h
    | some v =>
      cases he : emit d r.o v with
      | none => simp [hf,he] at h
      | some o =>
        simp only [hf,he,Bool.and_eq_true,beq_iff_eq] at h
        exact ⟨v,o,finish_sound _ _ hf,he,h.1.1,h.1.2⟩
  | cons b w ih =>
    have h := List.all_eq_true.mp hc r hr
    simp only [rowOK,Bool.and_eq_true] at h
    have hbit := List.all_eq_true.mp h.2 b (by cases b <;> simp)
    let j := d.step r.i b
    have hj : j ≠ 0 := by
      intro hz
      change d.ok (d.run j w) = true at hw
      rw [hz,d.run_dead h0 h1,hd] at hw
      contradiction
    change (if j == 0 then true else _) = true at hbit
    rw [if_neg (by simpa only [beq_iff_eq] using hj)] at hbit
    cases ht : tick r.t b with
    | none => simp [ht] at hbit
    | some tu =>
      obtain ⟨t,u⟩ := tu
      cases he : emit d r.o u with
      | none => simp [ht,he] at hbit
      | some o =>
        have hm : (⟨j,t,o⟩ : Row) ∈ rs := by simpa [ht,he] using hbit
        obtain ⟨v,f,hsem,hout,hskip,hacc⟩ := ih ⟨j,t,o⟩ hm hw
        refine ⟨u++v,f,tick_sound _ _ _ _ _ _ ht hsem,?_,hskip,hacc⟩
        rw [emit_append,he]
        exact hout

/-- A nonempty-step invariant gives unbounded live prefixes in raw semantics. -/
theorem never_of_invariant (p : PartialMachine) (I : Z0 → Prop)
    (entry : Nat) (z : Z0) (first : run0 p entry ⟨0,[],[]⟩ = some z) (hz : I z)
    (closed : ∀ z, I z → ∃ k t, 0 < k ∧ I t ∧ run0 p k z = some t)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t c, k ≤ t ∧ I c ∧ run0 p t ⟨0,[],[]⟩ = some c := by
    intro k
    induction k with
    | zero => exact ⟨entry,z,by omega,hz,first⟩
    | succ k ih =>
      obtain ⟨t,c,ht,hI,hr⟩ := ih
      obtain ⟨s,d,hs,hd,hstep⟩ := closed c hI
      exact ⟨t+s,d,by omega,hd,join0 hr hstep⟩
  intro n
  obtain ⟨t,c,ht,_,hr⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun p t start).map project = some c := (run_project p t start).trans hr
  cases h : Agent50Zipper.zrun p t start with
  | none => simp [h] at hz
  | some zz =>
    have H := Agent50Zipper.zrun_sound p m hm t start zz h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms invariant
#print axioms never_of_invariant
end BB6Coverage.Agent35.ScanInvariant
