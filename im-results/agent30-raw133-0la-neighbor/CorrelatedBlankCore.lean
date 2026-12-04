import CorrelatedPeriodicCore

namespace BB6.CorrelatedBlank
open BB6Coverage BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.CorrelatedSection
open BB6.CorrelatedPeriodic
set_option maxHeartbeats 0

/-- A joint tape DFA whose finite representatives tolerate arbitrary
blank padding at both ends. Unlike the periodic-tail interface, there
is no special machine-specific boundary guard. -/
def rightPadOK {n : Nat} (d : DFA n) : Bool :=
  (List.finRange n).all (fun q => !terminal d q || terminal d (d.next q .zero))

theorem terminal_pad {n : Nat} (d : DFA n) (h : rightPadOK d = true)
    (q : Fin n) (hq : terminal d q = true) (k : Nat) :
    terminal d (run d q (bits (List.replicate k false))) = true := by
  induction k generalizing q with
  | zero => exact hq
  | succ k ih =>
    have hr := List.all_eq_true.mp h q (List.mem_finRange q)
    have hn : terminal d (d.next q .zero) = true := by simpa [hq] using hr
    exact ih _ hn

theorem accept_pad_right {n : Nat} (d : DFA n) (h : rightPadOK d = true)
    (l r : List Bool) (k : Nat) (ha : accepts d (encode l r) = true) :
    accepts d (encode l (r++List.replicate k false)) = true := by
  let q := run d d.start (mark l ++ bits r)
  have he : terminal d q = true := by
    simpa [q,encode,accepts,terminal,CorrelatedSection.run_append,CorrelatedSection.run] using ha
  have hh := terminal_pad d h q he k
  simpa [q,encode,bits,List.map_append,List.append_assoc,accepts,terminal,CorrelatedSection.run_append,CorrelatedSection.run] using hh

/-- The nontrivial inclusion pairs are a sparse finite relation.
Dead-source and identity pairs need no explicit entries. -/
def sparseCert {n : Nat} (pre dead : Fin n → Bool)
    (pairs : List (Fin n × Fin n)) : Cert n :=
  ⟨pre,dead,fun q r => dead q || (q == r) || pairs.contains (q,r)⟩

def pairCheck {n : Nat} (d : DFA n) (c : Cert n) (qr : Fin n × Fin n) : Bool :=
  (!terminal d qr.1 || terminal d qr.2) &&
    both (fun b => c.good (d.next qr.1 (bit b)) (d.next qr.2 (bit b)))

theorem sparse_goodOK {n : Nat} (d : DFA n) (pre dead : Fin n → Bool)
    (pairs : List (Fin n × Fin n))
    (hd : deadOK d (sparseCert pre dead pairs) = true)
    (hs : pairs.all (pairCheck d (sparseCert pre dead pairs)) = true) :
    goodOK d (sparseCert pre dead pairs) = true := by
  let c := sparseCert pre dead pairs
  change goodOK d c = true
  unfold goodOK
  apply List.all_eq_true.mpr
  intro q hq
  apply List.all_eq_true.mpr
  intro r hr
  by_cases hg : c.good q r = true
  · have hpair : pairCheck d c (q,r) = true := by
      by_cases hdead : dead q = true
      · have hh := List.all_eq_true.mp hd q hq
        have hrow : (!terminal d q && both (fun b => dead (d.next q (bit b)))) = true := by
          simpa [sparseCert,hdead] using hh
        obtain ⟨ht,hb⟩ := Bool.and_eq_true_iff.mp hrow
        have hc : both (fun b => c.good (d.next q (bit b)) (d.next r (bit b))) = true := by
          have h0 := both_true hb false
          have h1 := both_true hb true
          simp [both,c,sparseCert,h0,h1]
        simpa [pairCheck,ht,hc]
      · by_cases he : q = r
        · subst r
          simp [pairCheck,both,c,sparseCert]
        · have hm : pairs.contains (q,r) = true := by
            simpa [c,sparseCert,Bool.eq_false_iff.mpr hdead,he] using hg
          exact List.all_eq_true.mp hs (q,r) (List.contains_iff_mem.mp hm)
    simpa [pairCheck,hg] using hpair
  · simp [Bool.eq_false_iff.mpr hg]

def macroAt {n : Nat} (d : DFA n) (c : Cert n) (m : Macro) (q : Fin n) : Bool :=
  let x := run d q (mark m.li ++ bits m.ri)
  let y := run d q (mark m.lf ++ bits m.rf)
  c.dead x || (m.safe && c.good x y)

def macroOK {n : Nat} (d : DFA n) (c : Cert n) (m : Macro) : Bool :=
  (List.finRange n).all (fun q => !c.pre q || macroAt d c m q)

theorem macro_rewrite {n : Nat} (d : DFA n) (c : Cert n)
    (hp : preOK d c = true) (hd : deadOK d c = true) (hg : goodOK d c = true)
    (m : Macro) (hm : macroOK d c m = true) (L R : List Bool)
    (hli : m.li ≠ []) (h : accepts d (encode (m.li++L) (m.ri++R)) = true) :
    m.safe = true ∧ (m.lf ≠ [] → accepts d (encode (m.lf++L) (m.rf++R)) = true) := by
  let q := run d d.start (bits L.reverse)
  let x := run d q (mark m.li ++ bits m.ri)
  let y := run d q (mark m.lf ++ bits m.rf)
  have hpre : c.pre q = true := pre_run d c hp L.reverse
  have ha : terminal d (run d x (bits R)) = true := by
    simpa [x,q,encode,mark_append _ _ hli,bits,List.map_append,List.append_assoc,
      accepts,terminal,CorrelatedSection.run_append,CorrelatedSection.run] using h
  have hr := List.all_eq_true.mp hm q (List.mem_finRange q)
  have hr' : c.dead x || (m.safe && c.good x y) = true := by
    simpa [macroAt,x,y,hpre] using hr
  have hnd : c.dead x = false := by
    cases hh : c.dead x with
    | false => rfl
    | true => have hf := dead_sound d c hd x hh R; rw [ha] at hf; contradiction
  have hs : m.safe = true ∧ c.good x y = true := by
    simpa [hnd,Bool.and_eq_true_iff] using hr'
  refine ⟨hs.1,fun hlf => ?_⟩
  have hout := good_sound d c hg x y hs.2 R ha
  simpa [y,q,encode,mark_append _ _ hlf,bits,List.map_append,List.append_assoc,
    accepts,terminal,CorrelatedSection.run_append,CorrelatedSection.run] using hout

def Section {n : Nat} (d : DFA n) (z : Z0) : Prop :=
  ∃ l r, l ≠ [] ∧ ZEq z ⟨0,l,r⟩ ∧ accepts d (encode l r) = true

theorem step {n : Nat} (d : DFA n) (c : Cert n) (p : PartialMachine) (t : Tree)
    (ht : t.valid p [] [] = true) (hshape : shapesOK t = true)
    (hpre : preOK d c = true) (hdead : deadOK d c = true)
    (hgood : goodOK d c = true) (hrules : t.leaves.all (macroOK d c) = true)
    (hz : d.next d.start .zero = d.start) (hpad : rightPadOK d = true)
    (z : Z0) (h : Section d z) :
    ∃ k z', 0 < k ∧ run0 p k z = some z' ∧ Section d z' := by
  obtain ⟨l,r,hl,he,ha⟩ := h
  let lp := l++List.replicate t.depth false
  let rp := r++List.replicate t.depth false
  have he' : ZEq z ⟨0,lp,rp⟩ :=
    z_trans he ⟨rfl,stack_pad l t.depth,stack_pad r t.depth⟩
  have ha' : accepts d (encode lp rp) = true :=
    accept_pad_right d hpad lp r t.depth (accept_pad d hz l r hl t.depth ha)
  obtain ⟨m,hm,hvalid,L,R,hli,hri⟩ :=
    t.select p [] [] lp rp ht (by simp [lp]) (by simp [rp])
  simp only [List.nil_append] at hli hri
  have hmi := input_nonempty t hshape m hm
  have hin : accepts d (encode (m.li++L) (m.ri++R)) = true := by
    rw [← hli,← hri]
    exact ha'
  obtain ⟨hs,hout⟩ := macro_rewrite d c hpre hdead hgood m
    (List.all_eq_true.mp hrules m hm) L R hmi hin
  have hmo := output_nonempty t hshape m hm hs
  obtain ⟨hk,hr⟩ := m.sound p hvalid hs L R
  have he'' : ZEq ⟨0,m.li++L,m.ri++R⟩ z := by
    rw [← hli,← hri]
    exact z_symm he'
  obtain ⟨z',hr',heq⟩ := run_congr p m.cost he'' hr
  refine ⟨m.cost,z',hk,hr',m.lf++L,m.rf++R,?_,z_symm heq,hout hmo⟩
  simp [hmo]

#print axioms sparse_goodOK
#print axioms step
end BB6.CorrelatedBlank
