import CorrelatedMacroTransport
import CorrelatedSectionCore
import Lean.Elab.Tactic.Omega

namespace BB6.CorrelatedPeriodic
open BB6Coverage BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.CorrelatedSection
set_option maxHeartbeats 0

def Q : List Bool := [false,true]

theorem rep_add (a b : Nat) : rep Q (a+b) = rep Q a ++ rep Q b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [rep,ih,List.append_assoc]

theorem rep_length (n : Nat) : (rep Q n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep,List.length_append,ih]; simp [Q]; omega

/-- Peel 01 pairs from the far end of a word. The reverse accumulator
keeps the operation structurally recursive. -/
def peel : List Bool → List Bool × Nat
  | true::false::xs => let (r,n) := peel xs; (r,n+1)
  | xs => (xs,0)

def normalize (w : List Bool) : List Bool × Nat :=
  let (r,n) := peel w.reverse
  (r.reverse,n)

theorem peel_sound (w : List Bool) :
    (peel w).1.reverse ++ rep Q (peel w).2 = w.reverse := by
  match w with
  | [] => rfl
  | false::xs => simp [peel,rep]
  | [true] => rfl
  | true::true::xs => simp [peel,rep]
  | true::false::xs =>
    have ih := peel_sound xs
    simp only [peel]
    cases h : peel xs with
    | mk r n =>
      simp only [h,rep,List.reverse_cons] at ih ⊢
      rw [← rep_snoc Q n,← List.append_assoc,ih]
      simp [Q,List.append_assoc]

theorem normalize_sound (w : List Bool) :
    (normalize w).1 ++ rep Q (normalize w).2 = w := by
  have h := peel_sound w.reverse
  cases he : peel w.reverse with
  | mk r n => simpa [normalize,he] using h

def mark (l : List Bool) : List Sym :=
  bits l.tail.reverse ++ [if l.headD false then .b else .a]

def encode (l r : List Bool) : List Sym :=
  mark l ++ bits r ++ [.stop]

def bounceB (l r : List Bool) : Bool :=
  !l.headD false && (r == [true,true])

theorem mark_append (u v : List Bool) (hu : u ≠ []) :
    mark (u++v) = bits v.reverse ++ mark u := by
  cases u with
  | nil => contradiction
  | cons b u => simp [mark,bits,List.reverse_append,List.map_append,List.append_assoc]

theorem bounce_append (u v r : List Bool) (hu : u ≠ []) :
    bounceB (u++v) r = bounceB u r := by
  cases u with
  | nil => contradiction
  | cons b u => rfl

theorem run_zeroes {n : Nat} (d : DFA n)
    (hz : d.next d.start .zero = d.start) (k : Nat) :
    run d d.start (bits (List.replicate k false)) = d.start := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ,bits,bit,CorrelatedSection.run,hz] using ih

theorem accept_pad {n : Nat} (d : DFA n)
    (hz : d.next d.start .zero = d.start) (l r : List Bool)
    (hl : l ≠ []) (k : Nat) (ha : accepts d (encode l r) = true) :
    accepts d (encode (l++List.replicate k false) r) = true := by
  rw [encode,mark_append _ _ hl,List.reverse_replicate]
  simp only [List.append_assoc,accepts,CorrelatedSection.run_append,run_zeroes d hz]
  simpa [encode,accepts,CorrelatedSection.run_append] using ha

def longRule (c : Macro) : Rule :=
  ⟨mark c.li ++ bits c.ri, mark c.lf ++ bits c.rf,true,c.safe,true⟩

def nearRule (c : Macro) (s : List Bool) : Rule :=
  ⟨encode c.li (c.ri++s),encode c.lf (normalize (c.rf++s)).1,false,c.safe,true⟩

def crossRule (c : Macro) (k : Nat) : Rule :=
  let u := c.ri.take k
  let e := c.ri.drop k
  let v := normalize (c.rf++Q.drop e.length)
  ⟨encode c.li u,encode c.lf v.1,false,c.safe,
    e.isPrefixOf Q && (decide (0 < v.2) || bounceB c.lf v.1)⟩

def nearTails : List (List Bool) := [[],[false],[true]]

def macroRules (D : Nat) (c : Macro) : List Rule :=
  longRule c ::
  ((nearTails.filter (fun s => !bounceB c.li (c.ri++s))).map (nearRule c)) ++
  (((List.range c.ri.length).filter (fun k =>
    !bounceB c.li (c.ri.take k) && (c.ri.drop k).isPrefixOf (rep Q D))).map (crossRule c))

def bounceRule : Rule := ⟨[.a,.one,.one,.stop],[.b,.one,.one,.stop],false,true,true⟩

def rules (t : Tree) : List Rule := bounceRule :: t.leaves.flatMap (macroRules t.depth)

def shapesOK (t : Tree) : Bool :=
  t.leaves.all (fun c => !c.li.isEmpty && (!c.safe || !c.lf.isEmpty))

theorem input_nonempty (t : Tree) (h : shapesOK t = true)
    (c : Macro) (hc : c ∈ t.leaves) : c.li ≠ [] := by
  have hh := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h c hc)).1
  cases he : c.li <;> simp [he] at hh ⊢

theorem output_nonempty (t : Tree) (h : shapesOK t = true)
    (c : Macro) (hc : c ∈ t.leaves) (hs : c.safe = true) : c.lf ≠ [] := by
  have hh := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h c hc)).2
  cases he : c.lf <;> simp [he,hs] at hh ⊢

theorem rule_mem (t : Tree) (c : Macro) (hc : c ∈ t.leaves)
    (r : Rule) (hr : r ∈ macroRules t.depth c) : r ∈ rules t :=
  List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨c,hc,hr⟩))

theorem long_mem (t : Tree) (c : Macro) (hc : c ∈ t.leaves) :
    longRule c ∈ rules t :=
  rule_mem t c hc _ (by simp [macroRules])

theorem near_mem (t : Tree) (c : Macro) (hc : c ∈ t.leaves)
    (s : List Bool) (hs : s ∈ nearTails)
    (hb : bounceB c.li (c.ri++s) = false) :
    nearRule c s ∈ rules t := by
  apply rule_mem t c hc
  simp only [macroRules,List.mem_cons,List.mem_append]
  exact Or.inl (Or.inr (List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs,by simp [hb]⟩,rfl⟩))

theorem cross_mem (t : Tree) (c : Macro) (hc : c ∈ t.leaves)
    (k : Nat) (hk : k < c.ri.length)
    (hb : bounceB c.li (c.ri.take k) = false)
    (he : c.ri.drop k <+: rep Q t.depth) :
    crossRule c k ∈ rules t := by
  apply rule_mem t c hc
  simp only [macroRules,List.mem_cons,List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨k,List.mem_filter.mpr
    ⟨List.mem_range.mpr hk,by simp [hb,List.isPrefixOf_iff_prefix.mpr he]⟩,rfl⟩)

def cfg (l r : List Bool) (m : Nat) : Z0 :=
  ⟨0,l,r++rep Q m⟩

def Section {n : Nat} (d : DFA n) (z : Z0) : Prop :=
  ∃ l r m, l ≠ [] ∧ ZEq z (cfg l r m) ∧ accepts d (encode l r) = true ∧
    (bounceB l r = true ∨ 0 < m)

theorem from_macro {n : Nat} (d : DFA n) (p : PartialMachine) (t : Tree)
    (hshape : shapesOK t = true) (c : Macro) (hc : c ∈ t.leaves)
    (hv : c.valid p = true) (hs : c.safe = true)
    (z : Z0) (L R u : List Bool) (j : Nat)
    (he : ZEq ⟨0,c.li++L,R⟩ z)
    (hR : ∃ tail, R=c.ri++tail ∧ c.rf++tail=u++rep Q j)
    (ha : accepts d (encode (c.lf++L) u) = true)
    (hg : bounceB (c.lf++L) u = true ∨ 0 < j) :
    ∃ k z', 0 < k ∧ run0 p k z = some z' ∧ Section d z' := by
  obtain ⟨tail,hi,ho⟩ := hR
  obtain ⟨hp,hr⟩ := c.sound p hv hs L tail
  have he' : ZEq ⟨0,c.li++L,c.ri++tail⟩ z := by simpa [hi] using he
  obtain ⟨z',hz',hzq⟩ := run_congr p c.cost he' hr
  refine ⟨c.cost,z',hp,hz',c.lf++L,u,j,?_,?_,ha,hg⟩
  · have hh := output_nonempty t hshape c hc hs
    simp [hh]
  · have hh := z_symm hzq
    simpa [cfg,ho] using hh

theorem mark_encode_append (u L r : List Bool) (hu : u ≠ []) :
    encode (u++L) r = bits L.reverse ++ encode u r := by
  simp only [encode,mark_append _ _ hu,List.append_assoc]

theorem regular_step {n : Nat} (d : DFA n) (cert : Cert n)
    (p : PartialMachine) (t : Tree) (ht : t.valid p [] [] = true)
    (hshape : shapesOK t = true) (hc : rulesOK d cert (rules t) = true)
    (hz : d.next d.start .zero = d.start)
    (z : Z0) (l r : List Bool) (m : Nat) (hl : l ≠ [])
    (he : ZEq z (cfg l r m)) (ha : accepts d (encode l r) = true)
    (hb : bounceB l r = false) (hm : 0 < m) :
    ∃ k z', 0 < k ∧ run0 p k z = some z' ∧ Section d z' := by
  let lp := l++List.replicate t.depth false
  have hpad : ZEq (cfg l r m) (cfg lp r m) :=
    ⟨rfl,stack_pad l t.depth,stack_refl _⟩
  have hap : accepts d (encode lp r) = true := accept_pad d hz l r hl t.depth ha
  have hbp : bounceB lp r = false := by
    simpa [lp,bounce_append _ _ _ hl] using hb
  have hlen : t.depth ≤ lp.length := by simp [lp]
  have hrlen : t.depth ≤ (r++rep Q t.depth).length := by simp [rep_length]; omega
  obtain ⟨c,hcm,hcv,L,R,hli,hri⟩ := t.select p [] [] lp (r++rep Q t.depth) ht hlen hrlen
  simp only [List.nil_append] at hli hri
  have hci := input_nonempty t hshape c hcm
  have he' : ZEq ⟨0,c.li++L,r++rep Q m⟩ z := by
    have hh := z_symm (z_trans he hpad)
    simpa [cfg,hli] using hh
  have haccept : accepts d (encode (c.li++L) r) = true := by simpa [hli] using hap
  have hnon : bounceB c.li r = false := by simpa [hli,bounce_append _ _ _ hci] using hbp
  by_cases hp : c.ri <+: r
  · obtain ⟨s,hs⟩ := hp
    subst r
    cases s with
    | nil =>
      have hrule := near_mem t c hcm [] (by simp [nearTails]) hnon
      have hinput : accepts d (bits L.reverse ++ (nearRule c []).src) = true := by
        simpa [nearRule,mark_encode_append _ _ _ hci] using haccept
      obtain ⟨hcs,_,hout⟩ := exact_rewrite d cert _ hc _ hrule rfl _ hinput
      have hco := output_nonempty t hshape c hcm hcs
      let v := normalize c.rf
      apply from_macro d p t hshape c hcm hcv hcs z L _ v.1 (v.2+m) he'
      · refine ⟨rep Q m,by simp,?_⟩
        rw [rep_add,← List.append_assoc]
        exact congrArg (fun x => x++rep Q m) (normalize_sound c.rf).symm
      · simpa [nearRule,v,mark_encode_append _ _ _ hco] using hout
      · exact Or.inr (by omega)
    | cons a s =>
      cases s with
      | nil =>
        have hs : [a] ∈ nearTails := by cases a <;> simp [nearTails]
        have hrule := near_mem t c hcm [a] hs hnon
        have hinput : accepts d (bits L.reverse ++ (nearRule c [a]).src) = true := by
          simpa [nearRule,mark_encode_append _ _ _ hci] using haccept
        obtain ⟨hcs,_,hout⟩ := exact_rewrite d cert _ hc _ hrule rfl _ hinput
        have hco := output_nonempty t hshape c hcm hcs
        let v := normalize (c.rf++[a])
        apply from_macro d p t hshape c hcm hcv hcs z L _ v.1 (v.2+m) he'
        · refine ⟨[a]++rep Q m,by simp [List.append_assoc],?_⟩
          rw [rep_add,← List.append_assoc,← List.append_assoc]
          exact congrArg (fun x => x++rep Q m) (normalize_sound (c.rf++[a])).symm
        · simpa [nearRule,v,mark_encode_append _ _ _ hco] using hout
        · exact Or.inr (by omega)
      | cons b s =>
        have hrule := long_mem t c hcm
        have hinput : accepts d (bits L.reverse ++ (longRule c).src ++ bits (a::b::s) ++ [.stop]) = true := by
          simpa [longRule,encode,mark_append _ _ hci,bits,List.map_append,List.append_assoc] using haccept
        obtain ⟨hcs,_,hout⟩ := suffix_rewrite d cert _ hc _ hrule rfl _ a b s hinput
        have hco := output_nonempty t hshape c hcm hcs
        apply from_macro d p t hshape c hcm hcv hcs z L _ (c.rf++a::b::s) m he'
        · exact ⟨(a::b::s)++rep Q m,by simp [List.append_assoc],by simp [List.append_assoc]⟩
        · simpa [longRule,encode,mark_append _ _ hco,bits,List.map_append,List.append_assoc] using hout
        · exact Or.inr hm
  · have h1 : c.ri <+: r++rep Q t.depth := ⟨R,hri.symm⟩
    have h2 : r <+: c.ri := (List.prefix_or_prefix_of_prefix h1 (List.prefix_append r _)).resolve_left hp
    let j := r.length
    let e := c.ri.drop j
    have htake : c.ri.take j = r := (List.prefix_iff_eq_take.mp h2).symm
    have hsplit : r++e = c.ri := by rw [← htake]; exact List.take_append_drop j _
    have hj : j < c.ri.length := by
      have hh := h2.length_le
      by_cases heq : j < c.ri.length
      · exact heq
      · have hlen : c.ri.length = r.length := by dsimp [j] at heq; omega
        have ht : c.ri.take j = c.ri := List.take_of_length_le (by simp [j,hlen])
        have hsame : c.ri = r := ht.symm.trans htake
        exact False.elim (hp (hsame ▸ List.prefix_refl r))
    have htail : rep Q t.depth = e++R := by
      have hh := hri
      rw [← hsplit,List.append_assoc] at hh
      exact (List.append_inj hh rfl).2
    have hepre : e <+: rep Q t.depth := ⟨R,htail.symm⟩
    have hrule := cross_mem t c hcm j hj (by rw [htake]; exact hnon) hepre
    have hinput : accepts d (bits L.reverse ++ (crossRule c j).src) = true := by
      simpa [crossRule,htake,mark_encode_append _ _ _ hci] using haccept
    obtain ⟨hcs,hguard,hout⟩ := exact_rewrite d cert _ hc _ hrule rfl _ hinput
    have hco := output_nonempty t hshape c hcm hcs
    let v := normalize (c.rf++Q.drop e.length)
    have hguard' : e.isPrefixOf Q = true ∧ (0 < v.2 ∨ bounceB c.lf v.1 = true) := by
      simpa [crossRule,e,v,Bool.and_eq_true_iff,Bool.or_eq_true] using hguard
    have heQ := List.prefix_iff_eq_append.mp (List.isPrefixOf_iff_prefix.mp hguard'.1)
    have hrep : rep Q m = Q++rep Q (m-1) := by
      cases m with
      | zero => omega
      | succ m => simp [rep]
    apply from_macro d p t hshape c hcm hcv hcs z L _ v.1 (v.2+(m-1)) he'
    · refine ⟨Q.drop e.length++rep Q (m-1),?_,?_⟩
      · calc
          r++rep Q m = r++(Q++rep Q (m-1)) := by rw [hrep]
          _ = r++((e++Q.drop e.length)++rep Q (m-1)) :=
            congrArg (fun q => r++(q++rep Q (m-1))) heQ.symm
          _ = c.ri++(Q.drop e.length++rep Q (m-1)) := by
            rw [← hsplit]; simp [List.append_assoc]
      · rw [rep_add,← List.append_assoc,← List.append_assoc]
        exact congrArg (fun x => x++rep Q (m-1)) (normalize_sound (c.rf++Q.drop e.length)).symm
    · simpa [crossRule,e,v,mark_encode_append _ _ _ hco] using hout
    · rcases hguard'.2 with hg | hg
      · exact Or.inr (by omega)
      · exact Or.inl (by rw [bounce_append _ _ _ hco]; exact hg)

#print axioms regular_step
end BB6.CorrelatedPeriodic
