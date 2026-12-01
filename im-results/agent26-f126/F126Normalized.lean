import F126Section
import F126OddReset
import F126EvenBatch
namespace BB6.Agent26F126Normalized
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent26F126GapDrain BB6.Agent26F126RightPass BB6.Agent26F126LeftPass BB6.Agent26F126Section BB6.Agent26F126OddReset BB6.Agent26F126EvenBatch

private theorem rep_add (P : List Bool) (a b : Nat) : rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [Nat.succ_add,rep,rep,ih,List.append_assoc]

private theorem last_bump (a : Nat) (as : List Nat) (n : Nat)
    (h : (a::as).getLast? = some n) :
    ∃ m, ((a+1)::as).getLast? = some m ∧ n ≤ m := by
  cases as with
  | nil => simp at h; subst n; exact ⟨a+1,rfl,by omega⟩
  | cons b bs => exact ⟨n,by simpa only [List.getLast?_cons_cons] using h,by omega⟩

theorem left_last {mode : Bool} {L : List Bool} {ns : List Nat}
    {phase : Bool} {out : List Bool} {buf : List Nat}
    (h : BB6.Agent26F126LeftPass.Pass mode L ns phase out buf)
    (n : Nat) (hn : ns.getLast? = some n) :
    ∃ m, buf.getLast? = some m ∧ n ≤ m := by
  induction h with
  | aTurn L a as => exact last_bump a as n hn
  | fTurn L ns => exact ⟨n,hn,by omega⟩
  | aBlank a as => exact last_bump a as n hn
  | fBlank ns => exact ⟨n,hn,by omega⟩
  | fOne L ns => exact ⟨n,hn,by omega⟩
  | step g k odd L a as phase out buf h ih =>
    apply ih
    cases g <;> simpa only [Gap.extra,List.nil_append,List.cons_append,List.getLast?_cons_cons] using hn

def lead : List Bool → Nat
  | true::xs => lead xs+1
  | _ => 0

private theorem lead_ones (n : Nat) (L : List Bool) : lead (ones n++L) = n+lead L := by
  induction n with
  | zero => simp [ones,rep]
  | succ n ih =>
    change lead (true::(ones n++L)) = n+1+lead L
    rw [lead,ih]; omega

private theorem left_lead {mode : Bool} {L : List Bool} {ns : List Nat}
    {phase : Bool} {out : List Bool} {buf : List Nat}
    (h : BB6.Agent26F126LeftPass.Pass mode L ns phase out buf) : lead L = 0 := by
  cases h with
  | aTurn | fTurn | aBlank | fBlank | fOne => rfl
  | step g => cases g <;> rfl

private theorem pair_ones (k : Nat) : rep pair k = ones (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,ih,show 2*(k+1)=2*k+2 by omega]; change pair ++ rep [true] (2*k) = rep [true] (2*k+2); rw [show 2*k+2=2+2*k by omega,rep_add]; rfl

private theorem input_even (k : Nat) (L : List Bool) : one4++rep pair k++L = ones (4+2*k)++L := by
  rw [pair_ones,show one4=ones 4 by rfl]
  simp only [ones,rep_add]

private theorem input_odd (k : Nat) (L : List Bool) : one3++rep pair k++L = ones (3+2*k)++L := by
  rw [pair_ones,show one3=ones 3 by rfl]
  simp only [ones,rep_add]

private theorem lead_at_least_three (L : List Bool) : 3 ≤ lead (one3++L) := by
  change 3 ≤ lead (ones 3++L)
  rw [lead_ones]; omega

private theorem left_base {mode : Bool} {L : List Bool} {ns : List Nat}
    {phase : Bool} {base : List Bool} {buf : List Nat}
    (h : BB6.Agent26F126LeftPass.Pass mode L ns phase base buf) : 3 ≤ lead base := by
  induction h with
  | aTurn L n ns => change 3 ≤ lead (one3++(one3++L)); exact lead_at_least_three _
  | fTurn L ns => change 3 ≤ lead (one3++([true,true]++L)); exact lead_at_least_three _
  | aBlank n ns => decide
  | fBlank ns => decide
  | fOne L ns => change 3 ≤ lead (one3++false::L); exact lead_at_least_three _
  | step g k odd L n ns phase out buf h ih => exact ih

/-- The last (oldest) buffer atom controls the new right tip. An A pass
    preserves at least three previous ones; a B pass exposes its exact zero run. -/
theorem right_last_growth {phase : Bool} {ns : List Nat} {L out : List Bool}
    (h : BB6.Agent26F126RightPass.Pass phase ns L out)
    (n : Nat) (hn : ns.getLast? = some n) (hb : 3 ≤ lead L) :
    n+3 ≤ lead out ∨ ∃ tail, out=one3++zeros (n-2)++true::tail := by
  induction h with
  | aNil L => simp at hn
  | bNil L => simp at hn
  | aCons a as L out h ih =>
    cases as with
    | nil =>
      simp at hn; subst n; cases h
      left; rw [lead_ones]; omega
    | cons b bs =>
      apply ih (by simpa only [List.getLast?_cons_cons] using hn)
      rw [lead_ones]; omega
  | bCons k ns L out h ih =>
    cases ns with
    | nil =>
      simp at hn; subst n; cases h
      exact Or.inr ⟨L,by rw [show k+2-2=k by omega]; rfl⟩
    | cons b bs =>
      apply ih (by simpa only [List.getLast?_cons_cons] using hn)
      rw [List.append_assoc]
      exact lead_at_least_three _

/-- Every completed section either increases the tip by at least two ones,
    or exposes the exact long gap corresponding to its oldest buffer atom. -/
theorem section_growth {w out : List Bool} (h : Section w out) :
    lead w+2 ≤ lead out ∨ ∃ n tail, lead w ≤ n+1 ∧ out=one3++zeros (n-2)++true::tail := by
  cases h with
  | even k L phase base out buf hl hr =>
    rw [input_even,lead_ones,left_lead hl]
    obtain ⟨n,hn,hle⟩ := left_last hl (2*k+3) rfl
    rcases right_last_growth hr n hn (left_base hl) with hh | ⟨tail,hh⟩
    · left; omega
    · exact Or.inr ⟨n,tail,by omega,hh⟩
  | odd k L phase base out buf hl hr =>
    rw [input_odd,lead_ones,left_lead hl]
    obtain ⟨n,hn,hle⟩ := left_last hl (2*k+3) rfl
    rcases right_last_growth hr n hn (left_base hl) with hh | ⟨tail,hh⟩
    · left; omega
    · exact Or.inr ⟨n,tail,by omega,hh⟩

def resetOut (n : Nat) (tail : List Bool) : List Bool :=
  one4++rep pair (8+3*((n-10)/4))++zeros ((n-10)%4)++true::tail

/-- Normalize the B branch by a 151-step odd reset and the maximal even batch.
    The relation records enough information for exact source composition. -/
inductive Normalized (w : List Bool) : List Bool → Prop where
  | direct (out : List Bool) (h : Section w out) (hg : lead w+2 ≤ lead out) : Normalized w out
  | reset (out : List Bool) (n : Nat) (tail : List Bool)
      (h : Section w out) (hn : lead w ≤ n+1) (hn10 : 10 ≤ n)
      (hs : out=one3++zeros (n-2)++true::tail) : Normalized w (resetOut n tail)

theorem normalized_exists {w out : List Bool} (h : Section w out) (hw : 20 ≤ lead w) :
    ∃ v, Normalized w v := by
  rcases section_growth h with hg | ⟨n,tail,hn,hs⟩
  · exact ⟨out,.direct out h hg⟩
  · exact ⟨resetOut n tail,.reset out n tail h hn (by omega) hs⟩

private theorem reset_lead (n : Nat) (tail : List Bool) :
    20+6*((n-10)/4) ≤ lead (resetOut n tail) := by
  unfold resetOut
  rw [List.append_assoc, input_even, lead_ones]
  omega

theorem reset_amplification {w : List Bool} {n : Nat} {tail : List Bool}
    (hn : lead w ≤ n+1) (hn10 : 10 ≤ n) :
    3*lead w ≤ 2*lead (resetOut n tail)+2 := by
  have hh := reset_lead n tail
  omega

theorem normalized_growth {w v : List Bool} (h : Normalized w v) (hw : 20 ≤ lead w) :
    lead w+2 ≤ lead v := by
  cases h with
  | direct out h hg => exact hg
  | reset out n tail h hn hn10 hs =>
    have H := reset_amplification (tail:=tail) hn hn10
    omega


private theorem four_zeros (q : Nat) : rep zero4 q = zeros (4*q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [rep,ih,show 4*(q+1)=4+4*q by omega]
    change rep [false] 4 ++ rep [false] (4*q) = rep [false] (4+4*q)
    rw [rep_add]

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- Exact primitive cost of the normalization, after the ordinary section. -/
theorem reset_sound (n : Nat) (tail : List Bool) (hn : 10 ≤ n) :
    run0 p (151+clock 8 ((n-10)/4))
      (rightBlank (one3++zeros (n-2)++true::tail)) =
      some (rightBlank (resetOut n tail)) := by
  let q := (n-10)/4
  let r := (n-10)%4
  have hz : zeros (n-2) = zero4++zero4++rep zero4 q++zeros r := by
    rw [four_zeros]
    change rep [false] (n-2) = rep [false] 4 ++ rep [false] 4 ++ rep [false] (4*q) ++ rep [false] r
    rw [←rep_add,←rep_add,←rep_add]
    congr 1
    dsimp [q,r]; omega
  have h0 := odd_reset (rep zero4 q++zeros r++true::tail)
  have h1 := batch 8 q (zeros r++true::tail)
  rw [show one20=one4++rep pair 8 by rfl] at h0
  simp only [List.append_assoc] at h0 h1
  have H := join0 h0 h1
  rw [hz]
  simpa only [resetOut,q,r,List.append_assoc] using H

theorem normalized_sound {w v : List Bool} (h : Normalized w v) :
    ∃ t, 0<t ∧ run0 p t (rightBlank w) = some (rightBlank v) := by
  cases h with
  | direct out h hg => exact BB6.Agent26F126Section.sound h
  | reset out n tail h hn hn10 hs =>
    obtain ⟨t,ht,hr⟩ := BB6.Agent26F126Section.sound h
    rw [hs] at hr
    exact ⟨t+(151+clock 8 ((n-10)/4)),by omega,join0 hr (reset_sound n tail hn10)⟩

def root20 : List Bool := ones 20++[false]++ones 14

theorem root20_live : run0 p 374 ⟨0,[],[]⟩ = some (rightBlank root20) := by decide

theorem root20_lead : lead root20=20 := by decide

/-- The actual normalized orbit, indexed by completed normalized returns. -/
inductive Reach : Nat → List Bool → Prop where
  | root : Reach 0 root20
  | step {i : Nat} {w v : List Bool} (h : Reach i w) (hs : Normalized w v) : Reach (i+1) v

theorem reach_growth {i : Nat} {w : List Bool} (h : Reach i w) : 20+2*i ≤ lead w := by
  induction h with
  | root => rw [root20_lead]; omega
  | step h hs ih => have H := normalized_growth hs (by omega); omega

/-- The only remaining hypothesis is availability of an ordinary Section at
    each normalized reachable word. No upper bound on the tip size is needed. -/
theorem never_if_sections_total
    (hclosed : ∀ i w, Reach i w → ∃ out, Section w out)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ n, ∃ t w, n ≤ t ∧ Reach n w ∧
      run0 p t ⟨0,[],[]⟩ = some (rightBlank w) := by
    intro n
    induction n with
    | zero => exact ⟨374,root20,by omega,.root,root20_live⟩
    | succ n ih =>
      obtain ⟨t,w,ht,hR,hr⟩ := ih
      obtain ⟨out,hout⟩ := hclosed n w hR
      have hg := reach_growth hR
      obtain ⟨v,hv⟩ := normalized_exists hout (by omega)
      obtain ⟨u,hu,hs⟩ := normalized_sound hv
      exact ⟨t+u,v,by omega,.step hR hv,join0 hr hs⟩
  intro n
  obtain ⟨t,w,ht,_,hr⟩ := arbitrary n
  have hz : (zrun p t Agent31Pump.start).map project = some (rightBlank w) :=
    (run_project p t Agent31Pump.start).trans hr
  cases h : zrun p t Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound p m hm t Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms section_growth
#print axioms normalized_exists
#print axioms reset_amplification
#print axioms normalized_growth
#print axioms reset_sound
#print axioms normalized_sound
#print axioms root20_live
#print axioms reach_growth
#print axioms never_if_sections_total

/-- The oldest atom is unchanged unless it is the sole atom of an A turn,
    in which case the right pass starts in A and the sole atom is bumped. -/
theorem left_last_exact {mode : Bool} {L : List Bool} {ns : List Nat}
    {phase : Bool} {out : List Bool} {buf : List Nat}
    (h : BB6.Agent26F126LeftPass.Pass mode L ns phase out buf)
    (n : Nat) (hn : ns.getLast? = some n) :
    buf.getLast? = some n ∨ (phase = false ∧ buf = [n+1]) := by
  induction h with
  | aTurn L a as =>
    cases as with
    | nil =>
      simp at hn
      subst n
      exact Or.inr ⟨rfl,rfl⟩
    | cons b bs => exact Or.inl (by simpa only [List.getLast?_cons_cons] using hn)
  | fTurn L ns => exact Or.inl hn
  | aBlank a as =>
    cases as with
    | nil =>
      simp at hn
      subst n
      exact Or.inr ⟨rfl,rfl⟩
    | cons b bs => exact Or.inl (by simpa only [List.getLast?_cons_cons] using hn)
  | fBlank ns => exact Or.inl hn
  | fOne L ns => exact Or.inl hn
  | step g k odd L a as phase out buf h ih =>
    apply ih
    cases g <;> simpa only [Gap.extra,List.nil_append,List.cons_append,List.getLast?_cons_cons] using hn

private theorem right_single_a_growth {n : Nat} {L out : List Bool}
    (h : BB6.Agent26F126RightPass.Pass false [n] L out)
    (hb : 3 ≤ lead L) : n+3 ≤ lead out := by
  cases h with
  | aCons a as L out h =>
    cases h
    rw [lead_ones]
    omega

/-- Strengthening of section_growth: the long gap is generated by an
    unchanged, hence odd, oldest atom. It is never the bumped singleton. -/
theorem section_growth_odd {w out : List Bool} (h : Section w out) :
    lead w+2 ≤ lead out ∨
    ∃ n tail, n % 2 = 1 ∧ lead w ≤ n+1 ∧ out=one3++zeros (n-2)++true::tail := by
  cases h with
  | even k L phase base out buf hl hr =>
    rw [input_even,lead_ones,left_lead hl]
    rcases left_last_exact hl (2*k+3) rfl with he | ⟨hp,hb⟩
    · rcases right_last_growth hr (2*k+3) he (left_base hl) with hh | ⟨tail,hh⟩
      · left; omega
      · exact Or.inr ⟨2*k+3,tail,by omega,by omega,hh⟩
    · subst phase
      subst buf
      have hh := right_single_a_growth hr (left_base hl)
      left; omega
  | odd k L phase base out buf hl hr =>
    rw [input_odd,lead_ones,left_lead hl]
    rcases left_last_exact hl (2*k+3) rfl with he | ⟨hp,hb⟩
    · rcases right_last_growth hr (2*k+3) he (left_base hl) with hh | ⟨tail,hh⟩
      · left; omega
      · exact Or.inr ⟨2*k+3,tail,by omega,by omega,hh⟩
    · subst phase
      subst buf
      have hh := right_single_a_growth hr (left_base hl)
      left; omega

/-- Odd oldest atoms leave precisely a gap of one or three after normalization. -/
theorem reset_odd_gap (n : Nat) (tail : List Bool) (hn : 10 ≤ n) (ho : n % 2 = 1) :
    ((n-10)%4=1 ∨ (n-10)%4=3) ∧
    resetOut n tail = ones (20+6*((n-10)/4))++zeros ((n-10)%4)++true::tail := by
  constructor
  · omega
  · unfold resetOut
    rw [List.append_assoc,input_even]
    rw [show 4+2*(8+3*((n-10)/4))=20+6*((n-10)/4) by omega]
    simp only [List.append_assoc]

/-- Restrict the normalized transition to the actual parity of the oldest atom.
    This smaller relation suffices for the source nonhalting argument. -/
inductive OddNormalized (w : List Bool) : List Bool → Prop where
  | direct (out : List Bool) (h : Section w out) (hg : lead w+2 ≤ lead out) :
      OddNormalized w out
  | reset (out : List Bool) (n : Nat) (tail : List Bool)
      (h : Section w out) (hn : lead w ≤ n+1) (hn10 : 10 ≤ n)
      (ho : n % 2 = 1)
      (hs : out=one3++zeros (n-2)++true::tail) :
      OddNormalized w (resetOut n tail)

theorem odd_normalized_exists {w out : List Bool} (h : Section w out) (hw : 20 ≤ lead w) :
    ∃ v, OddNormalized w v := by
  rcases section_growth_odd h with hg | ⟨n,tail,ho,hn,hs⟩
  · exact ⟨out,.direct out h hg⟩
  · exact ⟨resetOut n tail,.reset out n tail h hn (by omega) ho hs⟩

theorem OddNormalized.toNormalized {w v : List Bool} (h : OddNormalized w v) : Normalized w v := by
  cases h with
  | direct out h hg => exact .direct out h hg
  | reset out n tail h hn hn10 ho hs => exact .reset out n tail h hn hn10 hs

inductive OddReach : Nat → List Bool → Prop where
  | root : OddReach 0 root20
  | step {i : Nat} {w v : List Bool} (h : OddReach i w) (hs : OddNormalized w v) : OddReach (i+1) v

theorem OddReach.toReach {i : Nat} {w : List Bool} (h : OddReach i w) : Reach i w := by
  induction h with
  | root => exact .root
  | step h hs ih => exact .step ih hs.toNormalized

/-- Only the odd-reset normalized orbit needs to be certified total. -/
theorem never_if_odd_sections_total
    (hclosed : ∀ i w, OddReach i w → ∃ out, Section w out)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ n, ∃ t w, n ≤ t ∧ OddReach n w ∧
      run0 p t ⟨0,[],[]⟩ = some (rightBlank w) := by
    intro n
    induction n with
    | zero => exact ⟨374,root20,by omega,.root,root20_live⟩
    | succ n ih =>
      obtain ⟨t,w,ht,hR,hr⟩ := ih
      obtain ⟨out,hout⟩ := hclosed n w hR
      have hg := reach_growth hR.toReach
      obtain ⟨v,hv⟩ := odd_normalized_exists hout (by omega)
      obtain ⟨u,hu,hs⟩ := normalized_sound hv.toNormalized
      exact ⟨t+u,v,by omega,.step hR hv,join0 hr hs⟩
  intro n
  obtain ⟨t,w,ht,_,hr⟩ := arbitrary n
  have hz : (zrun p t Agent31Pump.start).map project = some (rightBlank w) :=
    (run_project p t Agent31Pump.start).trans hr
  cases h : zrun p t Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound p m hm t Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms section_growth_odd
#print axioms reset_odd_gap
#print axioms never_if_odd_sections_total

end BB6.Agent26F126Normalized
