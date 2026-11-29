import NeutralPrefixWalk

namespace BB6.Agent27NeutralPrefix

/-- Exact all-budget drain semantics in charge coordinates. -/
abbrev Code := Nat → Nat → Option (Nat × Nat)

def addCharge (q : Nat) (v : Option (Nat × Nat)) : Option (Nat × Nat) :=
  v.map fun p => (p.1,p.2+q)

theorem addCharge_add (q r : Nat) (v : Option (Nat × Nat)) :
    addCharge q (addCharge r v) = addCharge (q+r) v := by
  cases v with
  | none => rfl
  | some p => rcases p with ⟨a,c⟩; simp [addCharge]; omega

structure Laws (D : Code) : Prop where
  zero : ∀ a, D a 0 = some (a,0)
  r0 : ∀ a b, 0<b → D a (3*b) = D (a+1) (b-1)
  r1zero : ∀ b, D 0 (3*b+1) = none
  r1pos : ∀ a b, 0<a → D a (3*b+1) = addCharge 4 (D (a-1) b)
  r2zero : ∀ b, D 0 (3*b+2) = addCharge 1 (D 0 b)
  r2pos : ∀ a b, 0<a → D a (3*b+2) = addCharge 2 (D (a-1) (b+1))

/-- Encode a least-significant-first prefix on a positive suffix. -/
def encode : List Digit → Nat → Nat
  | [],b => b
  | x::xs,b => 3*encode xs b + x.val

def bump (b : Nat) : Carry → Nat
  | .neg => b-1
  | .zero => b
  | .pos => b+1

theorem encode_positive (w : List Digit) (b : Nat) (hb : 0<b) : 0<encode w b := by
  induction w with
  | nil => exact hb
  | cons x xs ih => simp only [encode]; omega

def sem (D : Code) (w : List Digit) (b : Nat) (s : Act) : Option (Nat × Nat) :=
  addCharge s.q (D s.a (bump (encode w b) s.c))

/-- Every table entry of the actual prefix transducer is one exact
source drain reduction, including its charge and shifted suffix. -/
theorem sem_step (D : Code) (L : Laws D) (x : Digit) (w : List Digit)
    (b : Nat) (hb : 0<b) (s : Act) :
    sem D (x::w) b s = (astep s x).bind (sem D w b) := by
  have he := encode_positive w b hb
  rcases s with ⟨a,c,q⟩
  cases c <;> cases x <;> simp only [sem,encode,Digit.val,bump,astep,up,down1,down2]
  · rw [show 3*encode w b+0-1=3*(encode w b-1)+2 by omega]
    by_cases ha : a=0
    · subst a; simp [L.r2zero,addCharge_add,sem,bump]
    · simp [ha,L.r2pos _ _ (by omega : 0<a),addCharge_add,sem,bump]
      rw [show encode w b-1+1=encode w b by omega]
  · rw [show 3*encode w b+1-1=3*encode w b by omega,L.r0 _ _ he]
    rfl
  · rw [show 3*encode w b+2-1=3*encode w b+1 by omega]
    by_cases ha : a=0
    · subst a; simp [L.r1zero,addCharge]
    · simp [ha,L.r1pos _ _ (by omega : 0<a),addCharge_add,sem,bump]
  · rw [Nat.add_zero,L.r0 _ _ he]; rfl
  · by_cases ha : a=0
    · subst a; simp [L.r1zero,addCharge]
    · simp [ha,L.r1pos _ _ (by omega : 0<a),addCharge_add,sem,bump]
  · by_cases ha : a=0
    · subst a; simp [L.r2zero,addCharge_add,sem,bump]
    · simp [ha,L.r2pos _ _ (by omega : 0<a),addCharge_add,sem,bump]
  · rw [show 3*encode w b+0+1=3*encode w b+1 by omega]
    by_cases ha : a=0
    · subst a; simp [L.r1zero,addCharge]
    · simp [ha,L.r1pos _ _ (by omega : 0<a),addCharge_add,sem,bump]
  · rw [show 3*encode w b+1+1=3*encode w b+2 by omega]
    by_cases ha : a=0
    · subst a; simp [L.r2zero,addCharge_add,sem,bump]
    · simp [ha,L.r2pos _ _ (by omega : 0<a),addCharge_add,sem,bump]
  · rw [show 3*encode w b+2+1=3*(encode w b+1) by omega,L.r0 _ _ (by omega)]
    simp [sem,bump]

theorem sem_run (D : Code) (L : Laws D) (w : List Digit) (b : Nat) (hb : 0<b)
    (s : Act) : sem D w b s = (actRun w s).bind (sem D [] b) := by
  induction w generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [sem_step D L x xs b hb,actRun]
    cases h : astep s x with
    | none => rfl
    | some t => exact ih t

theorem prefix_run (D : Code) (L : Laws D) (w : List Digit) (b a : Nat) (hb : 0<b) :
    D a (encode w b) = (actRun w (astart a)).bind (sem D [] b) := by
  have h := sem_run D L w b hb (astart a)
  simpa [sem,astart,bump,addCharge] using h

theorem code_three (D : Code) (L : Laws D) (a : Nat) : D a 3=some (a+1,0) := by
  rw [show (3:Nat)=3*1 by decide,L.r0 _ _ (by decide),show (1:Nat)-1=0 by decide,L.zero]

theorem code_six (D : Code) (L : Laws D) (a : Nat) : D a 6=some (a,4) := by
  rw [show (6:Nat)=3*2 by decide,L.r0 _ _ (by decide),show (2:Nat)-1=3*0+1 by decide,
    L.r1pos _ _ (by omega),L.zero]
  simp [addCharge]

/-- Universal floor necessity in actual drain semantics: a failed floor
kills one of two adjacent budgets for every positive suffix. -/
theorem floor_failure (D : Code) (L : Laws D) (w : List Digit) (A b : Nat)
    (hb : 0<b) (hs : ¬safe w (rstart A)) :
    D A (encode w b) = none ∨ D (A+1) (encode w b) = none := by
  have h := unsafe_aborts w _ _ _ (start_related A)
    (by rw [raise_start]; exact start_related (A+1)) hs
  rcases h with h|h
  · left; rw [prefix_run D L w b A hb,h]; rfl
  · right; rw [prefix_run D L w b (A+1) hb,h]; rfl

theorem refRun_lower (w : List Digit) (s : Ref) :
    s.h-(w.length:Int) ≤ (refRun w s).h := by
  induction w generalizing s with
  | nil => simp [refRun]
  | cons x xs ih =>
    have h := ih (rstep s x)
    have hl := step_lower s x
    simp only [List.length_cons,refRun]
    omega

def endpoint (w : List Digit) : Ref := refRun w (rstart 0)

theorem endpoint_shift (w : List Digit) (a : Nat) :
    refRun w (rstart a) = shift a (endpoint w) := by
  have h := refRun_shift a w (rstart 0)
  rw [shift_start,Nat.zero_add] at h
  exact h

theorem related_aligned {s : Ref} {u : Act} (hr : Related s u) (h : 0≤s.h) :
    u = ⟨s.h.toNat,s.c,s.q⟩ := by
  rcases hr.2 with ⟨_,ha,hc,hq⟩|⟨hn,_,_,_,_⟩
  · rcases u with ⟨a,c,q⟩
    dsimp at ha hc hq
    subst c; subst q
    have ha' : a=s.h.toNat := by omega
    subst a; rfl
  · omega

/-- For large initial budgets the ordinary reference endpoint is exact,
without any zero-budget discrepancy. -/
theorem large_prefix (D : Code) (L : Laws D) (w : List Digit) (a b : Nat)
    (ha : w.length+1≤a) (hb : 0<b) :
    D a (encode w b) = addCharge (endpoint w).q
      (D ((endpoint w).h+(a:Int)).toNat (bump b (endpoint w).c)) := by
  have hsafe := safe_large w (rstart a) (by simp [rstart]; omega)
  obtain ⟨u,hu,hr⟩ := safe_simulates w _ _ (start_related a) hsafe
  have hl := refRun_lower w (rstart a)
  change (a:Int)-(w.length:Int) ≤ (refRun w (rstart a)).h at hl
  have hz : 0≤(refRun w (rstart a)).h := by omega
  have he := related_aligned hr hz
  rw [endpoint_shift] at he
  rw [prefix_run D L w b a hb,hu,he]
  rfl

theorem code_one (D : Code) (L : Laws D) (a : Nat) (ha : 0<a) :
    D a 1 = some (a-1,4) := by
  rw [show (1:Nat)=3*0+1 by decide,L.r1pos _ _ ha,L.zero]
  simp [addCharge]

theorem code_two (D : Code) (L : Laws D) (a : Nat) (ha : 2≤a) :
    D a 2 = some (a-2,6) := by
  rw [show (2:Nat)=3*0+2 by decide,L.r2pos _ _ (by omega),code_one D L _ (by omega)]
  simp [addCharge]
  omega

/-- Two large-budget calls force both endpoint coordinates and the exact
charge. This uses only the residual block counts zero through three. -/
theorem endpoint_necessary_two (D : Code) (L : Laws D) (w : List Digit) (a1 a2 C : Nat)
    (ha1 : w.length+2≤a1) (ha2 : w.length+2≤a2)
    (h1 : D a1 (encode w 1) = addCharge C (D a1 1))
    (h2 : D a2 (encode w 2) = addCharge C (D a2 2)) :
    endpoint w = ⟨0,.zero,C⟩ := by
  rw [large_prefix D L w a1 1 (by omega) (by decide),code_one D L _ (by omega)] at h1
  rw [large_prefix D L w a2 2 (by omega) (by decide),code_two D L _ (by omega)] at h2
  have hl : -(w.length:Int)≤(endpoint w).h := by
    simpa [rstart,endpoint] using refRun_lower w (rstart 0)
  generalize hs : endpoint w = s at h1 h2 hl ⊢
  rcases s with ⟨h,c,q⟩
  dsimp at hl h1 h2
  let u1 := (h+(a1:Int)).toNat
  let u2 := (h+(a2:Int)).toNat
  change addCharge q (D u1 (bump 1 c))=addCharge C (some (a1-1,4)) at h1
  change addCharge q (D u2 (bump 2 c))=addCharge C (some (a2-2,6)) at h2
  have hu1 : 2≤u1 := by dsimp [u1]; omega
  have hu2 : 2≤u2 := by dsimp [u2]; omega
  cases c with
  | neg =>
    simp [bump,L.zero,code_one D L u2 (by omega),addCharge] at h1 h2
    omega
  | zero =>
    simp [bump,code_one D L u1 (by omega),code_two D L u2 hu2,addCharge] at h1 h2
    have he : h=0 := by dsimp [u1,u2] at h1 h2; omega
    have hq : q=C := by omega
    subst h; subst q; rfl
  | pos =>
    simp [bump,code_two D L u1 hu1,code_three D L u2,addCharge] at h1 h2
    omega

theorem endpoint_necessary (D : Code) (L : Laws D) (w : List Digit) (a C : Nat)
    (ha : w.length+2≤a)
    (h1 : D a (encode w 1) = addCharge C (D a 1))
    (h2 : D a (encode w 2) = addCharge C (D a 2)) :
    endpoint w = ⟨0,.zero,C⟩ :=
  endpoint_necessary_two D L w a a C ha ha h1 h2

/-- Sufficient floor condition and exact zero-endpoint: every budget at or
above A transports the entire Option-valued suffix. -/
theorem neutral_sufficient (D : Code) (L : Laws D) (w : List Digit) (A C : Nat)
    (hs : safe w (rstart A)) (he : endpoint w = ⟨0,.zero,C⟩) :
    ∀ a b, A≤a → 0<b → D a (encode w b)=addCharge C (D a b) := by
  intro a b ha hb
  have hsafe := safe_monotone w A a ha hs
  obtain ⟨u,hu,hr⟩ := safe_simulates w _ _ (start_related a) hsafe
  rw [endpoint_shift,he] at hr
  have hu' := related_aligned hr (by simp [shift])
  have heq : u = ⟨a,.zero,C⟩ := by simpa [shift] using hu'
  rw [prefix_run D L w b a hb,hu,heq]
  rfl

/-- Four finite checks are equivalent to the infinite family of neutral
identities, with sharp universal lower-budget threshold A. -/
def NeutralAt (D : Code) (w : List Digit) (A C : Nat) : Prop :=
  ∀ a b, A≤a → 0<b → D a (encode w b)=addCharge C (D a b)

def FourTests (D : Code) (w : List Digit) (A C : Nat) : Prop :=
  let a := max A (w.length+2)
  D a (encode w 1)=addCharge C (D a 1) ∧
  D a (encode w 2)=addCharge C (D a 2) ∧
  D A (encode w 3)=addCharge C (D A 3) ∧
  D (A+1) (encode w 3)=addCharge C (D (A+1) 3)

theorem four_tests_of_neutral {D : Code} {w : List Digit} {A C : Nat}
    (h : NeutralAt D w A C) : FourTests D w A C := by
  dsimp [FourTests]
  exact ⟨h _ _ (by omega) (by decide),h _ _ (by omega) (by decide),
    h _ _ (by omega) (by decide),h _ _ (by omega) (by decide)⟩

theorem floor_and_endpoint_of_tests (D : Code) (L : Laws D) (w : List Digit) (A C : Nat)
    (h : FourTests D w A C) : safe w (rstart A) ∧ endpoint w=⟨0,.zero,C⟩ := by
  rcases h with ⟨h1,h2,h3,h4⟩
  refine ⟨?_,endpoint_necessary D L w _ C (by omega) h1 h2⟩
  by_cases hs : safe w (rstart A)
  · exact hs
  exfalso
  rcases floor_failure D L w A 3 (by decide) hs with h|h
  · rw [h,code_three D L] at h3; simp [addCharge] at h3
  · rw [h,code_three D L] at h4; simp [addCharge] at h4

theorem neutral_iff (D : Code) (L : Laws D) (w : List Digit) (A C : Nat) :
    NeutralAt D w A C ↔ safe w (rstart A) ∧ endpoint w=⟨0,.zero,C⟩ := by
  exact ⟨fun h => floor_and_endpoint_of_tests D L w A C (four_tests_of_neutral h),
    fun h => neutral_sufficient D L w A C h.1 h.2⟩

theorem neutral_iff_four_tests (D : Code) (L : Laws D) (w : List Digit) (A C : Nat) :
    NeutralAt D w A C ↔ FourTests D w A C := by
  exact ⟨four_tests_of_neutral,fun h => (neutral_iff D L w A C).2
    (floor_and_endpoint_of_tests D L w A C h)⟩

/-- The least uniform initial budget is a single maximum deficit. -/
def required : List Digit → Ref → Nat
  | [],s => (-(s.h+s.c.val)).toNat
  | x::xs,s => max (-(s.h+s.c.val)).toNat (required xs (rstep s x))

theorem safe_iff_required (w : List Digit) (s : Ref) (A : Nat) :
    safe w (shift A s) ↔ required w s≤A := by
  have h (t : Ref) : Good (shift A t) ↔ (-(t.h+t.c.val)).toNat≤A := by
    simp only [Good,shift]; omega
  induction w generalizing s with
  | nil => exact h s
  | cons x xs ih =>
    rw [safe,rstep_shift,required,Nat.max_le]
    exact and_congr (h s) (ih (rstep s x))

def threshold (w : List Digit) : Nat := required w (rstart 0)

theorem neutral_iff_threshold (D : Code) (L : Laws D) (w : List Digit) (A C : Nat) :
    NeutralAt D w A C ↔ threshold w≤A ∧ endpoint w=⟨0,.zero,C⟩ := by
  rw [neutral_iff D L]
  have hs := safe_iff_required w (rstart 0) A
  rw [shift_start,Nat.zero_add] at hs
  exact and_congr_left' hs

/-- The weaker, parity-matching identities used by the authentic #623
branch map already force full unrestricted neutrality. -/
def MatchingAt (D : Code) (w : List Digit) (A C : Nat) : Prop :=
  ∀ a b, A≤a → 0<b → a%2=b%2 → D a (encode w b)=addCharge C (D a b)

private def goodSuffix (a : Nat) : Nat := if a%2=0 then 6 else 3
private theorem suffix_good (D : Code) (L : Laws D) (a C : Nat) :
    0<goodSuffix a ∧ a%2=goodSuffix a%2 ∧
      addCharge C (D a (goodSuffix a))≠none := by
  by_cases h : a%2=0
  · simp [goodSuffix,h,code_six D L,addCharge]
  · have h1 : a%2=1 := by omega
    simp [goodSuffix,h1,code_three D L,addCharge]

theorem matching_iff_neutral (D : Code) (L : Laws D) (w : List Digit) (A C : Nat) :
    MatchingAt D w A C ↔ NeutralAt D w A C := by
  constructor
  · intro hm
    apply (neutral_iff D L w A C).2
    let a1 := 2*(A+w.length+2)+1
    let a2 := 2*(A+w.length+2)
    have he := endpoint_necessary_two D L w a1 a2 C
      (by dsimp [a1]; omega) (by dsimp [a2]; omega)
      (hm a1 1 (by dsimp [a1]; omega) (by decide) (by dsimp [a1]; omega))
      (hm a2 2 (by dsimp [a2]; omega) (by decide) (by dsimp [a2]; omega))
    refine ⟨?_,he⟩
    by_cases hs : safe w (rstart A)
    · exact hs
    exfalso
    rcases unsafe_aborts w (rstart A) (astart A) (astart (A+1))
      (start_related A) (by rw [raise_start]; exact start_related (A+1)) hs with h|h
    · obtain ⟨hb,hpar,hgood⟩ := suffix_good D L A C
      have ht := hm A (goodSuffix A) (by omega) hb hpar
      rw [prefix_run D L w _ _ hb,h] at ht
      exact hgood ht.symm
    · obtain ⟨hb,hpar,hgood⟩ := suffix_good D L (A+1) C
      have ht := hm (A+1) (goodSuffix (A+1)) (by omega) hb hpar
      rw [prefix_run D L w _ _ hb,h] at ht
      exact hgood ht.symm
  · intro h a b ha hb _
    exact h a b ha hb

theorem encode_ge (w : List Digit) (b : Nat) : b≤encode w b := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simp only [encode]; omega

theorem encode_formula (w : List Digit) (b : Nat) :
    encode w b=3^w.length*b+encode w 0 := by
  induction w with
  | nil => simp [encode]
  | cons x xs ih =>
    simp only [encode,List.length_cons,Nat.pow_succ,ih]
    rw [Nat.mul_comm (3^xs.length) 3,Nat.mul_assoc]
    omega

theorem residue_lt (w : List Digit) : encode w 0<3^w.length := by
  induction w with
  | nil => decide
  | cons x xs ih =>
    have hx : x.val<3 := by cases x <;> decide
    simp only [encode,List.length_cons,Nat.pow_succ]
    omega

#print axioms neutral_iff_threshold
#print axioms matching_iff_neutral
#print axioms encode_formula
#print axioms neutral_iff
#print axioms neutral_iff_four_tests
#print axioms floor_failure

end BB6.Agent27NeutralPrefix
