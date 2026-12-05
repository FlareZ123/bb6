import PairedGapReversePlan
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- Long-reserve reverse scans have only an odd/even phase action:
    A and C interchange on odd gaps; B immediately enters marked B. -/
def reversePhase (p : PosPhase) (g : Nat) : PosPhase :=
  match p with
  | .a => if g%2=0 then .a else .c
  | .c => if g%2=0 then .c else .a
  | .b | .marked => .marked

theorem reversePlan_phase (p : PosPhase) (a g : Nat) :
    (reversePlan p a g).phase=reversePhase p g := by
  cases g with
  | zero => cases p <;> rfl
  | succ h =>
    have he : (h+1)%2=0 ↔ ¬ h%2=0 := by omega
    cases p <;> simp only [reversePlan,reversePhase,he,PosPhase.noConfusion,
      before001,altRun,altEven,altOne,after0011,ReversePlan.comp,copyGap]
    all_goals split <;> simp_all [altEven,altOne,after0011,ReversePlan.comp,copyGap]

theorem reversePlan_head_A (a b g : Nat) :
    (reversePlan .a a g).first=(reversePlan .a b g).first := by
  cases g with
  | zero => rfl
  | succ h => simp [reversePlan,before001,altRun,ReversePlan.comp]

theorem reversePlan_head_C_even (a b g : Nat) (he : g%2=0) :
    (reversePlan .c a g).first=(reversePlan .c b g).first := by
  cases g with
  | zero => rfl
  | succ h =>
    have hn : ¬ h%2=0 := by omega
    simp [reversePlan,before001,altRun,altEven,altOne,after0011,ReversePlan.comp,hn]

theorem reversePlan_head_marked (a b g : Nat) :
    (reversePlan .marked a g).first=(reversePlan .marked b g).first := by
  rfl

/-- Two consecutive reverse gaps forget the initial leading length,
    even when the first transitions from B to the absorbing marked form. -/
theorem reverse_two_forgets (p : PosPhase) (a b g h : Nat) :
    (reversePlan (reversePlan p a g).phase (reversePlan p a g).first h).first =
    (reversePlan (reversePlan p b g).phase (reversePlan p b g).first h).first := by
  rw [reversePlan_phase,reversePlan_phase]
  cases p with
  | a => rw [reversePlan_head_A a b g]
  | b => exact reversePlan_head_marked _ _ _
  | marked => exact reversePlan_head_marked _ _ _
  | c =>
    by_cases he : g%2=0
    · rw [reversePlan_head_C_even a b g he]
    · simp only [reversePhase,if_neg he]
      exact reversePlan_head_A _ _ _

def compiledPhase (p : PosPhase) : List Nat → PosPhase
  | [] => p
  | g::gs => reversePhase (compiledPhase p gs) g

theorem compileReverse_phase (p : PosPhase) (a : Nat) (gs : List Nat) :
    (compileReverse p a gs).phase=compiledPhase p gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [compileReverse,ReversePlan.comp,reversePlan_phase,ih,compiledPhase]

theorem compileReverse_head_two (p : PosPhase) (a b : Nat) (gs : List Nat)
    (hlen : 2≤gs.length) :
    (compileReverse p a gs).first=(compileReverse p b gs).first := by
  induction gs with
  | nil => simp at hlen
  | cons g gs ih =>
    cases gs with
    | nil => simp at hlen
    | cons h hs =>
      by_cases hh : 2≤(h::hs).length
      · simp only [compileReverse,ReversePlan.comp]
        change (reversePlan (compileReverse p a (h::hs)).phase
          (compileReverse p a (h::hs)).first g).first =
          (reversePlan (compileReverse p b (h::hs)).phase
          (compileReverse p b (h::hs)).first g).first
        rw [ih hh,compileReverse_phase,compileReverse_phase]
      · have hz : hs=[] := by cases hs <;> simp_all
        subst hs
        exact reverse_two_forgets p a b h g

theorem compiledPhase_append (p : PosPhase) (gs hs : List Nat) :
    compiledPhase p (gs++hs)=compiledPhase (compiledPhase p hs) gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append,compiledPhase,ih]

theorem compiledPhase_ac (p : PosPhase) (gs : List Nat) (hp : p=.a ∨ p=.c) :
    compiledPhase p gs = .a ∨ compiledPhase p gs = .c := by
  induction gs with
  | nil => exact hp
  | cons g gs ih =>
    rcases ih with h|h <;> rw [compiledPhase,h] <;> simp [reversePhase] <;> omega

theorem reversePhase_swap (p : PosPhase) (g : Nat) (hp : p=.a ∨ p=.c) :
    reversePhase (if p=.a then .c else .a) g =
      (if reversePhase p g=.a then .c else .a) := by
  rcases hp with rfl|rfl <;> by_cases he : g%2=0 <;> simp [reversePhase,he]

theorem compiledPhase_swap (p : PosPhase) (gs : List Nat) (hp : p=.a ∨ p=.c) :
    compiledPhase (if p=.a then .c else .a) gs =
      (if compiledPhase p gs=.a then .c else .a) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [compiledPhase,compiledPhase,ih,reversePhase_swap _ _ (compiledPhase_ac p gs hp)]

theorem compiledPhase_doubled (p : PosPhase) (gs : List Nat)
    (hp : p=.a ∨ p=.c) : compiledPhase p (gs++gs)=p := by
  rw [compiledPhase_append]
  rcases compiledPhase_ac p gs hp with h|h
  · rcases hp with rfl|rfl
    · rw [h]; exact h
    · have h' := compiledPhase_swap .c gs (Or.inr rfl)
      simpa [h] using h'
  · rcases hp with rfl|rfl
    · have h' := compiledPhase_swap .a gs (Or.inl rfl)
      simpa [h] using h'
    · rw [h]; exact h

theorem revCodes_append (gs hs : List Nat) :
    revCodes (gs++hs)=revCodes hs++revCodes gs := by
  induction gs with
  | nil => simp [revCodes]
  | cons g gs ih => simp only [List.cons_append,revCodes,ih,List.append_assoc]

theorem revCodes_repeat (gs : List Nat) (k : Nat) :
    revCodes (repeatInterior gs k)=repeatInput (revCodes gs) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [repeatInterior,revCodes_append,ih,repeatInput]

theorem ReversePlan.repeat (v : Variant) (p : ReversePlan) (W : List Bool)
    (hp : p.realizes v p.phase p.first W) (k : Nat) (gs : List Nat) (b : Nat) :
    ScanN v p.phase.q (p.phase.word p.first gs (b+k*p.need))
      (repeatInput W k)
      (k*(p.coeff*sepCost gs b+p.bias) +
        p.coeff*(4*p.need+gapWeight p.inserted)*periodTri k)
      p.phase.q (p.phase.word p.first (repeatInterior p.inserted k++gs) b) := by
  induction k generalizing b with
  | zero => intro R; simp [periodTri,repeatInput,repeatInterior,iter]
  | succ k ih =>
    have h1 := ih (b+p.need)
    have h2 := hp (repeatInterior p.inserted k++gs) b
    have h := ScanN.cat v h1 h2
    rw [sepCost_shift,sepCost_append,gapWeight_repeat] at h
    rw [show b+p.need+k*p.need=b+(k+1)*p.need by rw [Nat.add_mul,Nat.one_mul]; omega] at h
    change ScanN v p.phase.q (p.phase.word p.first gs (b+(k+1)*p.need))
      (repeatInput W k++W)
      ((k+1)*(p.coeff*sepCost gs b+p.bias)+
        p.coeff*(4*p.need+gapWeight p.inserted)*(periodTri k+k))
      p.phase.q (p.phase.word p.first ((p.inserted++repeatInterior p.inserted k)++gs) b)
    rw [List.append_assoc]
    rw [show k*(p.coeff*(sepCost gs b+4*p.need)+p.bias)+
      p.coeff*(4*p.need+gapWeight p.inserted)*periodTri k+
      (p.coeff*(k*gapWeight p.inserted+sepCost gs b)+p.bias)=
      (k+1)*(p.coeff*sepCost gs b+p.bias)+
      p.coeff*(4*p.need+gapWeight p.inserted)*(periodTri k+k) by
        simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
        ac_rfl] at h
    exact h

/-- Arbitrary repeat count, without expanding the repeated positive gap list. -/
theorem reverseRepeat_audit (v : Variant) (p : PosPhase) (a : Nat) (pre : List Nat)
    (ha : 2≤a) (hp : (compileReverse p a pre).phase=p)
    (hh : (compileReverse p a pre).first=a) (k : Nat) (gs : List Nat) (b : Nat) :
    let plan := compileReverse p a pre
    ScanN v p.q (p.word a gs (b+k*plan.need))
      (revCodes (repeatInterior pre k))
      (k*(plan.coeff*sepCost gs b+plan.bias)+
        plan.coeff*(4*plan.need+gapWeight plan.inserted)*periodTri k)
      p.q (p.word a (repeatInterior plan.inserted k++gs) b) := by
  dsimp only
  have hc := compileReverse_audit v p a pre ha
  have h' : (compileReverse p a pre).realizes v (compileReverse p a pre).phase
      (compileReverse p a pre).first (revCodes pre) := by
    rwa [hp,hh]
  have hr := ReversePlan.repeat v _ _ h' k gs b
  rw [hp,hh,←revCodes_repeat] at hr
  exact hr

/-- Every nonempty doubled motif starting in A or C becomes stable after
    a single warm-up. No empirical stabilization assumption is needed. -/
theorem reverse_doubled_stable_audit (p : PosPhase) (a : Nat) (pre : List Nat)
    (hpre : pre≠[]) (hp : p=.a ∨ p=.c) :
    let w := pre++pre
    let f := (compileReverse p a w).first
    (compileReverse p a w).phase=p ∧
    (compileReverse p f w).phase=p ∧ (compileReverse p f w).first=f := by
  dsimp only
  have hlen : 2≤(pre++pre).length := by cases pre <;> simp_all <;> omega
  exact ⟨by rw [compileReverse_phase]; exact compiledPhase_doubled p pre hp,
    by rw [compileReverse_phase]; exact compiledPhase_doubled p pre hp,
    compileReverse_head_two p _ _ _ hlen⟩

#print axioms reverseRepeat_audit
#print axioms reverse_doubled_stable_audit
end BB6.Agent43.PairedGapSweep
