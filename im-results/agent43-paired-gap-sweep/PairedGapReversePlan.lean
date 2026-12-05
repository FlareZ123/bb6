import PairedGapAffine
import PairedGapShortPair
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- Counted two-X drift, keeping the complete middle gap list. -/
theorem nscan_XX (v : Variant) (s : Bool) (a : Nat) (gs : List Nat) (b : Nat) :
    ScanN v (periodicState s) (gapWord a gs (b+2)) (xs 2)
      (8*a+(if s then 34 else 26)+2*sepCost gs b)
      (periodicState s) (gapWord (a+6) gs b) := by
  cases s with
  | true =>
    have h := ScanN.cat v (nscan_X_A v a gs (b+2)) (nscan_X_B v (a+1) gs b)
    rw [show 4+(8*(a+1)+22+2*sepCost gs b)=8*a+34+2*sepCost gs b by omega,
      show a+1+5=a+6 by omega] at h
    exact h
  | false =>
    have h := ScanN.cat v (nscan_X_B v a gs b) (nscan_X_A v (a+5) gs b)
    rw [show 8*a+22+2*sepCost gs b+4=8*a+26+2*sepCost gs b by omega,
      show a+5+1=a+6 by omega] at h
    exact h

theorem nscan_X_even (v : Variant) (s : Bool) (a : Nat) (gs : List Nat) (b k : Nat) :
    ScanN v (periodicState s) (gapWord a gs (b+2*k)) (xs (2*k))
      (k*(8*a+(if s then 34 else 26)+2*sepCost gs b)+64*periodTri k)
      (periodicState s) (gapWord (a+6*k) gs b) := by
  induction k generalizing b with
  | zero => intro R; simp [xs,periodTri,iter]
  | succ k ih =>
    have h := ScanN.cat v (ih (b+2)) (nscan_XX v s (a+6*k) gs b)
    rw [xs_add,sepCost_shift gs b 2] at h
    rw [show b+2+2*k=b+2*(k+1) by omega,
      show 2*k+2=2*(k+1) by omega,
      show a+6*k+6=a+6*(k+1) by omega] at h
    rw [show k*(8*a+(if s then 34 else 26)+2*(sepCost gs b+4*2))+64*periodTri k+
      (8*(a+6*k)+(if s then 34 else 26)+2*sepCost gs b)=
      (k+1)*(8*a+(if s then 34 else 26)+2*sepCost gs b)+64*periodTri (k+1) by
        rw [show 8*a+(if s then 34 else 26)+2*(sepCost gs b+4*2)=
          (8*a+(if s then 34 else 26)+2*sepCost gs b)+16 by omega,
          Nat.mul_add,Nat.add_mul,Nat.one_mul]
        simp only [periodTri,Nat.mul_add]
        rw [Nat.mul_comm k 16]
        omega] at h
    exact h

theorem nscan_001_A (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ScanN v A (gapWord (a+2) gs (b+2)) finish
      (2*sepCost gs b+(8*a+63)) A (gapWord 5 (a::gs) b) := by
  have h1 := nscan_A0 v (gapWord (a+2) gs (b+2))
  change ScanN v A (gapWord (a+2) gs (b+2)) [false] 1 B
    (gapWord 0 (a::gs) (b+2)) at h1
  have h := ScanN.cat v (ScanN.cat v h1 (nscan_B0 v 0 (a::gs) (b+1)))
    (nscan_C1 v 3 (a::gs) b)
  simp only [sepCost,sepCost_shift gs b 1] at h
  rw [show 1+(4*(0+1)+(20+4*a+(sepCost gs b+4*1)))+
      (4*3+(20+4*a+sepCost gs b)+2)=2*sepCost gs b+(8*a+63) by omega] at h
  exact h

theorem nscan_001_B (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ScanN v B (gapWord a gs (b+1)) finish
      (sepCost gs b+(4*a+6)) C (sepWord (a+4) gs b) := by
  have h := ScanN.cat v (ScanN.cat v (nscan_B0 v a gs b)
    (nscan_C0 v (sepWord (a+3) gs b))) (nscan_A1 v (gapWord (a+3) gs b))
  rw [show 4*(a+1)+sepCost gs b+1+1=sepCost gs b+(4*a+6) by omega] at h
  exact h

theorem nscan_001_C (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ScanN v C (sepWord a gs b) finish 5 B (gapWord (a+1) gs b) := by
  intro R
  rfl

theorem nscan_0011_A (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ScanN v A (gapWord (a+2) gs (b+2)) [false,false,true,true]
      (2*sepCost gs b+(8*a+64)) C (sepWord 6 (a::gs) b) := by
  have h := ScanN.cat v (nscan_001_A v a gs b) (nscan_A1 v (gapWord 5 (a::gs) b))
  rw [show 2*sepCost gs b+(8*a+63)+1=2*sepCost gs b+(8*a+64) by omega] at h
  exact h

theorem nscan_0011_B (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ScanN v B (gapWord a gs (b+2)) [false,false,true,true]
      (2*sepCost gs b+(8*a+28)) A (gapWord (a+6) gs b) := by
  have h := ScanN.cat v (nscan_001_B v a gs (b+1)) (nscan_C1 v (a+4) gs b)
  rw [sepCost_shift gs b 1] at h
  rw [show sepCost gs b+4*1+(4*a+6)+(4*(a+4)+sepCost gs b+2)=
    2*sepCost gs b+(8*a+28) by omega,show a+4+2=a+6 by omega] at h
  exact h

theorem nscan_0011_C (v : Variant) (U : List Bool) :
    ScanN v C U [false,false,true,true] 8 B (mark++U) := by intro R; rfl

theorem nscan_00011_A (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ScanN v A (gapWord (a+2) gs (b+2)) (revCode 0)
      (2*sepCost gs b+(8*a+69)) A (gapWord 6 (a::gs) b) := by
  have h1 := nscan_A0 v (gapWord (a+2) gs (b+2))
  change ScanN v A (gapWord (a+2) gs (b+2)) [false] 1 B
    (gapWord 0 (a::gs) (b+2)) at h1
  have h2 := nscan_B0 v 0 (a::gs) (b+1)
  have h3 := nscan_C0 v (sepWord 3 (a::gs) (b+1))
  have h4 := nscan_A1 v (gapWord 3 (a::gs) (b+1))
  have h5 := nscan_C1 v 4 (a::gs) b
  have h := ScanN.cat v (ScanN.cat v (ScanN.cat v (ScanN.cat v h1 h2) h3) h4) h5
  simp only [sepCost,sepCost_shift gs b 1] at h
  rw [show 1+(4*(0+1)+(20+4*a+(sepCost gs b+4*1)))+1+1+
    (4*4+(20+4*a+sepCost gs b)+2)=2*sepCost gs b+(8*a+69) by omega] at h
  exact h

theorem nscan_00011_C (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ScanN v C (sepWord (a+2) gs (b+2)) (revCode 0)
      (2*sepCost gs b+(8*a+65)) C (sepWord 6 (a::gs) b) := by
  have h := ScanN.cat v (nscan_C0 v (sepWord (a+2) gs (b+2))) (nscan_0011_A v a gs b)
  rw [show 1+(2*sepCost gs b+(8*a+64))=2*sepCost gs b+(8*a+65) by omega] at h
  exact h

theorem nscan_00011_B (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ScanN v B (gapWord a gs (b+1)) (revCode 0)
      (sepCost gs b+(4*a+12)) B (mark++sepWord (a+3) gs b) := by
  have h := ScanN.cat v (nscan_B0 v a gs b) (nscan_0011_C v (sepWord (a+3) gs b))
  rw [show 4*(a+1)+sepCost gs b+8=sepCost gs b+(4*a+12) by omega] at h
  exact h

/-- Four reverse-sweep forms. The marked state is absorbing for reverse
    gap codes: it copies every remaining gap without spending reserve. -/
inductive PosPhase where | a | b | c | marked
deriving DecidableEq, Repr

def PosPhase.q : PosPhase → Q
  | .a => A | .b => B | .c => C | .marked => B

def PosPhase.word (p : PosPhase) (a : Nat) (gs : List Nat) (b : Nat) : List Bool :=
  match p with
  | .a | .b => gapWord a gs b
  | .c => sepWord a gs b
  | .marked => mark++sepWord a gs b

structure ReversePlan where
  phase : PosPhase
  first : Nat
  inserted : List Nat
  need : Nat
  coeff : Nat
  bias : Nat
deriving Repr

def ReversePlan.realizes (v : Variant) (p : PosPhase) (a : Nat) (W : List Bool)
    (h : ReversePlan) : Prop :=
  ∀ gs b, ScanN v p.q (p.word a gs (b+h.need)) W
    (h.coeff*sepCost gs b+h.bias) h.phase.q (h.phase.word h.first (h.inserted++gs) b)

def ReversePlan.comp (p q : ReversePlan) : ReversePlan :=
  ⟨q.phase,q.first,q.inserted++p.inserted,p.need+q.need,p.coeff+q.coeff,
    p.bias+q.bias+p.coeff*(4*q.need)+q.coeff*gapWeight p.inserted⟩

def reverseId (p : PosPhase) (a : Nat) : ReversePlan := ⟨p,a,[],0,0,0⟩

theorem reverseId_correct (v : Variant) (p : PosPhase) (a : Nat) :
    (reverseId p a).realizes v p a [] := by
  intro gs b R
  simp [reverseId,iter]

theorem ReversePlan.realizes_comp (v : Variant) {s : PosPhase} {a : Nat}
    {U V : List Bool} {p q : ReversePlan}
    (hp : p.realizes v s a U) (hq : q.realizes v p.phase p.first V) :
    (p.comp q).realizes v s a (U++V) := by
  intro gs b
  have h1 := hp gs (b+q.need)
  have h2 := hq (p.inserted++gs) b
  have h := ScanN.cat v h1 h2
  rw [sepCost_shift,sepCost_append,Nat.add_assoc] at h
  change ScanN v s.q (s.word a gs (b+(p.need+q.need))) (U++V)
    ((p.coeff+q.coeff)*sepCost gs b+
      (p.bias+q.bias+p.coeff*(4*q.need)+q.coeff*gapWeight p.inserted))
    q.phase.q (q.phase.word q.first ((q.inserted++p.inserted)++gs) b)
  rw [show b+(p.need+q.need)=b+(q.need+p.need) by omega,List.append_assoc]
  rw [show p.coeff*(sepCost gs b+4*q.need)+p.bias+
    (q.coeff*(gapWeight p.inserted+sepCost gs b)+q.bias) =
    (p.coeff+q.coeff)*sepCost gs b+
      (p.bias+q.bias+p.coeff*(4*q.need)+q.coeff*gapWeight p.inserted) by
        simp only [Nat.mul_add,Nat.add_mul]
        ac_rfl] at h
  exact h

def altEven (p : PosPhase) (a k : Nat) : ReversePlan :=
  match p with
  | .a => ⟨.a,a+6*k,[],2*k,2*k,k*(8*a+34)+64*periodTri k⟩
  | .b => ⟨.b,a+6*k,[],2*k,2*k,k*(8*a+26)+64*periodTri k⟩
  | .c => ⟨.c,a+2*k,[],0,0,4*k⟩
  | .marked => reverseId p a

def altOne (p : PosPhase) (a : Nat) : ReversePlan :=
  match p with
  | .a => ⟨.b,a+1,[],0,0,4⟩
  | .b => ⟨.a,a+5,[],2,2,8*a+22⟩
  | .c => ⟨.c,a+1,[],0,0,2⟩
  | .marked => reverseId p a

theorem altEven_correct (v : Variant) (p : PosPhase) (a k : Nat) (hp : p≠.marked) :
    (altEven p a k).realizes v p a (xs (2*k)) := by
  intro gs b
  cases p with
  | a =>
    have h := nscan_X_even v true a gs b k
    simpa only [altEven,PosPhase.word,PosPhase.q,periodicState,ite_true,List.nil_append,
      Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm] using h
  | b =>
    have h := nscan_X_even v false a gs b k
    simpa only [altEven,PosPhase.word,PosPhase.q,periodicState,Bool.false_eq_true,ite_false,List.nil_append,
      Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm] using h
  | c =>
    intro R
    have h := rightC_xs v (2*k) (sepWord a gs b) R
    rw [show 2*(2*k)=4*k by omega] at h
    simp only [altEven,PosPhase.q,PosPhase.word,Nat.zero_mul,Nat.zero_add,Nat.add_zero,List.nil_append]
    change run v (4*k) (rc C (sepWord a gs b) (xs (2*k)++R)) =
      some (rc C (sepWord (a+2*k) gs b) R)
    simpa only [sepWord,← List.append_assoc,xs_add,Nat.add_comm] using h
  | marked => exact False.elim (hp rfl)

theorem altOne_correct (v : Variant) (p : PosPhase) (a : Nat) (hp : p≠.marked) :
    (altOne p a).realizes v p a x := by
  intro gs b
  cases p with
  | a => simpa [altOne,PosPhase.q,PosPhase.word] using nscan_X_A v a gs b
  | b => simpa [altOne,PosPhase.q,PosPhase.word,Nat.add_comm] using nscan_X_B v a gs b
  | c =>
    intro R
    simp only [altOne,PosPhase.q,PosPhase.word,Nat.zero_mul,Nat.zero_add,Nat.add_zero,List.nil_append]
    rfl
  | marked => exact False.elim (hp rfl)

def altRun (p : PosPhase) (a n : Nat) : ReversePlan :=
  let h := altEven p a (n/2)
  if n%2=0 then h else h.comp (altOne h.phase h.first)

theorem altEven_phase (p : PosPhase) (a k : Nat) : (altEven p a k).phase=p := by cases p <;> rfl

theorem altRun_correct (v : Variant) (p : PosPhase) (a n : Nat) (hp : p≠.marked) :
    (altRun p a n).realizes v p a (xs n) := by
  unfold altRun
  let h := altEven p a (n/2)
  have he := altEven_correct v p a (n/2) hp
  by_cases hn : n%2=0
  · rw [if_pos hn]
    have heq : xs (2*(n/2)) = xs n := congrArg xs (by omega)
    rw [heq] at he
    exact he
  · rw [if_neg hn]
    have hm : h.phase≠.marked := by rw [show h.phase=p from altEven_phase p a (n/2)]; exact hp
    have hc := ReversePlan.realizes_comp v he (altOne_correct v h.phase h.first hm)
    rw [← show xs 1=x from rfl,xs_add,show 2*(n/2)+1=n by omega] at hc
    exact hc

theorem altRun_good (p : PosPhase) (a n : Nat) (hp : p≠.marked) (ha : 2≤a) :
    (altRun p a n).phase≠.marked ∧ 2≤(altRun p a n).first := by
  cases p <;> simp [altRun,altEven,altOne,ReversePlan.comp,reverseId] at *
  all_goals split <;> simp_all <;> omega

def before001 (p : PosPhase) (a : Nat) : ReversePlan :=
  match p with
  | .a => ⟨.a,5,[a-2],2,2,8*(a-2)+63⟩
  | .b => ⟨.c,a+4,[],1,1,4*a+6⟩
  | .c => ⟨.b,a+1,[],0,0,5⟩
  | .marked => reverseId p a

def after0011 (p : PosPhase) (a : Nat) : ReversePlan :=
  match p with
  | .a => ⟨.c,6,[a-2],2,2,8*(a-2)+64⟩
  | .b => ⟨.a,a+6,[],2,2,8*a+28⟩
  | .c => ⟨.marked,a,[],0,0,8⟩
  | .marked => reverseId p a

theorem before001_correct (v : Variant) (p : PosPhase) (a : Nat)
    (hp : p≠.marked) (ha : 2≤a) :
    (before001 p a).realizes v p a finish := by
  intro gs b
  cases p with
  | a =>
    have h := nscan_001_A v (a-2) gs b
    rw [show a-2+2=a by omega] at h
    exact h
  | b => simpa [before001,PosPhase.q,PosPhase.word] using nscan_001_B v a gs b
  | c => simpa [before001,PosPhase.q,PosPhase.word] using nscan_001_C v a gs b
  | marked => exact False.elim (hp rfl)

theorem after0011_correct (v : Variant) (p : PosPhase) (a : Nat)
    (hp : p≠.marked) (ha : 2≤a) :
    (after0011 p a).realizes v p a [false,false,true,true] := by
  intro gs b
  cases p with
  | a =>
    have h := nscan_0011_A v (a-2) gs b
    rw [show a-2+2=a by omega] at h
    exact h
  | b => exact nscan_0011_B v a gs b
  | c => simpa [after0011,PosPhase.q,PosPhase.word] using nscan_0011_C v (sepWord a gs b)
  | marked => exact False.elim (hp rfl)

def copyGap (a g : Nat) : ReversePlan := ⟨.marked,g+2,[a-2],0,0,2*g+15⟩

theorem copyGap_correct (v : Variant) (a g : Nat) (ha : 2≤a) :
    (copyGap a g).realizes v .marked a (revCode g) := by
  intro gs b R
  have h := right_gap v g (sepWord a gs b) R
  simp only [copyGap,PosPhase.word,PosPhase.q,Nat.zero_mul,Nat.zero_add,Nat.add_zero,List.singleton_append]
  change run v (2*g+15) (rc B (mark++sepWord a gs b) (revCode g++R)) =
    some (rc B (mark++sepWord (g+2) ((a-2)::gs) b) R)
  rw [gap_eq] at h
  simp only [sepWord,sepBody,List.cons_append,List.append_assoc,List.nil_append] at h ⊢
  rw [show a-2+2=a by omega]
  exact h

def zeroReverse (p : PosPhase) (a : Nat) : ReversePlan :=
  match p with
  | .a => ⟨.a,6,[a-2],2,2,8*(a-2)+69⟩
  | .b => ⟨.marked,a+3,[],1,1,4*a+12⟩
  | .c => ⟨.c,6,[a-2],2,2,8*(a-2)+65⟩
  | .marked => copyGap a 0

theorem zeroReverse_correct (v : Variant) (p : PosPhase) (a : Nat) (ha : 2≤a) :
    (zeroReverse p a).realizes v p a (revCode 0) := by
  intro gs b
  cases p with
  | a =>
    have h := nscan_00011_A v (a-2) gs b
    rw [show a-2+2=a by omega] at h
    exact h
  | b => simpa [zeroReverse,PosPhase.q,PosPhase.word] using nscan_00011_B v a gs b
  | c =>
    have h := nscan_00011_C v (a-2) gs b
    rw [show a-2+2=a by omega] at h
    exact h
  | marked => exact copyGap_correct v a 0 ha gs b

def reversePlan (p : PosPhase) (a g : Nat) : ReversePlan :=
  if p=.marked then copyGap a g else
  match g with
  | 0 => zeroReverse p a
  | h+1 =>
      let u := before001 p a
      let w := altRun u.phase u.first h
      (u.comp w).comp (after0011 w.phase w.first)

theorem before001_good (p : PosPhase) (a : Nat) (hp : p≠.marked) (ha : 2≤a) :
    (before001 p a).phase≠.marked ∧ 2≤(before001 p a).first := by
  cases p <;> simp [before001,reverseId] at * <;> omega

theorem after0011_good (p : PosPhase) (a : Nat) (ha : 2≤a) :
    2≤(after0011 p a).first := by cases p <;> simp [after0011,reverseId] <;> omega

theorem reversePlan_correct (v : Variant) (p : PosPhase) (a g : Nat) (ha : 2≤a) :
    (reversePlan p a g).realizes v p a (revCode g) := by
  unfold reversePlan
  by_cases hp : p=.marked
  · subst p
    rw [if_pos rfl]
    exact copyGap_correct v a g ha
  · rw [if_neg hp]
    cases g with
    | zero => exact zeroReverse_correct v p a ha
    | succ h =>
      let u := before001 p a
      let w := altRun u.phase u.first h
      have hu := before001_good p a hp ha
      have hw := altRun_good u.phase u.first h hu.1 hu.2
      have h1 := before001_correct v p a hp ha
      have h2 := altRun_correct v u.phase u.first h hu.1
      have h3 := after0011_correct v w.phase w.first hw.1 hw.2
      have ht := ReversePlan.realizes_comp v (ReversePlan.realizes_comp v h1 h2) h3
      simpa only [revCode,List.append_assoc] using ht

theorem reversePlan_good (p : PosPhase) (a g : Nat) (ha : 2≤a) :
    2≤(reversePlan p a g).first := by
  unfold reversePlan
  by_cases hp : p=.marked
  · simp [hp,copyGap]
  · rw [if_neg hp]
    cases g with
    | zero => cases p <;> simp [zeroReverse,copyGap] <;> omega
    | succ h =>
      have hu := before001_good p a hp ha
      have hw := altRun_good (before001 p a).phase (before001 p a).first h hu.1 hu.2
      exact after0011_good _ _ hw.2

def compileReverse (p : PosPhase) (a : Nat) : List Nat → ReversePlan
  | [] => reverseId p a
  | g::gs =>
      let u := compileReverse p a gs
      u.comp (reversePlan u.phase u.first g)

theorem compileReverse_good (p : PosPhase) (a : Nat) (gs : List Nat) (ha : 2≤a) :
    2≤(compileReverse p a gs).first := by
  induction gs with
  | nil => exact ha
  | cons g gs ih => exact reversePlan_good _ _ _ ih

/-- All reverse gap codes, not just X/J wrappers. Exact arbitrary-rank
    output, additive reserve, and affine ordinary-step cost. Once a
    marked B return is reached, the remaining prefix is copied. -/
theorem compileReverse_audit (v : Variant) (p : PosPhase) (a : Nat) (gs : List Nat)
    (ha : 2≤a) : (compileReverse p a gs).realizes v p a (revCodes gs) := by
  induction gs with
  | nil => exact reverseId_correct v p a
  | cons g gs ih =>
    exact ReversePlan.realizes_comp v ih
      (reversePlan_correct v _ _ _ (compileReverse_good p a gs ha))

/-- The counted plan composes with the entire D left sweep and arbitrary
    inner exit; no prefix length bound or simulation replay is needed. -/
theorem reverseD_audit (v : Variant) (pre : List Nat) (W : List Bool)
    (p : PosPhase) (a : Nat) (gs : List Nat) (b n : Nat)
    (ha : 2≤a)
    (h : RightExit v D W n p.q (p.word a gs (b+(compileReverse p a pre).need))) :
    let plan := compileReverse p a pre
    RightExit v D (gaps pre++W)
      (leftCost pre+n+(plan.coeff*sepCost gs b+plan.bias))
      plan.phase.q (plan.phase.word plan.first (plan.inserted++gs) b) := by
  dsimp only
  intro R
  exact chain v (chain v (left_gaps v pre W R) (h (revCodes pre++R)))
    (compileReverse_audit v p a pre ha gs b R)

#print axioms nscan_X_even
#print axioms compileReverse_audit
#print axioms reverseD_audit
end BB6.Agent43.PairedGapSweep
