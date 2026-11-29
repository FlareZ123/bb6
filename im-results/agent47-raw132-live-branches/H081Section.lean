import H081Padding

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

structure Section where
  left : List Nat
  gap : Nat
  right : List Nat
  deriving DecidableEq, Repr

def Section.encode (s : Section) : Z0 := sect s.left s.gap s.right

def mkGap (L : List Nat) (g : Nat) (R : List Nat) : Section :=
  ⟨L, if R.isEmpty then 0 else g,R⟩

theorem mkGap_eq (L : List Nat) (g : Nat) (R : List Nat) :
    ZEq (sect L g R) (mkGap L g R).encode := by
  cases R with
  | nil => exact zeq_symm (sect_blank_gap L g)
  | cons n R => exact zeq_refl _

def resetOut (a b : Nat) (L R : List Nat) : Section :=
  let rs := match R with | [] => [3] | n::R => (n+3)::R
  if a=0 then ⟨L,b+2,rs⟩ else ⟨L,b+1,a::rs⟩

theorem reset_out_live (a b : Nat) (L R : List Nat) :
    LiveAt (8+a+b) (sect (a::b::L) 3 R) (resetOut a b L R).encode := by
  cases a with
  | zero =>
    cases R with
    | nil => exact sect_reset_blank_zero b L
    | cons n R => exact sect_reset_zero b n L R
  | succ a =>
    cases R with
    | nil => exact sect_reset_blank (a+1) b L
    | cons n R => exact sect_reset_pos (a+1) b n L R

def sweep1 (a : Nat) (L : List Nat) (n : Nat) (R : List Nat) : Option (Nat × Section) :=
  if n=0 then none
  else if n%2=0 then
    let k := n/2-1
    some (6*k+5,mkGap (0::0::(List.replicate k 1 ++ (a+1)::L)) 1 R)
  else
    let k := n/2
    match R with
    | [] => some (6*k+4,⟨1::0::(List.replicate k 1 ++ (a+1)::L),0,[]⟩)
    | 0::_ => none
    | (m+1)::R => some (6*k+6+5*m,mkGap (m::(List.replicate k 1 ++ (a+1)::L)) 3 R)

theorem sweep1_live (a : Nat) (L : List Nat) (n : Nat) (R : List Nat)
    {t : Nat} {s : Section} (h : sweep1 a L n R=some (t,s)) :
    0<t ∧ LiveAt t (sect (a::L) 1 (n::R)) s.encode := by
  unfold sweep1 at h
  split at h
  · contradiction
  · rename_i hn
    split at h
    · rename_i he
      have eq : n=2*(n/2-1)+2 := by omega
      obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj h)
      subst t; subst s
      constructor
      · omega
      · have hh := sect_gap1_even (n/2-1) a L R
        apply live_adjust _ (mkGap_eq _ _ _) hh
        rw [← eq]; exact zeq_refl _
    · rename_i ho
      have eq : n=2*(n/2)+1 := by omega
      split at h
      · obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj h)
        subst t; subst s
        constructor
        · omega
        · have hh := sect_gap1_odd_end (n/2) a L
          apply live_adjust _ (zeq_refl _) hh
          rw [← eq]; exact zeq_refl _
      · contradiction
      · rename_i m R'
        obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj h)
        subst t; subst s
        constructor
        · omega
        · have hh := sect_gap1_odd_inner (n/2) m a L R'
          apply live_adjust _ (mkGap_eq _ _ _) hh
          rw [← eq]; exact zeq_refl _

def wholeStep (s : Section) : Option (Nat × Section) :=
  let a := s.left.headD 0
  let L := s.left.tail
  let b := L.headD 0
  match s.gap,s.right with
  | 0,[] | 3,_ => some (8+a+b,resetOut a b L.tail s.right)
  | 1,n::R => sweep1 a L n R
  | 2,n::R => if n=0 then none else some (5*n,mkGap ((a+n)::L) 3 R)
  | _,_ => none

theorem wholeStep_live (s : Section) {t : Nat} {s' : Section}
    (h : wholeStep s=some (t,s')) : 0<t ∧ LiveAt t s.encode s'.encode := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at h
  simp only at h
  split at h
  · obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj h)
    subst t; subst s'
    constructor
    · omega
    · have hh := reset_out_live (L.headD 0) (L.tail.headD 0) L.tail.tail []
      apply live_adjust _ (zeq_refl _) hh
      exact zeq_trans (zeq_symm (left_front2 L [] 3)) (zeq_symm (sect_blank_gap L 3))
  · obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj h)
    subst t; subst s'
    constructor
    · omega
    · have hh := reset_out_live (L.headD 0) (L.tail.headD 0) L.tail.tail R
      exact live_adjust (zeq_symm (left_front2 L R 3)) (zeq_refl _) hh
  · rename_i n R'
    obtain ⟨ht,hh⟩ := sweep1_live (L.headD 0) L.tail n R' h
    exact ⟨ht,live_adjust (zeq_symm (left_front L (n::R') 1)) (zeq_refl _) hh⟩
  · rename_i n R'
    split at h
    · contradiction
    · rename_i hn
      obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj h)
      subst t; subst s'
      constructor
      · omega
      · have hh := sect_gap2 (L.headD 0) n L.tail R'
        exact live_adjust (zeq_symm (left_front L (n::R') 2)) (mkGap_eq _ _ _) hh
  · contradiction

/-- Invariant of the right run stack: positive first run, every deeper run
    at least three, and bottom run divisible by three. -/
inductive RightGood : List Nat → Prop where
  | nil : RightGood []
  | one (n : Nat) (hp : 0<n) (hm : n%3=0) : RightGood [n]
  | cons (a b : Nat) (R : List Nat) (ha : 0<a) (hb : 3≤b)
      (h : RightGood (b::R)) : RightGood (a::b::R)

theorem rightGood_tail {a : Nat} {R : List Nat} (h : RightGood (a::R)) : RightGood R := by
  cases h with
  | one => exact .nil
  | cons _ _ _ _ _ h => exact h

theorem rightGood_head {a : Nat} {R : List Nat} (h : RightGood (a::R)) : 0<a := by
  cases h <;> assumption

theorem rightGood_boost {n : Nat} {R : List Nat} (h : RightGood (n::R)) : RightGood ((n+3)::R) := by
  cases h with
  | one n hp hm => exact .one _ (by omega) (by omega)
  | cons a b R ha hb h => exact .cons _ _ _ (by omega) hb h

theorem rightGood_reset (a b : Nat) (L R : List Nat) (h : RightGood R) :
    RightGood (resetOut a b L R).right := by
  cases R with
  | nil =>
    by_cases ha : a=0
    · simp only [resetOut,ha,if_true]; exact .one 3 (by decide) (by decide)
    · simp only [resetOut,ha,if_false]; exact .cons a 3 [] (by omega) (by decide) (.one 3 (by decide) (by decide))
  | cons n R =>
    by_cases ha : a=0
    · simp only [resetOut,ha,if_true]; exact rightGood_boost h
    · simp only [resetOut,ha,if_false]; exact .cons a (n+3) R (by omega) (by omega) (rightGood_boost h)

theorem rightGood_sweep1 {a n : Nat} {L R : List Nat} {t : Nat} {s : Section}
    (h : RightGood (n::R)) (he : sweep1 a L n R=some (t,s)) : RightGood s.right := by
  unfold sweep1 at he
  split at he
  · contradiction
  · split at he
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s; exact rightGood_tail h
    · split at he
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s; exact .nil
      · contradiction
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s; exact rightGood_tail (rightGood_tail h)

theorem rightGood_wholeStep {s s' : Section} {t : Nat}
    (h : RightGood s.right) (he : wholeStep s=some (t,s')) : RightGood s'.right := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact rightGood_reset _ _ _ _ .nil
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact rightGood_reset _ _ _ _ h
  · exact rightGood_sweep1 h he
  · split at he
    · contradiction
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'; exact rightGood_tail h
  · contradiction

/-- Compose a reset and a phase-two sweep without materializing the
    intermediate run stack. -/
theorem sect_reset_pair (a c n : Nat) (L R : List Nat) :
    LiveAt (9+6*a) (sect (a::1::c::L) 3 (n::R))
      (sect ((a+c)::L) 3 ((n+3)::R)) := by
  have h := live_join (sect_reset_pos a 1 n (c::L) R) (sect_gap2 c a L ((n+3)::R))
  have hc : 8+a+1+5*a=9+6*a := by omega
  rw [hc, Nat.add_comm c a] at h
  exact h

def pairCost (a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (9+6*a) + pairCost (a+1) k

theorem sect_reset_pairs (a k n : Nat) (L R : List Nat) :
    LiveAt (pairCost a k) (sect (a::(List.replicate (2*k) 1 ++ L)) 3 (n::R))
      (sect ((a+k)::L) 3 ((n+3*k)::R)) := by
  induction k generalizing a n with
  | zero => simp only [pairCost,Nat.mul_zero,List.replicate_zero,List.nil_append,Nat.add_zero]; exact live_exact rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega, List.replicate_succ,List.replicate_succ]
    simp only [List.cons_append]
    have h := live_join (sect_reset_pair a 1 n (List.replicate (2*k) 1 ++ L) R) (ih (a+1) (n+3))
    rw [show a+1+k=a+(k+1) by omega,show n+3+3*k=n+3*(k+1) by omega] at h
    exact h

theorem pairCost_closed (a k : Nat) : pairCost a k = 6*(a*k)+3*(k*k)+6*k := by
  induction k generalizing a with
  | zero => simp [pairCost]
  | succ k ih =>
    simp only [pairCost,ih,Nat.mul_succ,Nat.succ_mul,Nat.add_mul,Nat.mul_add,Nat.one_mul]
    omega

def initialSection : Section := ⟨[1],0,[]⟩

/-- If the remaining section invariant is closed and total, every ordinary
    execution length has a live prefix. No finite search can replace closure. -/
theorem unbounded_run0 (I : Section → Prop) (hi : I initialSection)
    (hc : ∀ s, I s → ∃ t s', wholeStep s=some (t,s') ∧ I s') (k : Nat) :
    ∃ t, k≤t ∧ ∃ s, I s ∧ LiveAt t ⟨0,[],[]⟩ s.encode := by
  induction k with
  | zero => exact ⟨1,by omega,initialSection,hi,sect_entry⟩
  | succ k ih =>
    obtain ⟨t,ht,s,hs,hl⟩ := ih
    obtain ⟨d,s',he,hs'⟩ := hc s hs
    obtain ⟨hp,hm⟩ := wholeStep_live s he
    exact ⟨t+d,by omega,s',hs',live_join hl hm⟩

#print axioms wholeStep_live
#print axioms rightGood_wholeStep
#print axioms sect_reset_pairs
#print axioms pairCost_closed
#print axioms unbounded_run0
end BB6Coverage.Agent47H081
