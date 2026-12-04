import GapLift

namespace BB6Coverage.Agent46Gap

/-- The first coordinate counts canonical returns, the second primitive
transitions. Every visited endpoint is odd. Unlike a bare iterate equality,
this relation forbids hidden even returns in a compressed jump. -/
inductive OddTrace (v : Variant) : Nat → List Nat → Nat → List Nat → Prop where
  | nil (G) : OddTrace v 0 G 0 G
  | cons {r G H J c d} (step : canonical v G = .live c H)
      (odd : ∃ x W, H = x::W ∧ 3 ≤ x)
      (tail : OddTrace v r H d J) : OddTrace v (r+1) G (c+d) J

theorem OddTrace.sound {v r G c H} (h : OddTrace v r G c H) :
    iterate v r G = .live c H := by
  induction h with
  | nil => rfl
  | cons hs ho ht ih => rw [iterate_step v _ _ _ _ hs,ih]; rfl

theorem OddTrace.join {v r s G H J c d} (h : OddTrace v r G c H)
    (g : OddTrace v s H d J) : OddTrace v (r+s) G (c+d) J := by
  induction h with
  | nil => simpa using g
  | @cons r G H K c e hs ho ht ih =>
    have ht' := OddTrace.cons hs ho (ih g)
    simpa [Nat.succ_add,Nat.add_assoc] using ht'

theorem OddTrace.one {v G H c} (h : canonical v G = .live c H)
    (ho : ∃ x W, H = x::W ∧ 3 ≤ x) : OddTrace v 1 G c H := by
  simpa using OddTrace.cons h ho (OddTrace.nil H)

theorem odd_threes (n : Nat) (G : List Nat) :
    ∃ x W, threes (n+1) ++ G = x::W ∧ 3 ≤ x := by
  exact ⟨3,threes n++G,by simp,by decide⟩

theorem countdown3_odd (v : Variant) (G : List Nat) (n k : Nat) :
    OddTrace v 3 (threes n ++ 2::0::(threes (k+1) ++ G))
      (30*n+135) (threes (n+3) ++ 2::0::0::(threes k ++ G)) := by
  have h1 := OddTrace.one (step20N v (threes k ++ G) n 2) (odd_threes n _)
  have h2 := OddTrace.one (step20N v (threes k ++ G) (n+1) 1) (odd_threes (n+1) _)
  have h3 := OddTrace.one (step20N v (threes k ++ G) (n+2) 0) (odd_threes (n+2) _)
  have h := h1.join (h2.join h3)
  rw [threes_succ,List.cons_append]
  rw [show n+3=n+2+1 by omega, show 30*n+135=35+10*n+(35+10*(n+1)+(35+10*(n+2))) by omega]
  exact h

/-- All five intermediate canonical endpoints are odd. -/
theorem five_lift_odd (v : Variant) (G H : List Nat) (n k d : Nat)
    (h : canonical v (threes k ++ G) = .live d (3::3::H)) :
    OddTrace v 5 (threes n ++ 2::0::(threes (k+1) ++ G))
      (d+50*n+264) (threes (n+6) ++ 2::0::H) := by
  have h3 := countdown3_odd v G n k
  have h4 := prefix200_odd v (threes k++G) (3::H) d 3 (by decide) h
  have h4' := prefixN_odd v _ (2::1::3::H) (d+24) 3 (n+3) (by decide) h4
  have h4'' : canonical v (threes (n+3) ++ 2::0::0::(threes k ++ G)) =
      .live (d+24+10*(n+3)) (threes (n+4) ++ 2::1::3::H) := by
    rw [show threes (n+4) = threes (n+3) ++ [3] by rw [show n+4=(n+3)+1 by omega,threes_add]; rfl]
    simpa only [List.append_assoc,List.singleton_append] using h4'
  have hh4 := OddTrace.one h4'' (odd_threes (n+3) _)
  have hh5 := OddTrace.one (step21N v H (n+4)) (odd_threes (n+5) _)
  have hh := h3.join (hh4.join hh5)
  rw [show n+6=n+4+2 by omega, show d+50*n+264=30*n+135+(d+24+10*(n+3)+(35+10*(n+4))) by omega]
  exact hh

/-- A natural-credit presentation of the signed borrowing law. The child
runs with its generated leading threes removed, and the parent holds the
available credit. No truncated subtraction is used without its guard.
The counted cost is the child's stripped cost plus ten per available unit. -/
inductive CreditTrace (v : Variant) : Nat → Nat → List Nat → Nat → Nat → List Nat → Prop where
  | nil (m : Nat) (G : List Nat) : CreditTrace v 0 m G 0 m G
  | cons {r m a G H c d m' J}
      (step : canonical v G = .live c (3::(threes a ++ H)))
      (positive : 0 < m) (funded : 2 ≤ m+a)
      (tail : CreditTrace v r (m+a-2) H d m' J) :
      CreditTrace v (r+1) m G (c+10*m+d) m' J

/-- Additional five-step clock per lifted child return, as a natural
recurrence. The base child cost and credit charge are tracked separately. -/
def wrapperFee (n : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => 50*n+254+wrapperFee (n+6) r

theorem CreditTrace.lift {v r m G c m' H} (h : CreditTrace v r m G c m' H) (n : Nat) :
    OddTrace v (5*r) (threes n ++ 2::0::(threes m ++ G))
      (c+wrapperFee n r) (threes (n+6*r) ++ 2::0::(threes m' ++ H)) := by
  induction h generalizing n with
  | nil => simp [wrapperFee]; exact OddTrace.nil _
  | @cons r m a G H c d m' J hs hp hf ht ih =>
    have hm : m = (m-1)+1 := by omega
    have hb : (m-1)+1+a = 2+(m+a-2) := by omega
    have hpre := prefixN_odd v G (threes a ++ H) c 3 (m-1) (by decide) hs
    have hpre' : canonical v (threes (m-1) ++ G) =
        .live (c+10*(m-1)) (3::3::(threes (m+a-2) ++ H)) := by
      have he : threes (m-1) ++ 3::(threes a ++ H) = 3::3::(threes (m+a-2) ++ H) := by
        rw [← List.cons_append, ← threes_succ a, ← List.append_assoc, ← threes_add, show m-1+(a+1)= (m+a-2)+2 by omega]
        rw [show m+a-2+2 = (m+a-2+1)+1 by omega, threes_succ,threes_succ]
        rfl
      rw [he] at hpre
      exact hpre
    have hfive := five_lift_odd v G (threes (m+a-2) ++ H) n (m-1) _ hpre'
    have hall := hfive.join (ih (n+6))
    rw [← hm] at hall
    rw [show 5*(r+1)=5+5*r by omega, show n+6*(r+1)=n+6+6*r by omega, wrapperFee]
    rw [show c+10*m+d+(50*n+254+wrapperFee (n+6) r) = c+10*(m-1)+50*n+264+(d+wrapperFee (n+6) r) by omega]
    exact hall

/-- A child even event can be appended at the terminal credit without
unfolding the preceding five-fold return sequence. -/
theorem CreditTrace.finishEven {v r m G c m' H} (h : CreditTrace v r m G c m' H)
    (hp : 0 < m') (n d : Nat) (J : List Nat)
    (he : canonical v H = .live d (2::0::J)) :
    iterate v (5*r+4) (threes n ++ 2::0::(threes m ++ G)) =
      .live (c+wrapperFee n r+d+10*(m'-1)+40*(n+6*r)+181)
        (2::0::(threes (n+6*r+3) ++ 4::(threes (m'-1)++J))) := by
  have hh := (h.lift n).sound
  have hlast := prefixN_even v H J d (m'-1) he
  have hf := four_lift_even_inner v H (threes (m'-1)++J) (n+6*r) (m'-1) _ hlast
  have hm : m' = (m'-1)+1 := by omega
  rw [← hm] at hf
  rw [iterate_comp v _ _ _ _ _ hh,hf]
  simp [addReturn] <;> omega

theorem CreditTrace.finishHalt {v r m G c m' H} (h : CreditTrace v r m G c m' H)
    (hp : 0 < m') (n d : Nat) (he : canonical v H = .halted d) :
    iterate v (5*r+4) (threes n ++ 2::0::(threes m ++ G)) =
      .halted (c+wrapperFee n r+d+4*(m'-1)+34*(n+6*r)+156) := by
  have hh := (h.lift n).sound
  have hlast := prefixN_halt v H d (m'-1) he
  have hf := four_lift_halt_inner v H (n+6*r) (m'-1) _ hlast
  have hm : m' = (m'-1)+1 := by omega
  rw [← hm] at hf
  rw [iterate_comp v _ _ _ _ _ hh,hf]
  simp [addReturn] <;> omega

theorem OddTrace.prefix {v r G c H} (h : OddTrace v r G c H) (n : Nat) :
    OddTrace v r (threes n ++ G) (c+10*n*r) (threes n ++ H) := by
  induction h with
  | nil => simp; exact OddTrace.nil _
  | @cons r G H J c d hs ho ht ih =>
    obtain ⟨x,W,rfl,hx⟩ := ho
    have hp := prefixN_odd v G W c x n hx hs
    have ho' : ∃ y K, threes n ++ x::W = y::K ∧ 3 ≤ y := by
      cases n with
      | zero => exact ⟨x,W,rfl,hx⟩
      | succ n => exact odd_threes n _
    have h' := OddTrace.cons hp ho' ih
    rw [Nat.mul_succ,show c+d+(10*n*r+10*n) = c+10*n+(d+10*n*r) by omega]
    exact h'

theorem step_ray (v : Variant) : canonical v [2,0] = .live 35 [3,2,0] := by
  simp [canonical,scan,bump,decode,First.val,afterFirst]

def doubleRay (b l : Nat) : List Nat :=
  2::0::(threes b ++ 2::0::(threes l ++ [2,0]))

/-- Five stripped child returns spend nine units of outer credit and two
units of the inner ray counter. This certificate has no bounded run-length
hypothesis. -/
theorem doubleRay_credit (v : Variant) (b l : Nat) :
    CreditTrace v 5 (b+9) (2::0::(threes (l+2)++[2,0]))
      (50*b+10*l+459) b (2::0::(threes l++[2,0])) := by
  let U := threes (l+1)++[2,0]
  have h1 := step20 v U 2
  have h2 := step20 v U 1
  have h3 := step20 v U 0
  have hr := prefixN_odd v [2,0] [2,0] 35 3 (l+1) (by decide) (step_ray v)
  have hr' : canonical v U = .live (35+10*(l+1)) (3::3::(threes l++[2,0])) := by
    have hword : threes (l+1) ++ [3,2,0] = 3::3::(threes l++[2,0]) := by
      change threes (l+1) ++ (threes 1 ++ [2,0]) = _
      rw [← List.append_assoc,← threes_add,show l+1+1=l+2 by omega,threes_succ,threes_succ]
      rfl
    rw [hword] at hr
    exact hr
  have h4 := prefix200_odd v U (3::(threes l++[2,0])) _ 3 (by decide) hr'
  have h5 := step21 v (threes l++[2,0])
  have t5 : CreditTrace v 1 (b+1) (2::1::3::(threes l++[2,0])) (35+10*(b+1)) b (2::0::(threes l++[2,0])) := by
    have tt := CreditTrace.cons (a:=1) h5 (show 0<b+1 by omega) (show 2≤b+1+1 by omega)
      (show CreditTrace v 0 (b+1+1-2) (2::0::(threes l++[2,0])) 0 b (2::0::(threes l++[2,0])) by
        rw [show b+1+1-2=b by omega]; exact CreditTrace.nil b _)
    simpa using tt
  have t4 : CreditTrace v 2 (b+3) (2::0::0::U) (35+10*(l+1)+24+10*(b+3)+(35+10*(b+1))) b (2::0::(threes l++[2,0])) := by
    have ht : CreditTrace v 1 (b+3+0-2) (2::1::3::(threes l++[2,0])) (35+10*(b+1)) b (2::0::(threes l++[2,0])) := by
      rw [show b+3+0-2=b+1 by omega]; exact t5
    exact CreditTrace.cons (a:=0) h4 (by omega) (by omega) ht
  have t3 := CreditTrace.cons (a:=0) h3 (show 0<b+5 by omega) (show 2≤b+5+0 by omega)
    (show CreditTrace v 2 (b+5+0-2) (2::0::0::U) _ b _ by rw [show b+5+0-2=b+3 by omega]; exact t4)
  have t2 := CreditTrace.cons (a:=0) h2 (show 0<b+7 by omega) (show 2≤b+7+0 by omega)
    (show CreditTrace v 3 (b+7+0-2) (2::0::1::U) _ b _ by rw [show b+7+0-2=b+5 by omega]; exact t3)
  have t1 := CreditTrace.cons (a:=0) h1 (show 0<b+9 by omega) (show 2≤b+9+0 by omega)
    (show CreditTrace v 4 (b+9+0-2) (2::0::2::U) _ b _ by rw [show b+9+0-2=b+7 by omega]; exact t2)
  rw [show threes (l+2)++[2,0]=3::U by rw [threes_succ]; rfl]
  rw [show 50*b+10*l+459 = 35+10*(b+9)+(35+10*(b+7)+(35+10*(b+5)+(35+10*(l+1)+24+10*(b+3)+(35+10*(b+1))))) by omega]
  exact t1

theorem doubleRay_block (v : Variant) (n b l : Nat) :
    OddTrace v 25 (threes n++doubleRay (b+9) (l+2))
      (250*n+50*b+10*l+4729) (threes (n+30)++doubleRay b l) := by
  have h := (doubleRay_credit v b l).lift n
  rw [show wrapperFee n 5=250*n+4270 by simp [wrapperFee]; omega] at h
  rw [show 250*n+50*b+10*l+4729=50*b+10*l+459+(250*n+4270) by omega]
  exact h

/-- Counted diagonal countdown for an arbitrary number of blocks. The
quadratic primitive cost is exact, not an asymptotic estimate. -/
theorem doubleRay_blocks (v : Variant) (n b l k : Nat) :
    OddTrace v (25*k) (threes n++doubleRay (9*k+b) (2*k+l))
      (k*(250*n+50*b+10*l+744)+3985*k*k)
      (threes (n+30*k)++doubleRay b l) := by
  induction k generalizing n with
  | zero => simp; exact OddTrace.nil _
  | succ k ih =>
    have h1 := doubleRay_block v n (9*k+b) (2*k+l)
    have h2 := ih (n+30)
    have h := h1.join h2
    rw [show 9*(k+1)+b=9*k+b+9 by omega,show 2*(k+1)+l=2*k+l+2 by omega,
        show 25*(k+1)=25+25*k by omega,show n+30*(k+1)=n+30+30*k by omega]
    have hc : (k+1)*(250*n+50*b+10*l+744)+3985*(k+1)*(k+1) =
        250*n+50*(9*k+b)+10*(2*k+l)+4729+(k*(250*(n+30)+50*b+10*l+744)+3985*k*k) := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] <;> omega
    rw [hc]
    exact h

/-- Concrete residual (1,0) halts after five successful odd returns. -/
theorem doubleRay_residual (v : Variant) :
    OddTrace v 5 (doubleRay 1 0) 303 (threes 7++[1,0]) := by
  have h1 : canonical v [2,0,3,2,0,2,0] = .live 35 [3,2,0,2,2,0,2,0] := by simp [canonical,scan,bump,decode,First.val,afterFirst,threes]
  have h2 : canonical v [3,2,0,2,2,0,2,0] = .live 45 [3,3,2,0,1,2,0,2,0] := by simp [canonical,scan,bump,decode,First.val,afterFirst,threes]
  have h3 : canonical v [3,3,2,0,1,2,0,2,0] = .live 55 [3,3,3,2,0,0,2,0,2,0] := by simp [canonical,scan,bump,decode,First.val,afterFirst,threes]
  have h4 : canonical v [3,3,3,2,0,0,2,0,2,0] = .live 89 [3,3,3,3,2,1,2,0,1,0] := by simp [canonical,scan,bump,decode,First.val,afterFirst,threes]
  have h5 : canonical v [3,3,3,3,2,1,2,0,1,0] = .live 79 [3,3,3,3,3,3,3,1,0] := by simp [canonical,scan,bump,decode,First.val,afterFirst,threes]
  exact OddTrace.cons h1 ⟨3,_,rfl,by decide⟩ (OddTrace.cons h2 ⟨3,_,rfl,by decide⟩
    (OddTrace.cons h3 ⟨3,_,rfl,by decide⟩ (OddTrace.cons h4 ⟨3,_,rfl,by decide⟩
    (OddTrace.cons h5 ⟨3,_,rfl,by decide⟩ (OddTrace.nil _)))))

theorem doubleRay_halt (v : Variant) (n k : Nat) :
    iterate v (25*k+6) (threes n++doubleRay (9*k+1) (2*k)) =
      .halted (3985*k*k+2414*k+250*n*k+54*n+334) := by
  have h1 := doubleRay_blocks v n 1 0 k
  have h2 := (doubleRay_residual v).prefix (n+30*k)
  have h := h1.join h2
  have hh : canonical v (threes (n+30*k)++(threes 7++[1,0])) = .halted (31+4*(n+30*k)) := by
    have h0 : canonical v (threes 7++[1,0]) = .halted 31 := by simp [canonical,scan,bump,decode,First.val,afterFirst,threes]
    exact prefixN_halt v _ 31 _ h0
  have hi := h.sound
  rw [show 2*k+0=2*k by omega] at hi
  rw [show 25*k+6=(25*k+5)+1 by omega,iterate_comp v _ _ _ _ _ hi,iterate,hh]
  simp only [addReturn,ReturnResult.halted.injEq]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_zero,Nat.add_zero,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] <;> omega

#print axioms doubleRay_halt
#print axioms OddTrace.sound
#print axioms five_lift_odd
#print axioms CreditTrace.lift
#print axioms CreditTrace.finishEven
#print axioms CreditTrace.finishHalt
end BB6Coverage.Agent46Gap
