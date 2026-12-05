import H013Context
import H013AReturn

namespace H013Separator
open Mode

/-- Homogeneous oracle calls, with the exact sum of their primitive clocks. -/
inductive NormIter (r : Reply) : Nat → Nat → List Nat → List Nat → Prop where
  | nil (L) : NormIter r 0 0 L L
  | cons {n k c L M N} : OpenRun k ⟨D,L,[]⟩ (r.state M) →
      NormIter r n c M N → NormIter r (n+1) (k+c) L N

theorem NormIter.split {r n m k L M} (h : NormIter r (n+m) k L M) :
    ∃ k1 k2 X, k=k1+k2 ∧ NormIter r n k1 L X ∧ NormIter r m k2 X M := by
  induction n generalizing k L M with
  | zero => exact ⟨0,k,L,by simp,.nil _,by simpa using h⟩
  | succ n ih =>
    rw [Nat.succ_add] at h
    cases h with
    | @cons _ a c _ X _ hx hy =>
      obtain ⟨b,j,Y,he,hb,hj⟩ := ih hy
      exact ⟨a+b,j,Y,by omega,.cons hx hb,hj⟩

theorem NormIter.good_end {r n k L M} (h : NormIter r n k L M) (hi : GoodWord L) :
    GoodWord M := by
  induction h with
  | nil _ => exact hi
  | cons h _ ih =>
    apply ih
    cases r <;> exact (h.sound (inv_D _ hi) []).1.2

theorem NormIter.tail {r n k L M} (h : NormIter r n k L M) :
    TailRun (List.replicate n r) k L M := by
  induction h with
  | nil _ => exact .nil _
  | cons hx _ ih => exact .cons hx ih

theorem NormIter.toF {n k L M} (h : NormIter Reply.f n k L M) : FIter n k L M := by
  induction h with
  | nil _ => exact .nil _
  | cons hx _ ih => exact .cons hx ih

/-- A stable typed marker consumes m calls of type i, emits type o, and
preserves the marker. Only the far tail changes. -/
def TypedMarker (P : List Nat) (i o : Reply) (m h : Nat) : Prop :=
  ∀ {k L M}, NormIter i m k L M → GoodWord L →
    OpenRun (h+k) ⟨D,P++L,[]⟩ (o.state (P++M))

theorem TypedMarker.of_context {P i o m h}
    (hi : GoodWord P)
    (hc : CtxRun h ⟨D,P,[]⟩ (List.replicate m i) (o.state P)) :
    TypedMarker P i o m h := by
  intro k L M ht hL
  have H := hc.sound (inv_D _ hi) ht.tail hL
  cases o <;> simpa [Reply.state,frame] using H

/-- Iterate a stable marker: multiplicative call count, additive clock. -/
theorem TypedMarker.lift {P i o m h} (hp : TypedMarker P i o m h)
    {n k L M} (ht : NormIter i (m*n) k L M) (hi : GoodWord L) :
    NormIter o n (h*n+k) (P++L) (P++M) := by
  induction n generalizing k L M with
  | zero =>
    simp only [Nat.mul_zero] at ht
    cases ht
    simpa using (NormIter.nil (r := o) (P++L))
  | succ n ih =>
    have H : NormIter i (m+m*n) k L M := by
      simpa [Nat.mul_succ,Nat.add_comm] using ht
    obtain ⟨k1,k2,X,hk,h1,h2⟩ := H.split
    have H' := NormIter.cons (hp h1 hi) (ih h2 (h1.good_end hi))
    have he : h*(n+1)+k = (h+k1)+(h*n+k2) := by
      simp only [Nat.mul_succ]; omega
    rw [he]; exact H'

/-- The typed prefix algebra. Multiplication of oracle counts and the
clock correction h+m*j are exact, even for arbitrarily deep markers. -/
theorem TypedMarker.comp {P Q i j o m n h c}
    (hp : TypedMarker P j o m h)
    (hq : TypedMarker Q i j n c) (hg : GoodWord Q) :
    TypedMarker (P++Q) i o (n*m) (h+c*m) := by
  intro k L M ht hi
  have H := hq.lift ht hi
  have H' := hp H (good_append hg hi)
  simpa [List.append_assoc,Nat.add_assoc] using H'

/-- General single-increment range; any farther suffix is untouched. -/
theorem binary_norm_range (r : Nat) (bs : List Bool) (T : List Nat)
    (hT : GoodWord T) (h : bval bs+r < 2^bs.length) :
    ∃ cs k, cs.length=bs.length ∧ bval cs=bval bs+r ∧
      k+10*pop cs=15*r+10*pop bs ∧
      NormIter Reply.c r k (bitsL bs++T) (bitsL cs++T) := by
  induction r generalizing bs with
  | zero => exact ⟨bs,0,rfl,by omega,by omega,.nil _⟩
  | succ r ih =>
    obtain ⟨a,ds,ha⟩ := bump_exists (show bval bs+1 < 2^bs.length by omega)
    have ⟨hl,hv,hp⟩ := bump_spec ha
    have hr : bval ds+r < 2^ds.length := by rw [hl,hv]; omega
    obtain ⟨cs,k,hc,hcv,hcost,hiter⟩ := ih ds hr
    exact ⟨cs,5+10*a+k,by rw [hc,hl],by omega,by omega,
      .cons (bump_open_tail ha T hT) hiter⟩

/-- Stable typed markers yield an actual A-return range with a closed
primitive-step clock, for every width and every untouched farther suffix. -/
theorem A_typed_binary_range {P m h}
    (hp : TypedMarker P Reply.c Reply.f m h) (hg : GoodWord P)
    (a r : Nat) (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (hfit : bval bs+m*baseCount a r < 2^bs.length) :
    ∃ cs k, cs.length=bs.length ∧ bval cs=bval bs+m*baseCount a r ∧
      k+10*pop cs=15*r+21*baseCount a r+h*baseCount a r+
        15*(m*baseCount a r)+10*pop bs ∧
      Path k ⟨A,aWord a (P++(bitsL bs++T)),[]⟩
        ⟨A,aWord (a+r) (P++(bitsL cs++T)),[]⟩ := by
  obtain ⟨cs,k,hl,hv,hk,hi⟩ := binary_norm_range (m*baseCount a r) bs T hT hfit
  have H := hp.lift hi (good_append (bits_good bs) hT)
  refine ⟨cs,15*r+21*baseCount a r+(h*baseCount a r+k),hl,hv,by omega,?_⟩
  exact A_range_of_FIter a r _ H.toF (good_append hg (good_append (bits_good bs) hT))

#print axioms TypedMarker.of_context
#print axioms TypedMarker.comp
#print axioms A_typed_binary_range

def fourthMarker : List Nat := [1,5,1,0,1,4,0,1,0,1,0,1,4,0,1,4,0,1]
def fifthMarker : List Nat := [1,5,1,0,1,4,0,1,0,1,1,4,0,1,4,0,1]

theorem fourth_good : GoodWord fourthMarker := by simp [fourthMarker,GoodWord,allowed]
theorem fifth_good : GoodWord fifthMarker := by simp [fifthMarker,GoodWord,allowed]

theorem fourth_typed : TypedMarker fourthMarker Reply.c Reply.f 16 855 := by
  apply TypedMarker.of_context fourth_good
  exact ctxEval_sound (fuel := 400) (by decide +kernel)

theorem fifth_typed : TypedMarker fifthMarker Reply.c Reply.f 4 323 := by
  apply TypedMarker.of_context fifth_good
  exact ctxEval_sound (fuel := 150) (by decide +kernel)

private theorem foursGood (n : Nat) : GoodWord (List.replicate n 4) := by
  intro d hd
  have he := List.eq_of_mem_replicate hd
  subst d
  simp [allowed]

/-- At the even maximum the fourth marker sees C,E,C,C,C,C.
It creates a larger binary word under the fifth marker, at value 8.
The cost and the width are both universal, not sampled. -/
theorem fourth_overflow (n : Nat) :
    OpenRun (591+10*n)
      ⟨D,fourthMarker++4::pairs 0 0 (n+2),[]⟩
      ⟨F,fifthMarker++[4,4,4,0,0]++List.replicate n 4,[]⟩ := by
  have hctx : CtxRun 501 ⟨D,fourthMarker,[]⟩
      [Reply.c,Reply.e,Reply.c,Reply.c,Reply.c,Reply.c]
      ⟨F,fifthMarker++[4],[]⟩ :=
    ctxEval_sound (fuel := 250) (by decide +kernel)
  have h1 : OpenRun 5 ⟨D,4::pairs 0 0 (n+2),[]⟩
      ⟨C,pairs 0 0 (n+3),[]⟩ := by
    simpa [pairs] using binary_carry 0 (pairs 0 0 (n+2))
      (by simpa using good_pairs_zero (n+2) [] (by simp [GoodWord]))
  have h2 := binary_overflow (n+3)
  have h3 : OpenRun 5 ⟨D,List.replicate (n+3) 4,[]⟩
      ⟨C,0::0::List.replicate (n+2) 4,[]⟩ := by
    simpa [pairs,List.replicate_succ] using binary_carry 0
      (List.replicate (n+2) 4) (foursGood (n+2))
  have h4 : OpenRun 15 ⟨D,0::0::List.replicate (n+2) 4,[]⟩
      ⟨C,4::0::0::List.replicate (n+1) 4,[]⟩ := by
    simpa [pairs,List.replicate_succ] using binary_carry 1
      (List.replicate (n+1) 4) (foursGood (n+1))
  have h5 : OpenRun 5 ⟨D,4::0::0::List.replicate (n+1) 4,[]⟩
      ⟨C,0::0::0::0::List.replicate (n+1) 4,[]⟩ := by
    apply binary_carry 0
    exact good_append (L := [0,0]) (by simp [GoodWord,allowed]) (foursGood (n+1))
  have h6 : OpenRun 25 ⟨D,0::0::0::0::List.replicate (n+1) 4,[]⟩
      ⟨C,4::4::0::0::List.replicate n 4,[]⟩ := by
    simpa [pairs,List.replicate_succ] using binary_carry 2 (List.replicate n 4) (foursGood n)
  have ht : TailRun [Reply.c,Reply.e,Reply.c,Reply.c,Reply.c,Reply.c]
      (5+((5+10*(n+3))+(5+(15+(5+(25+0))))))
      (4::pairs 0 0 (n+2)) (4::4::0::0::List.replicate n 4) :=
    .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 (.nil _))))))
  have hg : GoodWord (4::pairs 0 0 (n+2)) := by
    apply good_append (L := [4]) (T := pairs 0 0 (n+2)) (by simp [GoodWord,allowed])
    simpa using good_pairs_zero (n+2) [] (by simp [GoodWord])
  have H := hctx.sound (inv_D _ fourth_good) ht hg
  rw [show 501+(5+((5+10*(n+3))+(5+(15+(5+(25+0))))))=591+10*n by omega] at H
  simpa [frame,List.append_assoc] using H

theorem FIter.append {n m k c L M N}
    (h : FIter n k L M) (g : FIter m c M N) :
    FIter (n+m) (k+c) L N := by
  induction h with
  | nil _ => simpa using g
  | @cons r a b L X M hx hy ih =>
    rw [Nat.succ_add,Nat.add_assoc]
    exact .cons hx (ih g)

private theorem bval_injective_length {bs cs : List Bool}
    (hl : bs.length=cs.length) (hv : bval bs=bval cs) : bs=cs := by
  induction bs generalizing cs with
  | nil => cases cs <;> simp_all
  | cons b bs ih =>
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      cases b <;> cases c <;> simp [bval] at hv ⊢
      all_goals first | omega | exact ih hl (by omega)

private theorem bval_ones (n : Nat) : bval (List.replicate n true)+1=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ,bval,Nat.pow_succ]
    omega

private theorem bval_zeros (n : Nat) : bval (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,bval,ih]

private theorem pop_ones (n : Nat) : pop (List.replicate n true)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,pop,ih,Nat.add_comm]

private theorem pop_zeros (n : Nat) : pop (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,pop,ih]

private theorem bits_ones (n : Nat) : bitsL (List.replicate n true)=pairs 0 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,bitsL,pairs,ih]

private theorem bits_zeros (n : Nat) : bitsL (List.replicate n false)=List.replicate n 4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,bitsL,ih]

def fourthMax (n : Nat) : List Bool := false::List.replicate (n+2) true
def fifthSeed (n : Nat) : List Bool := false::false::false::true::List.replicate n false

/-- Full actual A-to-A pair crossing the fourth-marker overflow.
The even maximum is reached after j stable calls; the exceptional call
expands the width and all t subsequent calls run under the fifth marker.
The hypotheses are only arithmetic on the binary values and call count. -/
theorem A_fourth_overflow (a n j t : Nat) (bs : List Bool)
    (hlen : bs.length=n+3)
    (hmax : bval bs+16*j+2=2^(n+3))
    (hcount : j+1+t=2^a)
    (hfit : 8+4*t<2^(n+4)) :
    ∃ cs K, cs.length=n+4 ∧ bval cs=8+4*t ∧
      K+10*pop cs=15+21*2^a+1095*j+383*t+581+10*pop bs ∧
      Path K ⟨A,aWord a (fourthMarker++bitsL bs),[]⟩
        ⟨A,aWord (a+1) (fifthMarker++bitsL cs),[]⟩ := by
  have h0 : GoodWord ([] : List Nat) := by simp [GoodWord]
  obtain ⟨ds,k1,hl1,hv1,hk1,hi1⟩ := binary_norm_range (16*j) bs [] h0
    (by rw [hlen]; omega)
  simp only [List.append_nil] at hi1
  have hvmax : bval (fourthMax n)+2=2^(n+3) := by
    have H := bval_ones (n+2)
    simp only [fourthMax,bval,Bool.toNat_false,Nat.zero_add]
    rw [show n+3=n+2+1 by omega,Nat.pow_succ]
    omega
  have hds : ds=fourthMax n := bval_injective_length
    (by simp [fourthMax,hl1,hlen]) (by omega)
  subst ds
  have hpre := fourth_typed.lift hi1 (bits_good bs)
  have hpre' : FIter j (855*j+k1) (fourthMarker++bitsL bs)
      (fourthMarker++bitsL (fourthMax n)) := hpre.toF
  have hvseed : bval (fifthSeed n)=8 := by simp [fifthSeed,bval,bval_zeros]
  have hlseed : (fifthSeed n).length=n+4 := by simp [fifthSeed]
  obtain ⟨cs,k2,hl2,hv2,hk2,hi2⟩ := binary_norm_range (4*t) (fifthSeed n) [] h0
    (by rw [hvseed,hlseed]; exact hfit)
  simp only [List.append_nil] at hi2
  have hpost := (fifth_typed.lift hi2 (bits_good (fifthSeed n))).toF
  have hmid : OpenRun (591+10*n) ⟨D,fourthMarker++bitsL (fourthMax n),[]⟩
      ⟨F,fifthMarker++bitsL (fifthSeed n),[]⟩ := by
    simpa [fourthMax,fifthSeed,bitsL,bits_ones,bits_zeros,List.append_assoc] using fourth_overflow n
  have hall := hpre'.append (FIter.cons hmid hpost)
  have hc : j+(t+1)=2^a := by omega
  rw [hc] at hall
  have H := A_pair_of_FIter a _ hall (good_append fourth_good (bits_good bs))
  have hpmax : pop (fourthMax n)=n+2 := by simp [fourthMax,pop,pop_ones]
  have hpseed : pop (fifthSeed n)=1 := by simp [fifthSeed,pop,pop_zeros]
  rw [hpmax] at hk1
  rw [hpseed] at hk2
  refine ⟨cs,_,by omega,by omega,?_,H⟩
  omega

#print axioms fourth_typed
#print axioms fifth_typed
#print axioms fourth_overflow
#print axioms A_fourth_overflow
end H013Separator
