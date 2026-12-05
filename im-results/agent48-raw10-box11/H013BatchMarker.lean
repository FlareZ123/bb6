import H013TypedMarker
import H013SecondOverflow

namespace H013Separator
open Mode

theorem NormIter.append {r n m k c L M N}
    (h : NormIter r n k L M) (g : NormIter r m c M N) :
    NormIter r (n+m) (k+c) L N := by
  induction h with
  | nil _ => simpa using g
  | @cons a j b L X M hx hy ih =>
    rw [Nat.succ_add,Nat.add_assoc]
    exact .cons hx (ih g)

theorem TailRun.append {rs ts k c L M N}
    (h : TailRun rs k L M) (g : TailRun ts c M N) :
    TailRun (rs++ts) (k+c) L N := by
  induction h with
  | nil _ => simpa using g
  | cons hx _ ih =>
    rw [Nat.add_assoc]
    exact .cons hx (ih g)

/-- A batch may have several output normalizations, including zero-input
phases. It transforms P into Q, and preserves the far-word interface. -/
def BatchMarker (P Q : List Nat) (i o : Reply) (m p h : Nat) : Prop :=
  ∀ {k L M}, NormIter i m k L M → GoodWord L →
    NormIter o p (h+k) (P++L) (Q++M)

theorem BatchMarker.of_context {P Q i o m h}
    (hi : GoodWord P)
    (hc : CtxRun h ⟨D,P,[]⟩ (List.replicate m i) (o.state Q)) :
    BatchMarker P Q i o m 1 h := by
  intro k L M ht hL
  have H := hc.sound (inv_D _ hi) ht.tail hL
  have H' : OpenRun (h+k) ⟨D,P++L,[]⟩ (o.state (Q++M)) := by
    cases o <;> simpa [Reply.state,frame] using H
  simpa using (NormIter.cons H' (NormIter.nil (r := o) (Q++M)))

/-- Sequential composition of changing markers is additive in both call
counts and overhead. Unlike TypedMarker.comp, this is temporal composition. -/
theorem BatchMarker.seq {P Q R i o m n p q h c}
    (hp : BatchMarker P Q i o m p h)
    (hq : BatchMarker Q R i o n q c) :
    BatchMarker P R i o (m+n) (p+q) (h+c) := by
  intro k L M ht hi
  obtain ⟨k1,k2,X,hk,h1,h2⟩ := ht.split
  have H := (hp h1 hi).append (hq h2 (h1.good_end hi))
  rw [show h+c+k=(h+k1)+(c+k2) by omega]
  exact H

theorem BatchMarker.repeat {P i o m p h} (hp : BatchMarker P P i o m p h)
    (z : Nat) :
    BatchMarker P P i o (m*z) (p*z) (h*z) := by
  induction z with
  | zero =>
    intro k L M ht _
    simp only [Nat.mul_zero] at ht
    cases ht
    simpa using (NormIter.nil (r := o) (P++L))
  | succ z ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ]
    exact BatchMarker.seq ih hp

/-- Stable periodic marker with p F outputs per batch and m binary calls. -/
theorem A_batch_binary_range {P m p h}
    (hb : BatchMarker P P Reply.c Reply.f m p h) (hg : GoodWord P)
    (a r z : Nat) (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (hc : p*z=baseCount a r)
    (hfit : bval bs+m*z<2^bs.length) :
    ∃ cs K, cs.length=bs.length ∧ bval cs=bval bs+m*z ∧
      K+10*pop cs=15*r+21*baseCount a r+h*z+15*(m*z)+10*pop bs ∧
      Path K ⟨A,aWord a (P++(bitsL bs++T)),[]⟩
        ⟨A,aWord (a+r) (P++(bitsL cs++T)),[]⟩ := by
  obtain ⟨cs,k,hl,hv,hk,hi⟩ := binary_norm_range (m*z) bs T hT hfit
  have H := hb.repeat z hi (good_append (bits_good bs) hT)
  rw [hc] at H
  refine ⟨cs,15*r+21*baseCount a r+(h*z+k),hl,hv,by omega,?_⟩
  exact A_range_of_FIter a r _ H.toF (good_append hg (good_append (bits_good bs) hT))

/-- General C^before E C^after oracle tape, independent of counter width.
Each ordinary increment contributes 15 to the clock-plus-popcount
potential and the wrap contributes 5. -/
theorem binary_wrap (before after : Nat) (bs : List Bool)
    (hmax : bval bs+before+1=2^bs.length)
    (hfit : after<2^bs.length) :
    ∃ cs k, cs.length=bs.length ∧ bval cs=after ∧
      k+10*pop cs=15*(before+after)+5+10*pop bs ∧
      TailRun (List.replicate before Reply.c ++
        Reply.e::List.replicate after Reply.c) k (bitsL bs) (bitsL cs) := by
  have h0 : GoodWord ([] : List Nat) := by simp [GoodWord]
  obtain ⟨ds,k1,hl1,hv1,hk1,ht1⟩ := binary_norm_range before bs [] h0 (by omega)
  simp only [List.append_nil] at ht1
  have hds : ds=List.replicate bs.length true := bval_injective_length
    (by simpa using hl1) (by have H := bval_ones bs.length; omega)
  subst ds
  have hov : OpenRun (5+10*bs.length)
      ⟨D,bitsL (List.replicate bs.length true),[]⟩
      ⟨E,bitsL (List.replicate bs.length false),[]⟩ := by
    simpa only [bits_ones,bits_zeros] using binary_overflow bs.length
  obtain ⟨cs,k2,hl2,hv2,hk2,ht2⟩ := binary_norm_range after
    (List.replicate bs.length false) [] h0 (by simpa [bval_zeros] using hfit)
  simp only [List.append_nil] at ht2
  have ht := ht1.tail.append (TailRun.cons (r := Reply.e) hov ht2.tail)
  rw [pop_ones] at hk1
  rw [pop_zeros] at hk2
  refine ⟨cs,_,by simpa using hl2,by simpa [bval_zeros] using hv2,by omega,ht⟩

def sixth0 : List Nat := [1,5,1,0,1,4,0,0,0,1,4,4,0,1,4,4,0,1,4,0,1]
def sixth1 : List Nat := [1,5,1,0,1,4,0,0,0,1,4,0,0,0,1,4,4,0,1,4,0,1]
def sixth2 : List Nat := [1,5,1,0,1,4,0,0,0,1,4,4,0,1,4,0,0,0,1,4,0,1]
def sixth3 : List Nat := [1,5,1,0,1,4,0,0,0,1,4,0,0,0,1,4,0,0,0,1,4,0,1]

theorem sixth0_good : GoodWord sixth0 := by simp [sixth0,GoodWord,allowed]
theorem sixth1_good : GoodWord sixth1 := by simp [sixth1,GoodWord,allowed]
theorem sixth2_good : GoodWord sixth2 := by simp [sixth2,GoodWord,allowed]
theorem sixth3_good : GoodWord sixth3 := by simp [sixth3,GoodWord,allowed]

theorem sixth01 : BatchMarker sixth0 sixth1 Reply.c Reply.f 0 1 157 := by
  apply BatchMarker.of_context sixth0_good
  exact ctxEval_sound (fuel := 100) (by decide +kernel)

theorem sixth12 : BatchMarker sixth1 sixth2 Reply.c Reply.f 0 1 199 := by
  apply BatchMarker.of_context sixth1_good
  exact ctxEval_sound (fuel := 100) (by decide +kernel)

theorem sixth23 : BatchMarker sixth2 sixth3 Reply.c Reply.f 0 1 157 := by
  apply BatchMarker.of_context sixth2_good
  exact ctxEval_sound (fuel := 100) (by decide +kernel)

theorem sixth30 : BatchMarker sixth3 sixth0 Reply.c Reply.f 2 1 253 := by
  apply BatchMarker.of_context sixth3_good
  exact ctxEval_sound (fuel := 150) (by decide +kernel)

theorem sixth_cycle : BatchMarker sixth0 sixth0 Reply.c Reply.f 2 4 766 :=
  BatchMarker.seq (BatchMarker.seq (BatchMarker.seq sixth01 sixth12) sixth23) sixth30

theorem sixth_post : BatchMarker sixth2 sixth0 Reply.c Reply.f 8 14 2708 :=
  BatchMarker.seq (BatchMarker.seq sixth23 sixth30) (BatchMarker.repeat sixth_cycle 3)

/-- Exceptional F-pair at alternating length three; a width-w counter at
2^w-20 wraps after 19 ordinary calls and then makes four more. The context
adds a new low zero bit and reaches phase two of the periodic marker. -/
theorem fifth_pair_overflow (bs : List Bool)
    (hmax : bval bs+20=2^bs.length) (hfit : 4<2^bs.length) :
    ∃ cs k, cs.length=bs.length ∧ bval cs=4 ∧
      k+10*pop cs=2807+10*pop bs ∧
      Feed k ⟨F,pairs 1 0 3++fifthMarker++bitsL bs,[]⟩ [1,2]
        ⟨F,pairs 1 0 1++sixth2++4::bitsL cs,[]⟩ := by
  obtain ⟨cs,k,hl,hv,hk,ht⟩ := binary_wrap 19 4 bs (by omega) hfit
  have hc : CtxRun 2457 ⟨F,pairs 1 0 3++fifthMarker,[1,2]⟩
      (List.replicate 19 Reply.c++Reply.e::List.replicate 4 Reply.c)
      ⟨F,pairs 1 0 1++sixth2++[4],[]⟩ :=
    ctxEval_sound (fuel := 1000) (by decide +kernel)
  have hg := good_pairs_alt 3 fifthMarker fifth_good
  have H := hc.sound (show Inv ⟨F,pairs 1 0 3++fifthMarker,[1,2]⟩ from ⟨by simp,hg⟩)
    ht (bits_good bs)
  have H' : OpenRun (2457+k) ⟨F,pairs 1 0 3++fifthMarker++bitsL bs,[1,2]⟩
      ⟨F,pairs 1 0 1++sixth2++4::bitsL cs,[]⟩ := by
    simpa [frame,List.append_assoc] using H
  refine ⟨cs,2457+k,hl,hv,by omega,?_⟩
  exact Feed.complete H' ⟨by simp,good_append hg (bits_good bs)⟩
    (by simp) (Or.inl (by simp [Frontier]))

/-- Actual A pair crossing the fifth overflow: 8 stable F calls, one
exceptional right pair with a wrapped counter, and 14 F calls in the
periodic marker. The alternating length drops from seven to five.
The proof is valid at every width admitting the indicated input value. -/
theorem A_fifth_overflow (bs : List Bool)
    (hmax : bval bs+52=2^bs.length) :
    ∃ cs K, cs.length=bs.length+1 ∧ bval cs=16 ∧
      K+10*pop cs=9181+10*pop bs ∧
      Path K ⟨A,aWord 7 (fifthMarker++bitsL bs),[]⟩
        ⟨A,aWord 5 (sixth0++bitsL cs),[]⟩ := by
  have h0 : GoodWord ([] : List Nat) := by simp [GoodWord]
  obtain ⟨ds,k1,hl1,hv1,hk1,hi1⟩ := binary_norm_range 32 bs [] h0 (by omega)
  simp only [List.append_nil] at hi1
  have H : FIter (1+7) (323*8+k1) (fifthMarker++bitsL bs)
      (fifthMarker++bitsL ds) := (fifth_typed.lift hi1 (bits_good bs)).toF
  obtain ⟨k0,kp,X,hkp,hfirst,hrest⟩ := H.split
  have hgoodX := hfirst.good_end (good_append fifth_good (bits_good bs))
  obtain ⟨cp,hcp,hfeed⟩ := (show FIter (baseCount 0 3) kp X
      (fifthMarker++bitsL ds) from hrest).feed_pairs 0 3 kp hgoodX
  have hfeed' : Feed cp ⟨F,X,[]⟩ (pairs 1 2 3)
      ⟨F,pairs 1 0 3++fifthMarker++bitsL ds,[]⟩ := by
    simpa [pairs,List.append_assoc] using hfeed
  obtain ⟨es,ce,hle,hve,hce,he⟩ := fifth_pair_overflow ds (by rw [hl1]; omega)
    (by rw [hl1]; omega)
  let seed := false::es
  have hseed : bval seed=8 := by simp [seed,bval,hve]
  have hls : seed.length=bs.length+1 := by simp [seed,hle,hl1]
  have hps : pop seed=pop es := by simp [seed,pop]
  obtain ⟨cs,k3,hl3,hv3,hk3,hi3⟩ := binary_norm_range 8 seed [] h0
    (by rw [hseed,hls,Nat.pow_succ]; omega)
  simp only [List.append_nil] at hi3
  have H3 : FIter (baseCount 1 3) (2708+k3) (sixth2++bitsL seed)
      (sixth0++bitsL cs) := (sixth_post hi3 (bits_good seed)).toF
  obtain ⟨cq,hcq,hq⟩ := H3.feed_pairs 1 3 _ (good_append sixth2_good (bits_good seed))
  have hq' : Feed cq ⟨F,pairs 1 0 1++sixth2++4::bitsL es,[]⟩ (pairs 1 2 3)
      ⟨F,pairs 1 0 4++sixth0++bitsL cs,[]⟩ := by
    simpa [seed,bitsL,List.append_assoc] using hq
  have hf : Feed (cp+(ce+cq)) ⟨F,X,[]⟩ (pairs 1 2 7)
      ⟨F,pairs 1 0 4++sixth0++bitsL cs,[]⟩ := by
    exact hfeed'.append (he.append hq')
  have hp := A_from_norm_feed (good_append fifth_good (bits_good bs)) hfirst.one hf
  have hp' : Path (36+5*7+k0+(cp+(ce+cq))) ⟨A,aWord 7 (fifthMarker++bitsL bs),[]⟩
      ⟨A,aWord 5 (sixth0++bitsL cs),[]⟩ := by
    simpa [aWord,pairs,List.append_assoc] using hp
  simp [baseCount] at hcp hcq
  rw [hps] at hk3
  refine ⟨cs,_,by omega,by omega,?_,hp'⟩
  omega

#print axioms BatchMarker.seq
#print axioms BatchMarker.repeat
#print axioms A_batch_binary_range
#print axioms binary_wrap
#print axioms sixth_cycle
#print axioms fifth_pair_overflow
#print axioms A_fifth_overflow
end H013Separator
