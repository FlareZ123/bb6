import H013RecoveryRange

namespace H013Separator
open Mode

/-- The most significant bit is encoded by 5 (zero) or 01 (one).
All other bits use the ordinary binary encoding. -/
def sealBits : List Bool → List Nat
  | [] => []
  | [false] => [5]
  | [true] => [0,1]
  | false::b::bs => 4::sealBits (b::bs)
  | true::b::bs => 0::0::sealBits (b::bs)

theorem sealBits_good (bs : List Bool) : GoodWord (sealBits bs) := by
  induction bs with
  | nil => simp [sealBits,GoodWord]
  | cons b bs ih =>
    cases bs with
    | nil => cases b <;> simp [sealBits,GoodWord,allowed]
    | cons c cs =>
      cases b
      · exact good_append (L := [4]) (by simp [GoodWord,allowed]) ih
      · exact good_append (L := [0,0]) (by simp [GoodWord,allowed]) ih

theorem sealBits_ones (n : Nat) :
    sealBits (List.replicate (n+1) true)=pairs 0 0 n++[0,1] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change 0::0::sealBits (List.replicate (n+1) true) = _
    rw [ih]
    rfl

theorem sealBits_zeros (n : Nat) :
    sealBits (List.replicate (n+1) false)=List.replicate n 4++[5] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change 4::sealBits (List.replicate (n+1) false) = _
    rw [ih]
    rfl

private theorem D5_C {L : List Nat} :
    OpenRun 5 ⟨D,5::L,[]⟩ ⟨C,0::1::L,[]⟩ :=
  .step (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier])))

theorem D01_lift_F {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩)
    (hi : GoodWord L) :
    OpenRun (10+k) ⟨D,0::1::L,[]⟩ ⟨C,5::M,[]⟩ := by
  have hc : CtxRun 10 ⟨D,[0,1],[]⟩ [Reply.f] ⟨C,[5],[]⟩ :=
    ctxEval_sound (fuel := 20) (by decide +kernel)
  have ht : TailRun [Reply.f] k L M := by
    simpa using TailRun.cons (r := Reply.f) h (TailRun.nil M)
  simpa [frame] using hc.sound (inv_D _ (by simp [GoodWord,allowed])) ht hi

theorem bump_seal_open {bs cs a} (h : bump bs=some (a,cs))
    (L : List Nat) (hi : GoodWord L) :
    OpenRun (5+10*a) ⟨D,sealBits bs++L,[]⟩ ⟨C,sealBits cs++L,[]⟩ := by
  induction bs generalizing cs a with
  | nil => simp [bump] at h
  | cons b bs ih =>
    cases b
    · simp [bump] at h
      rcases h with ⟨rfl,rfl⟩
      cases bs with
      | nil => exact D5_C
      | cons c bs =>
        simpa [sealBits,pairs] using binary_carry 0 (sealBits (c::bs)++L)
          (good_append (sealBits_good _) hi)
    · simp only [bump] at h
      cases e : bump bs with
      | none => simp [e] at h
      | some x =>
        obtain ⟨k,ds⟩ := x
        simp [e] at h
        rcases h with ⟨rfl,rfl⟩
        have hl := (bump_spec e).1
        cases bs with
        | nil => simp [bump] at e
        | cons b bs =>
          cases ds with
          | nil => simp at hl
          | cons d ds =>
            have H := D_zero_power_C 1 (5+10*k) (ih e)
              (good_append (sealBits_good (b::bs)) hi)
            rw [show 5+10*(k+1)=10*1+(5+10*k) by omega]
            simpa [sealBits,pairs,List.replicate_succ] using H

/-- Seal at width zero is 15; at positive width it has a fixed low
zero followed by an n-bit counter whose last bit has the seal encoding. -/
def sealBlock : List Bool → List Nat → List Nat
  | [],L => 1::5::L
  | b::bs,L => 1::4::(sealBits (b::bs)++L)

theorem sealBlock_good (bs : List Bool) {L : List Nat} (hi : GoodWord L) :
    GoodWord (sealBlock bs L) := by
  cases bs with
  | nil => exact good_append (L := [1,5]) (by simp [GoodWord,allowed]) hi
  | cons b bs =>
    exact good_append (L := [1,4]) (by simp [GoodWord,allowed])
      (good_append (sealBits_good (b::bs)) hi)

theorem sealBlock_step {bs cs a} (hb : bump bs=some (a,cs))
    {L : List Nat} (hi : GoodWord L) :
    OpenRun (33+10*a) ⟨D,sealBlock bs L,[]⟩ ⟨F,sealBlock cs L,[]⟩ := by
  have hl := (bump_spec hb).1
  cases bs with
  | nil => simp [bump] at hb
  | cons b bs =>
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      have hg := good_append (sealBits_good (b::bs)) hi
      have h1 := binary_carry 0 (sealBits (b::bs)++L) hg
      have h2 := D_zero_power_C 1 (5+10*a) (bump_seal_open hb L hi) hg
      have H := one_two_carries h1 h2
        (good_append (L := [4]) (by simp [GoodWord,allowed]) hg)
        (good_append (L := [0,0]) (by simp [GoodWord,allowed]) hg)
      rw [show 33+10*a=13+(5+10*0)+(10*1+(5+10*a)) by omega]
      simpa [sealBlock,pairs,List.append_assoc] using H

theorem F15_typed : TypedMarker [1,5] Reply.f Reply.f 1 28 := by
  apply TypedMarker.of_context (by simp [GoodWord,allowed])
  exact ctxEval_sound (fuel := 50) (by decide +kernel)

theorem F101_typed : TypedMarker [1,0,1] Reply.f Reply.f 1 28 := by
  apply TypedMarker.of_context (by simp [GoodWord,allowed])
  exact ctxEval_sound (fuel := 50) (by decide +kernel)

theorem FIter.toNormF {n k L M} (h : FIter n k L M) :
    NormIter Reply.f n k L M := by
  induction h with
  | nil _ => exact .nil _
  | cons hx _ ih => exact .cons hx ih

theorem sealBlock_wrap (n : Nat) {k L M}
    (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩) (hi : GoodWord L) :
    OpenRun (28+10*n+k) ⟨D,sealBlock (List.replicate n true) L,[]⟩
      ⟨F,sealBlock (List.replicate n false) M,[]⟩ := by
  cases n with
  | zero =>
    have ht : NormIter Reply.f 1 k L M := by
      simpa using NormIter.cons h (NormIter.nil (r := Reply.f) M)
    simpa [sealBlock,Reply.state] using F15_typed ht hi
  | succ n =>
    have H := even_carry_across_C n (10+k) (D01_lift_F h hi)
      (good_append (L := [0,1]) (by simp [GoodWord,allowed]) hi)
    rw [show 28+10*(n+1)+k=28+10*n+(10+k) by omega]
    simp only [List.replicate_succ,sealBlock] at ⊢
    have ho := sealBits_ones n
    have hz := sealBits_zeros n
    rw [List.replicate_succ] at ho hz
    rw [ho,hz]
    simpa [List.append_assoc,List.replicate_succ] using H

/-- Exact range law for a sealed counter, including every wrap and width
zero. Relative to the ordinary zero delimiter, the wrap saves four more
primitive steps. -/
theorem sealBlock_range (r : Nat) (bs : List Bool) {q v k L M}
    (ht : FIter q k L M) (hi : GoodWord L)
    (hcount : bval bs+r=2^bs.length*q+v) (hv : v<2^bs.length) :
    ∃ cs K, cs.length=bs.length ∧ bval cs=v ∧
      K+10*pop cs+15*q=43*r+10*pop bs+k ∧
      FIter r K (sealBlock bs L) (sealBlock cs M) := by
  induction r generalizing bs q v k L M with
  | zero =>
    have hb := bval_bound bs
    have hq : q=0 := by
      by_cases hn : q=0
      · exact hn
      have H := Nat.mul_le_mul_left (2^bs.length) (show 1≤q by omega)
      simp only [Nat.mul_one] at H
      omega
    subst q
    cases ht
    exact ⟨bs,0,rfl,by omega,by omega,.nil _⟩
  | succ r ih =>
    by_cases hfit : bval bs+1<2^bs.length
    · obtain ⟨a,ds,ha⟩ := bump_exists hfit
      obtain ⟨hl,hd,hp⟩ := bump_spec ha
      obtain ⟨cs,K,hc,hcv,hk,hr⟩ := ih ds (v := v) ht hi
        (by rw [hl,hd]; omega) (by simpa [hl] using hv)
      exact ⟨cs,33+10*a+K,by rw [hc,hl],hcv,by omega,.cons (sealBlock_step ha hi) hr⟩
    · have hmax : bval bs+1=2^bs.length := by have H := bval_bound bs; omega
      have hbs : bs=List.replicate bs.length true := bval_injective_length
        (by simp) (by have H := bval_ones bs.length; omega)
      have hpop : pop bs=bs.length := by
        calc
          pop bs = pop (List.replicate bs.length true) := congrArg pop hbs
          _ = bs.length := pop_ones _
      cases q with
      | zero => simp at hcount; omega
      | succ q =>
        cases ht with
        | @cons _ k1 k2 _ X _ hx hy =>
          let zs := List.replicate bs.length false
          have hlz : zs.length=bs.length := by simp [zs]
          have hvz : bval zs=0 := bval_zeros _
          have hpz : pop zs=0 := pop_zeros _
          have hnext : bval zs+r=2^zs.length*q+v := by
            rw [hlz,hvz,Nat.zero_add]
            rw [Nat.mul_succ] at hcount
            omega
          obtain ⟨cs,K,hc,hcv,hk,hr⟩ := ih zs (v := v) hy
            ((show FIter 1 (k1+0) L X from .cons hx (.nil _)).toNormF.good_end hi)
            hnext (by simpa [hlz] using hv)
          have hw : OpenRun (28+10*bs.length+k1) ⟨D,sealBlock bs L,[]⟩
              ⟨F,sealBlock zs X,[]⟩ := by
            have H := sealBlock_wrap bs.length hx hi
            rw [← hbs] at H
            exact H
          exact ⟨cs,28+10*bs.length+k1+K,by rw [hc,hlz],hcv,
            by rw [hpz] at hk; omega,.cons hw hr⟩

theorem sealBlock_range_div (r : Nat) (bs : List Bool) {k L M}
    (ht : FIter ((bval bs+r)/2^bs.length) k L M) (hi : GoodWord L) :
    ∃ cs K, cs.length=bs.length ∧ bval cs=(bval bs+r)%2^bs.length ∧
      K+10*pop cs+15*((bval bs+r)/2^bs.length)=43*r+10*pop bs+k ∧
      FIter r K (sealBlock bs L) (sealBlock cs M) := by
  apply sealBlock_range r bs ht hi (Nat.div_add_mod _ _).symm
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

#print axioms sealBlock_step
#print axioms sealBlock_wrap
#print axioms sealBlock_range

end H013Separator
