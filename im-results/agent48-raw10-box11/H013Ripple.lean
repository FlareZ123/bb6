import H013BatchMarker

namespace H013Separator
open Mode

/-- An even counter block with a zero delimiter. The low bit is always zero;
bs contains the high bits, with radix 2^bs.length. -/
def counterBlock (bs : List Bool) (L : List Nat) : List Nat :=
  1::4::(bitsL bs++0::L)

theorem counterBlock_good (bs : List Bool) {L : List Nat} (hi : GoodWord L) :
    GoodWord (counterBlock bs L) := by
  have H := good_append (good_append (good_append (L := [1,4]) (by simp [GoodWord,allowed]) (bits_good bs))
    (T := [0]) (by simp [GoodWord,allowed])) hi
  simpa [counterBlock,List.append_assoc] using H

private theorem zero_good {L : List Nat} (hi : GoodWord L) : GoodWord (0::L) :=
  good_append (L := [0]) (by simp [GoodWord,allowed]) hi

/-- One step of the local counter, with no farther call. -/
theorem counterBlock_step {bs cs a} (hb : bump bs = some (a,cs))
    {L : List Nat} (hi : GoodWord L) :
    OpenRun (33+10*a) ⟨D,counterBlock bs L,[]⟩ ⟨F,counterBlock cs L,[]⟩ := by
  have hg := good_append (bits_good bs) (zero_good hi)
  have h1 := binary_carry 0 (bitsL bs++0::L) hg
  have h2 := D_zero_power_C 1 (5+10*a) (bump_open_tail hb (0::L) (zero_good hi)) hg
  have H := one_two_carries h1 h2
    (good_append (L := [4]) (by simp [GoodWord,allowed]) hg)
    (good_append (L := [0,0]) (by simp [GoodWord,allowed]) hg)
  rw [show 33+10*a=13+(5+10*0)+(10*1+(5+10*a)) by omega]
  simpa [counterBlock,pairs,List.append_assoc] using H

/-- The delimiter converts a farther F into a C carry, retaining the zero. -/
theorem D0_lift_F {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩)
    (hi : GoodWord L) :
    OpenRun (4+k) ⟨D,0::L,[]⟩ ⟨C,0::M,[]⟩ := by
  have hc : CtxRun 4 ⟨D,[0],[]⟩ [Reply.f] ⟨C,[0],[]⟩ :=
    ctxEval_sound (fuel := 10) (by decide +kernel)
  have ht : TailRun [Reply.f] k L M := by
    simpa using TailRun.cons (r := Reply.f) h (TailRun.nil M)
  simpa [frame] using hc.sound (inv_D _ (by simp [GoodWord,allowed])) ht hi

/-- A local wrap consumes exactly one farther F normalization, resets all
its own high bits, and preserves both the delimiter and the block width. -/
theorem counterBlock_wrap (n : Nat) {k L M}
    (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩) (hi : GoodWord L) :
    OpenRun (32+10*n+k) ⟨D,counterBlock (List.replicate n true) L,[]⟩
      ⟨F,counterBlock (List.replicate n false) M,[]⟩ := by
  have H := even_carry_across_C n (4+k) (D0_lift_F h hi) (zero_good hi)
  rw [show 32+10*n+k=28+10*n+(4+k) by omega]
  simpa [counterBlock,bits_ones,bits_zeros,List.replicate_succ] using H

/-- Exact range with arbitrary many wraps, expressed by quotient and
remainder. The clock-plus-popcount potential is 43 per local increment,
minus 11 per farther carry, plus the farther clock. -/
theorem counterBlock_range (r : Nat) (bs : List Bool) {q v k L M}
    (ht : FIter q k L M) (hi : GoodWord L)
    (hcount : bval bs+r=2^bs.length*q+v) (hv : v<2^bs.length) :
    ∃ cs K, cs.length=bs.length ∧ bval cs=v ∧
      K+10*pop cs+11*q=43*r+10*pop bs+k ∧
      FIter r K (counterBlock bs L) (counterBlock cs M) := by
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
      exact ⟨cs,33+10*a+K,by rw [hc,hl],hcv,by omega,.cons (counterBlock_step ha hi) hr⟩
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
          obtain ⟨cs,K,hc,hcv,hk,hr⟩ := ih zs (v := v) hy (hx.sound (inv_D _ hi) []).1.2
            hnext (by simpa [hlz] using hv)
          have hw : OpenRun (32+10*bs.length+k1) ⟨D,counterBlock bs L,[]⟩
              ⟨F,counterBlock zs X,[]⟩ := by
            have H := counterBlock_wrap bs.length hx hi
            rw [← hbs] at H
            exact H
          exact ⟨cs,32+10*bs.length+k1+K,by rw [hc,hlz],hcv,
            by rw [hpz] at hk; omega,.cons hw hr⟩

theorem counterBlock_range_div (r : Nat) (bs : List Bool) {k L M}
    (ht : FIter ((bval bs+r)/2^bs.length) k L M) (hi : GoodWord L) :
    ∃ cs K, cs.length=bs.length ∧ bval cs=(bval bs+r)%2^bs.length ∧
      K+10*pop cs+11*((bval bs+r)/2^bs.length)=43*r+10*pop bs+k ∧
      FIter r K (counterBlock bs L) (counterBlock cs M) := by
  apply counterBlock_range r bs ht hi (Nat.div_add_mod _ _).symm
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- Arbitrary nesting: a finite list of local radix counters, with a far
tail whose F-iteration is an explicit hypothesis. -/
def chainWord : List (List Bool) → List Nat → List Nat
  | [],L => L
  | bs::rest,L => counterBlock bs (chainWord rest L)

theorem chain_good (blocks : List (List Bool)) {L : List Nat} (hi : GoodWord L) :
    GoodWord (chainWord blocks L) := by
  induction blocks with
  | nil => exact hi
  | cons bs rest ih => exact counterBlock_good bs ih

def carryDemand : List (List Bool) → Nat → Nat
  | [],r => r
  | bs::rest,r => carryDemand rest ((bval bs+r)/2^bs.length)

def localCalls : List (List Bool) → Nat → Nat
  | [],_ => 0
  | bs::rest,r => r+localCalls rest ((bval bs+r)/2^bs.length)

def localWraps : List (List Bool) → Nat → Nat
  | [],_ => 0
  | bs::rest,r =>
    let q := (bval bs+r)/2^bs.length
    q+localWraps rest q

def chainPop : List (List Bool) → Nat
  | [] => 0
  | bs::rest => pop bs+chainPop rest

inductive RippleUpdate : List (List Bool) → Nat → List (List Bool) → Prop where
  | nil (r : Nat) : RippleUpdate [] r []
  | cons {bs cs blocks blocks' r} : cs.length=bs.length →
      bval cs=(bval bs+r)%2^bs.length →
      RippleUpdate blocks ((bval bs+r)/2^bs.length) blocks' →
      RippleUpdate (bs::blocks) r (cs::blocks')

/-- All internal wraps are compressed, not just a finite-state cycle.
The exact cost is additive across arbitrarily many counter layers. -/
theorem ripple_range (blocks : List (List Bool)) (r : Nat) {k L M}
    (ht : FIter (carryDemand blocks r) k L M) (hi : GoodWord L) :
    ∃ blocks' K, RippleUpdate blocks r blocks' ∧
      K+10*chainPop blocks'+11*localWraps blocks r=
        43*localCalls blocks r+10*chainPop blocks+k ∧
      FIter r K (chainWord blocks L) (chainWord blocks' M) := by
  induction blocks generalizing r k L M with
  | nil => exact ⟨[],k,.nil _,by simp [chainPop,localWraps,localCalls],ht⟩
  | cons bs rest ih =>
    obtain ⟨rest',k1,hu,hk,h1⟩ := ih ((bval bs+r)/2^bs.length) ht hi
    obtain ⟨cs,K,hl,hv,hc,h2⟩ := counterBlock_range_div r bs h1 (chain_good rest hi)
    refine ⟨cs::rest',K,.cons hl hv hu,?_,h2⟩
    simp only [chainPop,localWraps,localCalls,Nat.mul_add]
    omega

/-- The carry demand of a whole chain is just the carry of the concatenated
high-bit word: its effective radix is the product of the local radices. -/
theorem bval_append (bs cs : List Bool) : bval (bs++cs)=bval bs+2^bs.length*bval cs := by
  induction bs with
  | nil => simp [bval]
  | cons b bs ih =>
    simp only [List.cons_append,bval,List.length_cons,ih,Nat.pow_succ,Nat.mul_add]
    rw [show 2^bs.length*2*bval cs=2*(2^bs.length*bval cs) by ac_rfl]
    omega

theorem carryDemand_flatten (blocks : List (List Bool)) (r : Nat) :
    carryDemand blocks r=(bval blocks.flatten+r)/2^blocks.flatten.length := by
  induction blocks generalizing r with
  | nil => simp [carryDemand,bval]
  | cons bs rest ih =>
    simp only [carryDemand,ih,List.flatten_cons,bval_append,List.length_append,Nat.pow_add]
    have H := Nat.add_mul_div_left (bval bs+r) (bval rest.flatten)
      (Nat.pow_pos (a := 2) (n := bs.length) (by decide))
    rw [show bval bs+2^bs.length*bval rest.flatten+r=
      (bval bs+r)+2^bs.length*bval rest.flatten by omega]
    rw [← Nat.div_div_eq_div_mul,H]
    rw [Nat.add_comm (bval rest.flatten)]

#print axioms counterBlock_step
#print axioms counterBlock_wrap
#print axioms counterBlock_range
#print axioms ripple_range
#print axioms carryDemand_flatten

/-- Real markers interleave even counters with alternating 10 doublers.
A doubler requests two farther F calls per own F output. -/
inductive RadixFrame where
  | counter (bs : List Bool)
  | double

def radixWord : List RadixFrame → List Nat → List Nat
  | [],L => L
  | .counter bs::rest,L => counterBlock bs (radixWord rest L)
  | .double::rest,L => 1::0::radixWord rest L

theorem radix_good (frames : List RadixFrame) {L : List Nat} (hi : GoodWord L) :
    GoodWord (radixWord frames L) := by
  induction frames with
  | nil => exact hi
  | cons f rest ih =>
    cases f with
    | counter bs => exact counterBlock_good bs ih
    | double => exact good_append (L := [1,0]) (by simp [GoodWord,allowed]) ih

def radixDemand : List RadixFrame → Nat → Nat
  | [],r => r
  | .counter bs::rest,r => radixDemand rest ((bval bs+r)/2^bs.length)
  | .double::rest,r => radixDemand rest (2*r)

def radixCost : List RadixFrame → Nat → Nat
  | [],_ => 0
  | .counter bs::rest,r => 43*r+radixCost rest ((bval bs+r)/2^bs.length)
  | .double::rest,r => 21*r+radixCost rest (2*r)

def radixWraps : List RadixFrame → Nat → Nat
  | [],_ => 0
  | .counter bs::rest,r =>
    let q := (bval bs+r)/2^bs.length
    q+radixWraps rest q
  | .double::rest,r => radixWraps rest (2*r)

def radixPop : List RadixFrame → Nat
  | [] => 0
  | .counter bs::rest => pop bs+radixPop rest
  | .double::rest => radixPop rest

inductive RadixUpdate : List RadixFrame → Nat → List RadixFrame → Prop where
  | nil (r : Nat) : RadixUpdate [] r []
  | counter {bs cs frames frames' r} : cs.length=bs.length →
      bval cs=(bval bs+r)%2^bs.length →
      RadixUpdate frames ((bval bs+r)/2^bs.length) frames' →
      RadixUpdate (.counter bs::frames) r (.counter cs::frames')
  | double {frames frames' r} : RadixUpdate frames (2*r) frames' →
      RadixUpdate (.double::frames) r (.double::frames')

/-- Exact execution through an arbitrary interleaving of doublers and
variable-width counter layers. Only the final tail F-iteration is required. -/
theorem radix_range (frames : List RadixFrame) (r : Nat) {k L M}
    (ht : FIter (radixDemand frames r) k L M) (hi : GoodWord L) :
    ∃ frames' K, RadixUpdate frames r frames' ∧
      K+10*radixPop frames'+11*radixWraps frames r=
        radixCost frames r+10*radixPop frames+k ∧
      FIter r K (radixWord frames L) (radixWord frames' M) := by
  induction frames generalizing r k L M with
  | nil => exact ⟨[],k,.nil _,by simp [radixPop,radixWraps,radixCost],ht⟩
  | cons f rest ih =>
    cases f with
    | counter bs =>
      obtain ⟨rest',k1,hu,hk,h1⟩ := ih ((bval bs+r)/2^bs.length) ht hi
      obtain ⟨cs,K,hl,hv,hc,h2⟩ := counterBlock_range_div r bs h1 (radix_good rest hi)
      refine ⟨.counter cs::rest',K,.counter hl hv hu,?_,h2⟩
      simp only [radixPop,radixWraps,radixCost,Nat.mul_add]
      omega
    | double =>
      obtain ⟨rest',k1,hu,hk,h1⟩ := ih (2*r) ht hi
      refine ⟨.double::rest',21*r+k1,.double hu,?_,?_⟩
      · simp only [radixPop,radixWraps,radixCost]; omega
      · exact h1.double_lift (radix_good rest hi)

/-- Complete binary-bottom range for the whole radix network, including
every internal wrap. Only the farthest binary block is required not to
overflow. Its demand is computed by the chain arithmetic. -/
theorem radix_binary_range (frames : List RadixFrame) (r : Nat) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T)
    (hfit : bval bs+2*radixDemand frames r<2^bs.length) :
    ∃ frames' cs K, RadixUpdate frames r frames' ∧ cs.length=bs.length ∧
      bval cs=bval bs+2*radixDemand frames r ∧
      K+10*(radixPop frames'+pop cs)+11*radixWraps frames r=
        radixCost frames r+43*radixDemand frames r+10*(radixPop frames+pop bs) ∧
      FIter r K (radixWord frames (1::(bitsL bs++T)))
        (radixWord frames' (1::(bitsL cs++T))) := by
  obtain ⟨cs,k,hl,hv,hk,h1⟩ := binary_range_tail (radixDemand frames r) bs T hT hfit
  have hg : GoodWord (1::(bitsL bs++T)) :=
    good_append (L := [1]) (by simp [GoodWord,allowed]) (good_append (bits_good bs) hT)
  obtain ⟨frames',K,hu,hc,h2⟩ := radix_range frames r h1 hg
  exact ⟨frames',cs,K,hu,hl,hv,by omega,h2⟩

/-- Entire consecutive A-return range through the network. The alternating
prefix contributes 21 per base F call and 15 per A pair; all internal
carry levels are handled by radix_binary_range, without enumerating them. -/
theorem A_radix_binary_range (frames : List RadixFrame) (a r : Nat)
    (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (hfit : bval bs+2*radixDemand frames (baseCount a r)<2^bs.length) :
    ∃ frames' cs K, RadixUpdate frames (baseCount a r) frames' ∧
      cs.length=bs.length ∧ bval cs=bval bs+2*radixDemand frames (baseCount a r) ∧
      K+10*(radixPop frames'+pop cs)+11*radixWraps frames (baseCount a r)=
        15*r+21*baseCount a r+radixCost frames (baseCount a r)+
          43*radixDemand frames (baseCount a r)+10*(radixPop frames+pop bs) ∧
      Path K ⟨A,aWord a (radixWord frames (1::(bitsL bs++T))),[]⟩
        ⟨A,aWord (a+r) (radixWord frames' (1::(bitsL cs++T))),[]⟩ := by
  obtain ⟨frames',cs,k,hu,hl,hv,hk,h1⟩ :=
    radix_binary_range frames (baseCount a r) bs T hT hfit
  have hg : GoodWord (1::(bitsL bs++T)) :=
    good_append (L := [1]) (by simp [GoodWord,allowed]) (good_append (bits_good bs) hT)
  exact ⟨frames',cs,15*r+21*baseCount a r+k,hu,hl,hv,by omega,
    A_range_of_FIter a r k h1 (radix_good frames hg)⟩

#print axioms radix_range
#print axioms radix_binary_range
#print axioms A_radix_binary_range

end H013Separator
