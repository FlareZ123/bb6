import H013Recovery

namespace H013Separator
open Mode

/-- A recovery layer is a binary counter with a two-C-call wrap. -/
def cLayer (bs : List Bool) (L : List Nat) : List Nat :=
  bitsL bs ++ 0::1::L

theorem cLayer_good (bs : List Bool) {L : List Nat} (hi : GoodWord L) :
    GoodWord (cLayer bs L) :=
  good_append (bits_good bs) (good_append (L := [0,1]) (by simp [GoodWord,allowed]) hi)

theorem cLayer_range (r : Nat) (bs : List Bool) {q v k L M}
    (ht : NormIter Reply.c (2*q) k L M) (hi : GoodWord L)
    (hcount : bval bs+r=2^bs.length*q+v) (hv : v<2^bs.length) :
    ∃ cs K, cs.length=bs.length ∧ bval cs=v ∧
      K+10*pop cs=15*r+2*q+10*pop bs+k ∧
      NormIter Reply.c r K (cLayer bs L) (cLayer cs M) := by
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
    change NormIter Reply.c 0 k L M at ht
    cases ht
    exact ⟨bs,0,rfl,by omega,by omega,.nil _⟩
  | succ r ih =>
    by_cases hfit : bval bs+1<2^bs.length
    · obtain ⟨a,ds,ha⟩ := bump_exists hfit
      obtain ⟨hl,hd,hp⟩ := bump_spec ha
      obtain ⟨cs,K,hc,hcv,hk,hr⟩ := ih ds (v := v) ht hi
        (by rw [hl,hd]; omega) (by simpa [hl] using hv)
      have hs := bump_open_tail ha (0::1::L)
        (good_append (L := [0,1]) (by simp [GoodWord,allowed]) hi)
      exact ⟨cs,5+10*a+K,by rw [hc,hl],hcv,by omega,.cons hs hr⟩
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
        rw [show 2*(q+1)=2+2*q by omega] at ht
        obtain ⟨k1,k2,X,hkk,hx,hy⟩ := ht.split
        let zs := List.replicate bs.length false
        have hlz : zs.length=bs.length := by simp [zs]
        have hvz : bval zs=0 := bval_zeros _
        have hpz : pop zs=0 := pop_zeros _
        have hnext : bval zs+r=2^zs.length*q+v := by
          rw [hlz,hvz,Nat.zero_add]
          rw [Nat.mul_succ] at hcount
          omega
        obtain ⟨cs,K,hc,hcv,hk,hr⟩ := ih zs (v := v) hy (hx.good_end hi)
          hnext (by simpa [hlz] using hv)
        have hw : OpenRun (17+10*bs.length+k1) ⟨D,cLayer bs L,[]⟩
            ⟨C,cLayer zs X,[]⟩ := by
          have H := C_layer_wrap bs.length hx hi
          have hbso : bitsL bs = pairs 0 0 bs.length :=
            (congrArg bitsL hbs).trans (bits_ones _)
          simpa only [cLayer, hbso, zs, bits_zeros] using H
        exact ⟨cs,17+10*bs.length+k1+K,by rw [hc,hlz],hcv,
          by rw [hpz] at hk; omega,.cons hw hr⟩

theorem cLayer_range_div (r : Nat) (bs : List Bool) {k L M}
    (ht : NormIter Reply.c (2*((bval bs+r)/2^bs.length)) k L M) (hi : GoodWord L) :
    ∃ cs K, cs.length=bs.length ∧ bval cs=(bval bs+r)%2^bs.length ∧
      K+10*pop cs=15*r+2*((bval bs+r)/2^bs.length)+10*pop bs+k ∧
      NormIter Reply.c r K (cLayer bs L) (cLayer cs M) := by
  apply cLayer_range r bs ht hi (Nat.div_add_mod _ _).symm
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

def cChainWord : List (List Bool) → List Nat → List Nat
  | [],L => L
  | bs::rest,L => cLayer bs (cChainWord rest L)

theorem cChain_good (blocks : List (List Bool)) {L : List Nat} (hi : GoodWord L) :
    GoodWord (cChainWord blocks L) := by
  induction blocks with
  | nil => exact hi
  | cons bs rest ih => exact cLayer_good bs ih

def cDemand : List (List Bool) → Nat → Nat
  | [],r => r
  | bs::rest,r => cDemand rest (2*((bval bs+r)/2^bs.length))

def cCost : List (List Bool) → Nat → Nat
  | [],_ => 0
  | bs::rest,r =>
    let q := (bval bs+r)/2^bs.length
    15*r+2*q+cCost rest (2*q)

def cPop : List (List Bool) → Nat
  | [] => 0
  | bs::rest => pop bs+cPop rest

inductive CRecoveryUpdate : List (List Bool) → Nat → List (List Bool) → Prop where
  | nil (r : Nat) : CRecoveryUpdate [] r []
  | cons {bs cs blocks blocks' r} : cs.length=bs.length →
      bval cs=(bval bs+r)%2^bs.length →
      CRecoveryUpdate blocks (2*((bval bs+r)/2^bs.length)) blocks' →
      CRecoveryUpdate (bs::blocks) r (cs::blocks')

theorem CRecoveryUpdate.same_length {blocks blocks' r}
    (h : CRecoveryUpdate blocks r blocks') : blocks'.length=blocks.length := by
  induction h <;> simp_all

theorem cChain_range (blocks : List (List Bool)) (r : Nat) {k L M}
    (ht : NormIter Reply.c (cDemand blocks r) k L M) (hi : GoodWord L) :
    ∃ blocks' K, CRecoveryUpdate blocks r blocks' ∧
      K+10*cPop blocks'=cCost blocks r+10*cPop blocks+k ∧
      NormIter Reply.c r K (cChainWord blocks L) (cChainWord blocks' M) := by
  induction blocks generalizing r k L M with
  | nil => exact ⟨[],k,.nil _,by simp [cCost,cPop],ht⟩
  | cons bs rest ih =>
    obtain ⟨rest',k1,hu,hk,h1⟩ := ih (2*((bval bs+r)/2^bs.length)) ht hi
    obtain ⟨cs,K,hl,hv,hc,h2⟩ := cLayer_range_div r bs h1 (cChain_good rest hi)
    refine ⟨cs::rest',K,.cons hl hv hu,?_,h2⟩
    simp only [cPop,cCost,Nat.mul_add]
    omega

theorem cChain_binary_range (blocks : List (List Bool)) (r : Nat) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T)
    (hfit : bval bs+cDemand blocks r<2^bs.length) :
    ∃ blocks' cs K, CRecoveryUpdate blocks r blocks' ∧ cs.length=bs.length ∧
      bval cs=bval bs+cDemand blocks r ∧
      K+10*(cPop blocks'+pop cs)=cCost blocks r+15*cDemand blocks r+10*(cPop blocks+pop bs) ∧
      NormIter Reply.c r K (cChainWord blocks (bitsL bs++T)) (cChainWord blocks' (bitsL cs++T)) := by
  obtain ⟨cs,k,hl,hv,hk,h1⟩ := binary_norm_range (cDemand blocks r) bs T hT hfit
  obtain ⟨blocks',K,hu,hc,h2⟩ := cChain_range blocks r h1 (good_append (bits_good bs) hT)
  exact ⟨blocks',cs,K,hu,hl,hv,by omega,h2⟩

/-- Worst-case requests cannot more than double at one recovery layer,
even when the layer is already at maximum phase. -/
theorem cDemand_le (blocks : List (List Bool)) (r : Nat) :
    cDemand blocks r ≤ 2^blocks.length*r := by
  induction blocks generalizing r with
  | nil => simp [cDemand]
  | cons bs rest ih =>
    let p := 2^bs.length
    have hp : 0<p := Nat.pow_pos (by decide)
    have hx : bval bs<p := bval_bound bs
    have hm : r≤r*p := by
      simpa using Nat.mul_le_mul_left r (show 1≤p by omega)
    have hq : (bval bs+r)/p≤r := by
      have hh : bval bs+r<(r+1)*p := by
        rw [Nat.add_mul,Nat.one_mul]
        omega
      have H := (Nat.div_lt_iff_lt_mul hp).2 hh
      omega
    have H := ih (2*((bval bs+r)/p))
    have H' := Nat.mul_le_mul_left (2^rest.length)
      (show 2*((bval bs+r)/p)≤2*r by omega)
    simp only [cDemand,List.length_cons,Nat.pow_succ]
    change cDemand rest (2*((bval bs+r)/p)) ≤ (2^rest.length*2)*r
    rw [Nat.mul_assoc]
    exact Nat.le_trans H H'

/-- Conservative cumulative demand while new zero-valued layers are
prepended after each two-C recovery operation. -/
def recoveryBudget (depth : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^(depth+1)+recoveryBudget (depth+1) n

theorem recoveryBudget_closed (depth n : Nat) :
    recoveryBudget depth n+2^(depth+1)=2^(depth+n+1) := by
  induction n generalizing depth with
  | zero => simp [recoveryBudget]
  | succ n ih =>
    have H := ih (depth+1)
    rw [show depth+1+n+1=depth+(n+1)+1 by omega] at H
    rw [show depth+1+1=depth+2 by omega,Nat.pow_succ] at H
    simp only [recoveryBudget]
    omega

def recoveryWord : List Nat → List Nat
  | [] => []
  | j::js => (pairs 1 1 (j+1)++[0])++recoveryWord js

/-- Process an arbitrary sequence of even-ones pending tokens with a
sufficient remaining bottom capacity. Each token installs one new
zero-valued layer; earlier layers evolve by exact C-normalizations. -/
theorem C0_recover_chain (js : List Nat) (blocks : List (List Bool))
    (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (hfit : bval bs+recoveryBudget blocks.length js.length<2^bs.length) :
    ∃ blocks' cs K, blocks'.length=blocks.length+js.length ∧
      cs.length=bs.length ∧ bval cs≤bval bs+recoveryBudget blocks.length js.length ∧
      Feed K ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩ (recoveryWord js)
        ⟨C,cChainWord blocks' (bitsL cs++T),[0]⟩ := by
  induction js generalizing blocks bs with
  | nil =>
    exact ⟨blocks,bs,0,by simp,rfl,by simp [recoveryBudget],.nil _⟩
  | cons j js ih =>
    have hb := cDemand_le blocks 2
    rw [← Nat.pow_succ] at hb
    simp only [List.length_cons,recoveryBudget] at hfit
    obtain ⟨us,ds,k,hu,hl,hv,hk,ht⟩ :=
      cChain_binary_range blocks 2 bs T hT (by omega)
    have hg := cChain_good blocks (good_append (bits_good bs) hT)
    let blocks1 := List.replicate j false::us
    have hn : blocks1.length=blocks.length+1 := by
      simp [blocks1,hu.same_length]
    have h1 := C0_recover_ones j ht.tail hg
    have h1' : Feed (13+6*j+k) ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩
        (pairs 1 1 (j+1)++[0]) ⟨C,cChainWord blocks1 (bitsL ds++T),[0]⟩ := by
      simpa only [blocks1,cChainWord,cLayer,bits_zeros] using h1
    have hf : bval ds+recoveryBudget blocks1.length js.length<2^ds.length := by
      rw [hn,hl,hv]
      omega
    obtain ⟨vs,es,c,hn',hl',hv',h2⟩ := ih blocks1 ds hf
    refine ⟨vs,es,(13+6*j+k)+c,by rw [hn',hn]; simp; omega,
      by omega,?_,h1'.append h2⟩
    rw [hn] at hv'
    simp only [List.length_cons,recoveryBudget]
    omega

/-- An entire sequence of pending ones tokens, followed by its first
doubler token, is recovered to F2. The same capacity inequality covers
all intervening wraps of every recovery layer. -/
theorem C0_recover_chain_first (js : List Nat) (blocks : List (List Bool))
    (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (hfit : bval bs+recoveryBudget blocks.length js.length+
      2^(blocks.length+js.length+1)<2^bs.length) :
    ∃ blocks' cs K, blocks'.length=blocks.length+js.length ∧
      cs.length=bs.length ∧ bval cs≤bval bs+recoveryBudget blocks.length js.length+
        2^(blocks.length+js.length+1) ∧
      Feed K ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩ (recoveryWord js++[1,2])
        ⟨F,1::cChainWord blocks' (bitsL cs++T),[2]⟩ := by
  obtain ⟨us,ds,k,hn,hl,hv,h1⟩ :=
    C0_recover_chain js blocks bs T hT (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit)
  have hb := cDemand_le us 2
  rw [← Nat.pow_succ,hn] at hb
  obtain ⟨vs,es,c,hu,hl',hv',hc,ht⟩ :=
    cChain_binary_range us 2 ds T hT (by rw [hl]; omega)
  have h2 := C0_recover_first ht.tail (cChain_good us (good_append (bits_good ds) hT))
  exact ⟨vs,es,k+(11+c),by rw [hu.same_length,hn],by omega,by omega,h1.append h2⟩

/-- Immediately after an even-bottom overflow, every all-ones prefix of
the pending token stack of length t is safe if the expanded bottom
has at least t+1 bits. No bound on token widths is required. -/
theorem fresh_recover_chain (W : Nat) (js : List Nat) (hW : js.length+1≤W) :
    ∃ blocks cs K, blocks.length=js.length ∧ cs.length=W ∧
      bval cs+2≤2^(js.length+1) ∧
      Feed K ⟨C,List.replicate W 4,[0]⟩ (recoveryWord js)
        ⟨C,cChainWord blocks (bitsL cs),[0]⟩ := by
  let bs := List.replicate W false
  have hb := recoveryBudget_closed 0 js.length
  simp only [Nat.zero_add] at hb
  have hpow : 2^(js.length+1)≤2^W := Nat.pow_le_pow_right (by decide) hW
  have hf : bval bs+recoveryBudget ([] : List (List Bool)).length js.length<2^bs.length := by
    simp only [bs,List.length_replicate,List.length_nil,bval_zeros,Nat.zero_add]
    omega
  obtain ⟨blocks,cs,K,hn,hl,hv,h⟩ := C0_recover_chain js [] bs [] (by simp [GoodWord]) hf
  refine ⟨blocks,cs,K,by simpa using hn,by simpa [bs] using hl,?_,?_⟩
  · simp only [bs,bval_zeros,List.length_nil,Nat.zero_add] at hv
    omega
  · simpa only [cChainWord,List.append_nil,bs,bits_zeros] using h

/-- All the even-ones prefix and its first 12 token are safe if the
expanded bottom is at least two bits wider than that prefix length. -/
theorem fresh_recover_chain_first (W : Nat) (js : List Nat) (hW : js.length+2≤W) :
    ∃ blocks cs K, blocks.length=js.length ∧ cs.length=W ∧
      bval cs+2≤2^(js.length+2) ∧
      Feed K ⟨C,List.replicate W 4,[0]⟩ (recoveryWord js++[1,2])
        ⟨F,1::cChainWord blocks (bitsL cs),[2]⟩ := by
  let bs := List.replicate W false
  have hb := recoveryBudget_closed 0 js.length
  simp only [Nat.zero_add] at hb
  have hpow : 2^(js.length+2)≤2^W := Nat.pow_le_pow_right (by decide) hW
  rw [show js.length+2=(js.length+1)+1 by omega,Nat.pow_succ] at hpow
  have hf : bval bs+recoveryBudget ([] : List (List Bool)).length js.length+
      2^(([] : List (List Bool)).length+js.length+1)<2^bs.length := by
    simp only [bs,List.length_replicate,List.length_nil,bval_zeros,Nat.zero_add]
    omega
  obtain ⟨blocks,cs,K,hn,hl,hv,h⟩ :=
    C0_recover_chain_first js [] bs [] (by simp [GoodWord]) hf
  refine ⟨blocks,cs,K,by simpa using hn,by simpa [bs] using hl,?_,?_⟩
  · simp only [bs,bval_zeros,List.length_nil,Nat.zero_add] at hv
    rw [show js.length+2=(js.length+1)+1 by omega,Nat.pow_succ]
    omega
  · simpa only [cChainWord,List.append_nil,bs,bits_zeros] using h

#print axioms cLayer_range
#print axioms cChain_range
#print axioms cChain_binary_range
#print axioms cDemand_le
#print axioms recoveryBudget_closed
#print axioms C0_recover_chain
#print axioms C0_recover_chain_first
#print axioms fresh_recover_chain
#print axioms fresh_recover_chain_first

end H013Separator
