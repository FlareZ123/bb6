import H013FRecovery

namespace H013Separator
open Mode

/-- An even C layer is a doubler at width zero, and otherwise an
ordinary F counter with the fixed low zero removed. -/
def EvenBlocks : List (List Bool) → Prop
  | [] => True
  | bs::rest => bval bs%2=0 ∧ EvenBlocks rest

def cLift : List (List Bool) → List ExtendedFrame
  | [] => []
  | []::rest => .double::cLift rest
  | (_::bs)::rest => .counter bs::cLift rest

theorem cLift_word (blocks : List (List Bool)) (L : List Nat)
    (he : EvenBlocks blocks) :
    1::cChainWord blocks L=extendedWord (cLift blocks) (1::L) := by
  induction blocks with
  | nil => rfl
  | cons bs rest ih =>
    obtain ⟨hb,hr⟩ := he
    cases bs with
    | nil =>
      simp only [cChainWord,cLayer,bitsL,List.nil_append,cLift,extendedWord]
      rw [ih hr]
    | cons b bs =>
      cases b with
      | true => simp [bval] at hb
      | false =>
        simp only [cChainWord,cLayer,bitsL,List.cons_append,cLift,extendedWord,counterBlock]
        rw [ih hr]

private theorem cHalf_div (bs : List Bool) (r : Nat) :
    (bval (false::bs)+2*r)/2^(false::bs).length=(bval bs+r)/2^bs.length := by
  simp only [bval,Bool.false_eq_true,ite_false,Nat.zero_add,List.length_cons,Nat.pow_succ]
  rw [← Nat.mul_add,Nat.mul_comm (2^bs.length) 2,Nat.mul_div_mul_left _ _ (by decide : 0<2)]

private theorem cHalf_mod (bs : List Bool) (r : Nat) :
    (bval (false::bs)+2*r)%2^(false::bs).length=2*((bval bs+r)%2^bs.length) := by
  simp only [bval,Bool.false_eq_true,ite_false,Nat.zero_add,List.length_cons,Nat.pow_succ]
  rw [← Nat.mul_add,Nat.mul_comm (2^bs.length) 2,Nat.mul_mod_mul_left]

theorem cLift_demand (blocks : List (List Bool)) (r : Nat)
    (he : EvenBlocks blocks) :
    cDemand blocks (2*r)=2*extendedDemand (cLift blocks) r := by
  induction blocks generalizing r with
  | nil => rfl
  | cons bs rest ih =>
    obtain ⟨hb,hr⟩ := he
    cases bs with
    | nil =>
      change cDemand rest (2*((bval []+2*r)/2^([] : List Bool).length)) =
        2*extendedDemand (cLift rest) (2*r)
      simpa [bval] using ih (2*r) hr
    | cons b bs =>
      cases b with
      | true => simp [bval] at hb
      | false =>
        change cDemand rest (2*((bval (false::bs)+2*r)/2^(false::bs).length)) =
          2*extendedDemand (cLift rest) ((bval bs+r)/2^bs.length)
        rw [cHalf_div]
        exact ih _ hr

/-- Updating an even recovery chain by an even request count is exactly
the ordinary radix update of its lifted word. -/
theorem CRecoveryUpdate.lift_even {blocks blocks' r}
    (hu : CRecoveryUpdate blocks (2*r) blocks') (he : EvenBlocks blocks) :
    EvenBlocks blocks' ∧ ExtendedUpdate (cLift blocks) r (cLift blocks') := by
  induction blocks generalizing blocks' r with
  | nil =>
    cases hu
    exact ⟨trivial,.nil _⟩
  | cons bs rest ih =>
    obtain ⟨hb,hr⟩ := he
    cases hu with
    | @cons _ cs _ rest' _ hl hv hu =>
      cases bs with
      | nil =>
        have hc : cs=[] := List.length_eq_zero_iff.mp hl
        subst cs
        have hrec : CRecoveryUpdate rest (2*(2*r)) rest' := by
          simpa [bval] using hu
        obtain ⟨he',hp⟩ := ih hrec hr
        exact ⟨⟨rfl,he'⟩,.double hp⟩
      | cons b bs =>
        cases b with
        | true => simp [bval] at hb
        | false =>
          rw [cHalf_div] at hu
          rw [cHalf_mod] at hv
          cases cs with
          | nil => simp at hl
          | cons c cs =>
            cases c with
            | true => simp [bval] at hv; omega
            | false =>
              have hl' : cs.length=bs.length := by simpa using hl
              have hv' : bval cs=(bval bs+r)%2^bs.length := by simp [bval] at hv; omega
              obtain ⟨he',hp⟩ := ih hu hr
              refine ⟨⟨by simp [bval],he'⟩,.counter hl' hv' hp⟩

/-- Recovering two C calls on an even C network spends precisely one
unit of the lifted F capacity, and preserves its even representation. -/
theorem cLift_advance (blocks : List (List Bool)) (r : Nat) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) (he : EvenBlocks blocks)
    (hfit : r≤extendedSafeLimit (cLift blocks) bs) :
    ∃ blocks' cs K, EvenBlocks blocks' ∧ cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      r+extendedSize (cLift blocks') cs=extendedSize (cLift blocks) bs ∧
      NormIter Reply.c (2*r) K (cChainWord blocks (bitsL bs++T))
        (cChainWord blocks' (bitsL cs++T)) := by
  have hf := (extendedSafeLimit_iff (cLift blocks) bs r).2 hfit
  have hd := cLift_demand blocks r he
  obtain ⟨blocks',cs,K,hu,hl,hv,hk,hpath⟩ :=
    cChain_binary_range blocks (2*r) bs T hT (by rw [hd]; exact hf)
  obtain ⟨he',hp⟩ := hu.lift_even he
  rw [hd] at hv
  have hs := hp.capacity_sub hl hv
  exact ⟨blocks',cs,K,he',hl,by omega,by unfold extendedSize; omega,hpath⟩

/-- The budget before the first doubler token is sharper than a depth
bound: each C0 token debits exactly one lifted F call, then restores
either a zero counter or a doubler. -/
inductive CPrefixToken where
  | counter (n : Nat)
  | second

def CPrefixToken.word : CPrefixToken → List Nat
  | .counter n => pairs 1 1 (n+2)++[0]
  | .second => [1,1,0]

def cPrefixSize : List CPrefixToken → Nat → Nat
  | [],s => s
  | .counter n::rest,s => cPrefixSize rest (2^n*(s-1))
  | .second::rest,s => cPrefixSize rest (s/2)

theorem cPrefixSize_zero (ts : List CPrefixToken) : cPrefixSize ts 0=0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [cPrefixSize,ih]

theorem C0_recover_prefix (ts : List CPrefixToken) (blocks : List (List Bool))
    (bs : List Bool) (T : List Nat) (hT : GoodWord T) (he : EvenBlocks blocks)
    (hfit : 0<cPrefixSize ts (extendedSize (cLift blocks) bs)) :
    ∃ blocks' cs K, EvenBlocks blocks' ∧ cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      extendedSize (cLift blocks') cs=cPrefixSize ts (extendedSize (cLift blocks) bs) ∧
      Feed K ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩
        (ts.map CPrefixToken.word).flatten
        ⟨C,cChainWord blocks' (bitsL cs++T),[0]⟩ := by
  induction ts generalizing blocks bs with
  | nil => exact ⟨blocks,bs,0,he,rfl,rfl,rfl,.nil _⟩
  | cons tok rest ih =>
    have hsize : 2≤extendedSize (cLift blocks) bs := by
      by_cases h : 2≤extendedSize (cLift blocks) bs
      · exact h
      · have hz : extendedSize (cLift blocks) bs-1=0 := by omega
        have hz' : extendedSize (cLift blocks) bs/2=0 := by omega
        cases tok <;> simp [cPrefixSize,hz,hz',cPrefixSize_zero] at hfit
    obtain ⟨us,ds,k,he',hl,hv,hs,ht⟩ := cLift_advance blocks 1 bs T hT he (by unfold extendedSize at hsize; omega)
    have hg := cChain_good blocks (good_append (bits_good bs) hT)
    cases tok with
    | counter n =>
      let us' := (false::List.replicate n false)::us
      have hb : EvenBlocks us' := ⟨by simp [bval],he'⟩
      have hcap := extendedSize_counter (List.replicate n false) (cLift us) ds
      simp only [bval_zeros,Nat.add_zero,List.length_replicate] at hcap
      have hcap' : extendedSize (cLift us') ds=2^n*(extendedSize (cLift blocks) bs-1) := by
        change extendedSize (.counter (List.replicate n false)::cLift us) ds=_
        rw [hcap,show extendedSize (cLift blocks) bs-1=extendedSize (cLift us) ds by omega]
      have h1 := C0_recover_ones (n+1) ht.tail hg
      have h1' : Feed (13+6*(n+1)+k) ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩
          (CPrefixToken.counter n).word ⟨C,cChainWord us' (bitsL ds++T),[0]⟩ := by
        simpa [CPrefixToken.word,us',cChainWord,cLayer,bitsL,bits_zeros,List.replicate_succ] using h1
      obtain ⟨vs,es,K,hb',hl',hv',hc,h2⟩ := ih us' ds hb
        (by simpa [hcap',cPrefixSize] using hfit)
      exact ⟨vs,es,_,hb',by omega,by omega,by simpa [hcap',cPrefixSize] using hc,
        by simpa using h1'.append h2⟩
    | second =>
      let us' := ([] : List Bool)::us
      have hb : EvenBlocks us' := ⟨rfl,he'⟩
      have hcap : extendedSize (cLift us') ds=extendedSize (cLift blocks) bs/2 := by
        change extendedSize (.double::cLift us) ds=_
        rw [extendedSize_double]
        omega
      have h1 := C0_recover_ones 0 ht.tail hg
      have h1' : Feed (13+k) ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩
          CPrefixToken.second.word ⟨C,cChainWord us' (bitsL ds++T),[0]⟩ := by
        simpa [CPrefixToken.word,us',cChainWord,cLayer,bitsL,pairs] using h1
      obtain ⟨vs,es,K,hb',hl',hv',hc,h2⟩ := ih us' ds hb
        (by simpa [hcap,cPrefixSize] using hfit)
      exact ⟨vs,es,_,hb',by omega,by omega,by simpa [hcap,cPrefixSize] using hc,
        by simpa using h1'.append h2⟩

/-- First-child recovery exits C0 and exposes the ordinary lifted F
network with a pending 2. It consumes exactly one unit of capacity. -/
theorem C0_recover_first_lift (blocks : List (List Bool))
    (bs : List Bool) (T : List Nat) (hT : GoodWord T) (he : EvenBlocks blocks)
    (hfit : 2≤extendedSize (cLift blocks) bs) :
    ∃ frames cs K, cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      extendedSize frames cs+1=extendedSize (cLift blocks) bs ∧
      Feed K ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩ [1,2]
        ⟨F,extendedWord frames (1::(bitsL cs++T)),[2]⟩ := by
  obtain ⟨us,cs,k,he',hl,hv,hs,h⟩ := cLift_advance blocks 1 bs T hT he
    (by unfold extendedSize at hfit; omega)
  have hg := cChain_good blocks (good_append (bits_good bs) hT)
  have H := C0_recover_first h.tail hg
  rw [cLift_word us _ he'] at H
  exact ⟨cLift us,cs,11+k,hl,hv,by omega,H⟩

#print axioms cLift_word
#print axioms cLift_demand
#print axioms CRecoveryUpdate.lift_even
#print axioms cLift_advance
#print axioms C0_recover_prefix
#print axioms C0_recover_first_lift

end H013Separator
