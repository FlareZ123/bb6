import H013RecoveryBridge

namespace H013Separator
open Mode

/-- Two successful C calls suffice for every sealed continuation.
The result extends the first binary layer, rather than installing a
new separator. The far tail is untouched except by the two calls. -/
theorem C0_recover_sealed (n : Nat) {k L M} (ht : TailRun [Reply.c,Reply.c] k L M)
    (hi : GoodWord L) :
    Feed (18+6*n+k) ⟨C,L,[0]⟩ (ExtendedToken.sealed n).word
      ⟨C,List.replicate (n+2) 4++M,[0]⟩ := by
  have hc : CtxRun 18 ⟨C,[],[0,2,1,1]⟩ [Reply.c,Reply.c] ⟨C,[4,4],[]⟩ :=
    ctxEval_sound (fuel := 50) (by decide +kernel)
  have H : OpenRun (18+k) ⟨C,L,[0,2,1,1]⟩ ⟨C,4::4::M,[]⟩ := by
    simpa [frame] using hc.sound (by simp [Inv,GoodWord]) ht hi
  have H' := H.then_offer (show Inv ⟨C,L,[0,2,1,1]⟩ from ⟨by simp,hi⟩)
    (pairs 1 1 n++[0]) (by simpa [offer] using C_ones_to_C0 n (4::4::M))
  have hp : ∀ j : Nat, pairs 1 1 j=List.replicate (2*j) 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp [pairs,ih,Nat.mul_succ,List.replicate_succ]
  have hl : List.replicate n 4++4::4::M=List.replicate (n+2) 4++M := by
    rw [List.replicate_succ',List.replicate_succ']
    simp [List.append_assoc]
  rw [hl,show 18+k+6*n=18+6*n+k by omega] at H'
  have H'' : OpenRun (18+6*n+k) (offer ⟨C,L,[0]⟩ (ExtendedToken.sealed n).word)
      ⟨C,List.replicate (n+2) 4++M,[0]⟩ := by
    simpa [offer,ExtendedToken.word,hp,Nat.mul_add,List.replicate_succ,
      List.replicate_succ',List.append_assoc] using H'
  exact Feed.complete H'' ⟨by simp,hi⟩ (by simp) (Or.inl (by simp [Frontier]))

/-- A pass token after a C0 overflow exposes an E frontier, not an
ordinary F network. This is the separate continuation boundary. -/
theorem C0_recover_pass {k L M} (ht : TailRun [Reply.c,Reply.c] k L M)
    (hi : GoodWord L) :
    Feed (19+k) ⟨C,L,[0]⟩ ExtendedToken.pass.word ⟨E,1::4::M,[]⟩ := by
  have hc : CtxRun 19 ⟨C,[],[0,2,1,2]⟩ [Reply.c,Reply.c] ⟨E,[1,4],[]⟩ :=
    ctxEval_sound (fuel := 50) (by decide +kernel)
  have H : OpenRun (19+k) (offer ⟨C,L,[0]⟩ ExtendedToken.pass.word) ⟨E,1::4::M,[]⟩ := by
    simpa [frame,offer,ExtendedToken.word] using hc.sound (by simp [Inv,GoodWord]) ht hi
  exact Feed.complete H ⟨by simp,hi⟩ (by simp) (Or.inl (by simp [Frontier]))

/-- F2 plus sealed token produces a transient marker ending in digit
2. It must not be misidentified as an ordinary/sealed F counter. -/
theorem F2_recover_sealed (n : Nat) (L : List Nat) (hi : GoodWord L) :
    Feed (13+6*n) ⟨F,L,[2]⟩ (ExtendedToken.sealed n).word
      ⟨F,1::(List.replicate (n+1) 4++2::L),[]⟩ := by
  have hp : ∀ j : Nat, pairs 1 1 j=List.replicate (2*j) 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp [pairs,ih,Nat.mul_succ,List.replicate_succ]
  have h := C_odd_ones_F n (4::2::L)
  have h' : OpenRun (6+(2+(5+6*n)))
      ⟨F,L,[2,2,1]++(pairs 1 1 n++[1,0])⟩
      ⟨F,1::(List.replicate n 4++4::2::L),[]⟩ :=
    .step (k := 6) (t := ⟨E,2::L,1::(pairs 1 1 n++[1,0])⟩)
      (by simp [Frontier]) rfl (.step (k := 2) (by simp [Frontier]) rfl h)
  have hu : pairs 1 1 n++[1,0]=1::(pairs 1 1 n++[0]) := by
    rw [hp]
    calc
      List.replicate (2*n) 1++[1,0] = (List.replicate (2*n) 1++[1])++[0] := by simp
      _ = List.replicate (2*n+1) 1++[0] := by rw [List.replicate_succ']
      _ = 1::(List.replicate (2*n) 1++[0]) := by simp [List.replicate_succ]
  have hl : List.replicate n 4++4::2::L=List.replicate (n+1) 4++2::L := by
    rw [List.replicate_succ']
    simp [List.append_assoc]
  rw [hu,hl,show 6+(2+(5+6*n))=13+6*n by omega] at h'
  have H : OpenRun (13+6*n) (offer ⟨F,L,[2]⟩ (ExtendedToken.sealed n).word)
      ⟨F,1::(List.replicate (n+1) 4++2::L),[]⟩ := by
    simpa [offer,ExtendedToken.word,hp,Nat.mul_add,List.replicate_succ,
      List.replicate_succ',List.append_assoc] using h'
  exact Feed.complete H ⟨by simp,hi⟩ (by simp) (Or.inl (by simp [Frontier]))

theorem F2_recover_pass (L : List Nat) (hi : GoodWord L) :
    Feed 23 ⟨F,L,[2]⟩ ExtendedToken.pass.word ⟨F,1::0::0::2::L,[]⟩ := by
  have hc : CtxRun 23 ⟨F,[],[2,2,1,2]⟩ [] ⟨F,[1,0,0,2],[]⟩ :=
    ctxEval_sound (fuel := 50) (by decide +kernel)
  have H : OpenRun 23 (offer ⟨F,L,[2]⟩ ExtendedToken.pass.word) ⟨F,1::0::0::2::L,[]⟩ := by
    simpa [frame,offer,ExtendedToken.word] using hc.sound (by simp [Inv,GoodWord]) (TailRun.nil L) hi
  exact Feed.complete H ⟨by simp,hi⟩ (by simp) (Or.inl (by simp [Frontier]))

/-- Exact positive capacity in *individual C calls* (not pairs).
This removes the lost parity bit when a zero-width layer is padded. -/
def cSize : List (List Bool) → List Bool → Nat
  | [],bs => 2^bs.length-bval bs
  | xs::rest,bs => 2^xs.length*((cSize rest bs+1)/2)-bval xs

theorem cSize_iff (blocks : List (List Bool)) (bs : List Bool) (r : Nat) :
    r<cSize blocks bs ↔ bval bs+cDemand blocks r<2^bs.length := by
  induction blocks generalizing r with
  | nil => simp only [cSize,cDemand]; omega
  | cons xs rest ih =>
    simp only [cSize,cDemand]
    rw [← ih]
    have hp : 0<2^xs.length := Nat.pow_pos (by decide)
    have h : 2*((bval xs+r)/2^xs.length)<cSize rest bs ↔
        (bval xs+r)/2^xs.length<(cSize rest bs+1)/2 := by omega
    rw [h,Nat.div_lt_iff_lt_mul hp,Nat.mul_comm ((cSize rest bs+1)/2)]
    omega

theorem CRecoveryUpdate.demand_add {blocks blocks' r}
    (hu : CRecoveryUpdate blocks r blocks') (s : Nat) :
    cDemand blocks (r+s)=cDemand blocks r+cDemand blocks' s := by
  induction hu generalizing s with
  | nil r => simp [cDemand]
  | @cons xs ys rest rest' r hl hv hu ih =>
    simp only [cDemand]
    have he : (bval xs+(r+s))/2^xs.length =
        (bval xs+r)/2^xs.length+(bval ys+s)/2^ys.length := by
      rw [hl,hv]
      have hd := Nat.div_add_mod (bval xs+r) (2^xs.length)
      have hh : bval xs+(r+s) =
          ((bval xs+r)%2^xs.length+s)+2^xs.length*((bval xs+r)/2^xs.length) := by omega
      rw [hh,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.add_comm]
    rw [he,Nat.mul_add,ih]

theorem cSize_pos (blocks : List (List Bool)) (bs : List Bool) : 0<cSize blocks bs := by
  induction blocks with
  | nil => have h := bval_bound bs; simp only [cSize]; omega
  | cons xs rest ih =>
    have h := bval_bound xs
    have H := Nat.mul_le_mul_left (2^xs.length) (show 1≤(cSize rest bs+1)/2 by omega)
    simp only [Nat.mul_one] at H
    simp only [cSize]
    omega

theorem CRecoveryUpdate.size_sub {blocks blocks' r bs cs}
    (hu : CRecoveryUpdate blocks r blocks') (hl : cs.length=bs.length)
    (hv : bval cs=bval bs+cDemand blocks r) :
    r+cSize blocks' cs=cSize blocks bs := by
  have h (s : Nat) : s<cSize blocks' cs ↔ r+s<cSize blocks bs := by
    rw [cSize_iff,cSize_iff,hl,hv,hu.demand_add]
    omega
  have ha := (h (cSize blocks' cs)).2
  have hb := (h (cSize blocks' cs-1)).1 (by have hp := cSize_pos blocks' cs; omega)
  omega

/-- Inserting zero bits at the front of the current C word pads its
outermost layer (or its bottom if no layer exists). -/
def cPadBlocks (n : Nat) : List (List Bool) → List (List Bool)
  | [] => []
  | xs::rest => (List.replicate n false++xs)::rest

def cPadBottom (n : Nat) (blocks : List (List Bool)) (bs : List Bool) : List Bool :=
  match blocks with
  | [] => List.replicate n false++bs
  | _::_ => bs

private theorem bval_pad (n : Nat) (bs : List Bool) :
    bval (List.replicate n false++bs)=2^n*bval bs := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,bval,show false.toNat=0 from rfl,Nat.zero_add,ih,Nat.pow_succ]
    ac_rfl

private theorem bitsL_pad (n : Nat) (bs : List Bool) :
    bitsL (List.replicate n false++bs)=List.replicate n 4++bitsL bs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,bitsL,ih]

theorem cPad_word (n : Nat) (blocks : List (List Bool)) (bs : List Bool) (T : List Nat) :
    cChainWord (cPadBlocks n blocks) (bitsL (cPadBottom n blocks bs)++T)=
      List.replicate n 4++cChainWord blocks (bitsL bs++T) := by
  cases blocks <;> simp [cPadBlocks,cPadBottom,cChainWord,cLayer,bitsL_pad,List.append_assoc]

theorem cPad_size (n : Nat) (blocks : List (List Bool)) (bs : List Bool) :
    cSize (cPadBlocks n blocks) (cPadBottom n blocks bs)=2^n*cSize blocks bs := by
  cases blocks with
  | nil =>
    simp [cPadBlocks,cPadBottom,cSize,bval_pad,Nat.pow_add,← Nat.mul_sub_left_distrib]
  | cons xs rest =>
    simp only [cPadBlocks,cPadBottom,cSize,List.length_append,
      List.length_replicate,bval_pad,Nat.pow_add]
    rw [Nat.mul_assoc,← Nat.mul_sub_left_distrib]

/-- Every mixed token staying in C0 acts on one exact scalar.
Ordinary and second restore a new separator; sealed pads instead.
The zero branch records failure of the sufficient capacity test. -/
inductive CMixToken where
  | counter (n : Nat)
  | second
  | sealed (n : Nat)

def CMixToken.word : CMixToken → List Nat
  | .counter n => pairs 1 1 (n+2)++[0]
  | .second => [1,1,0]
  | .sealed n => (ExtendedToken.sealed n).word

def CMixToken.size (tok : CMixToken) (s : Nat) : Nat :=
  if s≤2 then 0 else
    match tok with
    | .counter n => 2^(n+1)*((s-1)/2)
    | .second => (s-1)/2
    | .sealed n => 2^(n+2)*(s-2)

def cMixSize : List CMixToken → Nat → Nat
  | [],s => s
  | t::ts,s => cMixSize ts (t.size s)

theorem cMixSize_zero (ts : List CMixToken) : cMixSize ts 0=0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [cMixSize,CMixToken.size,ih]

theorem cPad_even (n : Nat) (blocks : List (List Bool)) (he : EvenBlocks blocks) :
    EvenBlocks (cPadBlocks n blocks) := by
  cases blocks with
  | nil => trivial
  | cons xs rest =>
    obtain ⟨hx,hr⟩ := he
    cases n with
    | zero => exact ⟨hx,hr⟩
    | succ n => exact ⟨by simp [List.replicate_succ,bval],hr⟩

theorem cPad_bottom_even (n : Nat) (blocks : List (List Bool)) (bs : List Bool)
    (he : bval bs%2=0) :
    bval (cPadBottom n blocks bs)%2=0 := by
  cases blocks with
  | nil =>
    cases n with
    | zero => exact he
    | succ n => simp [cPadBottom,List.replicate_succ,bval]
  | cons xs rest => exact he

theorem C0_recover_mixed (ts : List CMixToken) (blocks : List (List Bool))
    (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (hfit : 0<cMixSize ts (cSize blocks bs)) :
    ∃ blocks' cs K, cSize blocks' cs=cMixSize ts (cSize blocks bs) ∧
      (EvenBlocks blocks → EvenBlocks blocks') ∧
      (bval bs%2=0 → bval cs%2=0) ∧
      Feed K ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩
        (ts.map CMixToken.word).flatten
        ⟨C,cChainWord blocks' (bitsL cs++T),[0]⟩ := by
  induction ts generalizing blocks bs with
  | nil => exact ⟨blocks,bs,0,rfl,id,id,.nil _⟩
  | cons tok rest ih =>
    have hs : 2<cSize blocks bs := by
      by_cases h : cSize blocks bs≤2
      · simp [cMixSize,CMixToken.size,h,cMixSize_zero] at hfit
      · omega
    obtain ⟨us,ds,k,hu,hl,hv,hk,ht⟩ :=
      cChain_binary_range blocks 2 bs T hT ((cSize_iff blocks bs 2).1 hs)
    have hsub := hu.size_sub hl hv
    have hg := cChain_good blocks (good_append (bits_good bs) hT)
    have he (h : EvenBlocks blocks) : EvenBlocks us :=
      (hu.lift_even (r := 1) h).1
    have hep (h : bval bs%2=0) : bval ds%2=0 := by
      rw [hv]
      cases blocks with
      | nil => simp [cDemand,h]
      | cons xs rest =>
        have hd : ∀ blocks r, cDemand blocks (2*r)%2=0 := by
          intro blocks
          induction blocks with
          | nil => intro r; simp [cDemand]
          | cons xs rest ih => intro r; exact ih _
        have hh : cDemand (xs::rest) 2 % 2 = 0 := hd (xs::rest) 1
        omega
    have hstep : ∃ vs es j, cSize vs es=tok.size (cSize blocks bs) ∧
        (EvenBlocks blocks → EvenBlocks vs) ∧
        (bval bs%2=0 → bval es%2=0) ∧
        Feed j ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩ tok.word
          ⟨C,cChainWord vs (bitsL es++T),[0]⟩ := by
      cases tok with
      | counter n =>
        let vs := List.replicate (n+1) false::us
        refine ⟨vs,ds,13+6*(n+1)+k,?_,?_,hep,?_⟩
        · simp only [vs,cSize,List.length_replicate,bval_zeros,Nat.sub_zero,
            CMixToken.size,if_neg (by omega : ¬ cSize blocks bs≤2)]
          rw [show (cSize us ds+1)/2=(cSize blocks bs-1)/2 by omega]
        · intro h; exact ⟨by simp [bval_zeros],he h⟩
        · simpa only [vs,CMixToken.word,cChainWord,cLayer,bits_zeros] using
            C0_recover_ones (n+1) ht.tail hg
      | second =>
        refine ⟨[]::us,ds,13+k,?_,fun h => ⟨rfl,he h⟩,hep,?_⟩
        · simp only [cSize,List.length_nil,Nat.pow_zero,Nat.one_mul,bval,Nat.sub_zero,
            CMixToken.size,if_neg (by omega : ¬ cSize blocks bs≤2)]
          omega
        · simpa [CMixToken.word,cChainWord,cLayer,bitsL,pairs] using C0_recover_ones 0 ht.tail hg
      | sealed n =>
        refine ⟨cPadBlocks (n+2) us,cPadBottom (n+2) us ds,18+6*n+k,?_,
          fun h => cPad_even _ _ (he h),fun h => cPad_bottom_even _ _ _ (hep h),?_⟩
        · rw [cPad_size,CMixToken.size,if_neg (by omega : ¬ cSize blocks bs≤2)]
          rw [show cSize us ds=cSize blocks bs-2 by omega]
        · rw [cPad_word]
          exact C0_recover_sealed n ht.tail hg
    obtain ⟨vs,es,j,hcap,hv',hp',h1⟩ := hstep
    obtain ⟨ws,fs,m,hcap',hw',hf',h2⟩ := ih vs es (by simpa [hcap,cMixSize] using hfit)
    exact ⟨ws,fs,j+m,by simpa [hcap,cMixSize] using hcap',
      fun h => hw' (hv' h),fun h => hf' (hp' h),by simpa using h1.append h2⟩

#print axioms C0_recover_sealed
#print axioms C0_recover_pass
#print axioms F2_recover_sealed
#print axioms F2_recover_pass
#print axioms cSize_iff
#print axioms CRecoveryUpdate.size_sub
#print axioms cPad_size
#print axioms C0_recover_mixed

end H013Separator
