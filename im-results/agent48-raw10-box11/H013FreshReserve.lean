import H013ReserveBridge
import H013Transient

namespace H013Separator
open Mode

/-- Structural reserve at the ordinary nominal bottom width. Its
positivity suffices for ReserveInvariant after the extra bottom bit. -/
def freshReserve (fs : List ExtendedFrame) (bs : List Bool) : Nat :=
  reserveCapacity (fs.map ExtendedFrame.kind) (2^(bs.length-1))

theorem freshReserve_cons (f : ExtendedFrame) (fs : List ExtendedFrame) (bs : List Bool) :
    freshReserve (f::fs) bs=f.kind.reserve (freshReserve fs bs) := rfl

theorem ExtendedUpdate.freshReserve_eq {fs gs r} (h : ExtendedUpdate fs r gs)
    {bs cs : List Bool} (hl : cs.length=bs.length) :
    freshReserve gs cs=freshReserve fs bs := by
  simp [freshReserve,h.same_kind,hl]

theorem freshReserve_fresh (fs : List ExtendedFrame) (bs : List Bool)
    (hw : 0<bs.length) (h : 0<freshReserve fs bs) :
    extendedSize fs bs+freshReserve fs bs ≤
      reserveCapacity (fs.map ExtendedFrame.kind) (2^bs.length) := by
  have H := reserveCapacity_double (fs.map ExtendedFrame.kind) (bs.length-1) h
  rw [show bs.length-1+1=bs.length by omega] at H
  have hb := extendedSize_nominal fs bs hw
  unfold freshReserve at *
  omega

/-- Adding low zero bits to a C chain cannot reduce the structural
reserve. The exceptional sealed token may even replace a doubler by
a wide counter or enlarge the far bottom itself. -/
theorem cPad_freshReserve_ge (n : Nat) (blocks : List (List Bool)) (bs : List Bool)
    (hw : 0<bs.length) :
    2^n*(freshReserve (cLift blocks) bs-1) ≤
      freshReserve (cLift (cPadBlocks (n+2) blocks)) (cPadBottom (n+2) blocks bs) := by
  cases blocks with
  | nil =>
    simp only [cPadBlocks,cPadBottom,cLift,freshReserve,List.map_nil,reserveCapacity,
      List.length_append,List.length_replicate]
    rw [show n+2+bs.length-1=n+(bs.length-1+2) by omega,Nat.pow_add]
    apply Nat.mul_le_mul_left
    rw [Nat.pow_add]
    omega
  | cons xs rest =>
    cases xs with
    | nil =>
      simp only [cPadBlocks,cPadBottom,cLift,List.replicate_succ,
        List.append_nil,freshReserve_cons,ExtendedFrame.kind,FrameKind.reserve,
        List.length_cons,List.length_replicate,Nat.pow_succ]
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      omega
    | cons x xs =>
      simp only [cPadBlocks,cPadBottom,List.replicate_succ,List.cons_append,cLift,
        freshReserve_cons,ExtendedFrame.kind,FrameKind.reserve,List.length_append,
        List.length_replicate,List.length_cons,Nat.pow_add,Nat.pow_succ]
      rw [show 2^n*(2^xs.length*2)*2*(freshReserve (cLift rest) bs-1)=
        2^n*((2^xs.length*(freshReserve (cLift rest) bs-1))*2*2) by ac_rfl]
      apply Nat.mul_le_mul_left
      omega

theorem cPad_bottom_length_ge (n : Nat) (blocks : List (List Bool)) (bs : List Bool) :
    bs.length≤(cPadBottom n blocks bs).length := by
  cases blocks <;> simp [cPadBottom]


/-- Same exact C0 recovery as C0_recover_mixed, with the structural
half-bottom reserve tracked through every width-changing transformation.
The result is stronger than a bound on the immediate remaining capacity. -/
theorem C0_recover_mixed_fresh (ts : List CMixToken) (blocks : List (List Bool))
    (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (he : EvenBlocks blocks) (hb : bval bs%2=0) (hw : 0<bs.length)
    (hfit : 0<cMixSize ts (cSize blocks bs)) :
    ∃ blocks' cs K, cSize blocks' cs=cMixSize ts (cSize blocks bs) ∧
      EvenBlocks blocks' ∧ bval cs%2=0 ∧ bs.length≤cs.length ∧
      tokenReserve (ts.map CMixToken.extToken) (freshReserve (cLift blocks) bs)≤
        freshReserve (cLift blocks') cs ∧
      Feed K ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩
        (ts.map CMixToken.word).flatten
        ⟨C,cChainWord blocks' (bitsL cs++T),[0]⟩ := by
  induction ts generalizing blocks bs with
  | nil => exact ⟨blocks,bs,0,rfl,he,hb,Nat.le_refl _,Nat.le_refl _,.nil _⟩
  | cons tok rest ih =>
    have hs : 2<cSize blocks bs := by
      by_cases h : cSize blocks bs≤2
      · simp [cMixSize,CMixToken.size,h,cMixSize_zero] at hfit
      · omega
    obtain ⟨us,ds,k,hu,hl,hv,hk,ht⟩ :=
      cChain_binary_range blocks 2 bs T hT ((cSize_iff blocks bs 2).1 hs)
    have hsub := hu.size_sub hl hv
    have hg := cChain_good blocks (good_append (bits_good bs) hT)
    obtain ⟨he',hupd⟩ := hu.lift_even (r := 1) he
    have hr := hupd.freshReserve_eq hl
    have hp : bval ds%2=0 := by
      rw [hv,cLift_demand blocks 1 he]
      omega
    have hstep : ∃ vs es j, cSize vs es=tok.size (cSize blocks bs) ∧
        EvenBlocks vs ∧ bval es%2=0 ∧ bs.length≤es.length ∧
        tok.extToken.kind.reserve (freshReserve (cLift blocks) bs)≤freshReserve (cLift vs) es ∧
        Feed j ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩ tok.word
          ⟨C,cChainWord vs (bitsL es++T),[0]⟩ := by
      cases tok with
      | counter n =>
        let vs := List.replicate (n+1) false::us
        refine ⟨vs,ds,13+6*(n+1)+k,?_,⟨by simp [bval_zeros],he'⟩,hp,by omega,?_,?_⟩
        · simp only [vs,cSize,List.length_replicate,bval_zeros,Nat.sub_zero,
            CMixToken.size,if_neg (by omega : ¬ cSize blocks bs≤2)]
          rw [show (cSize us ds+1)/2=(cSize blocks bs-1)/2 by omega]
        · simp only [vs,List.replicate_succ,cLift,freshReserve_cons,
            ExtendedFrame.kind,List.length_replicate,CMixToken.extToken,ExtendedToken.kind,hr]
          exact Nat.le_refl _
        · simpa only [vs,CMixToken.word,cChainWord,cLayer,bits_zeros] using
            C0_recover_ones (n+1) ht.tail hg
      | second =>
        refine ⟨[]::us,ds,13+k,?_,⟨rfl,he'⟩,hp,by omega,?_,?_⟩
        · simp only [cSize,List.length_nil,Nat.pow_zero,Nat.one_mul,bval,Nat.sub_zero,
            CMixToken.size,if_neg (by omega : ¬ cSize blocks bs≤2)]
          omega
        · simp only [cLift,freshReserve_cons,ExtendedFrame.kind,CMixToken.extToken,
            ExtendedToken.kind,hr]
          exact Nat.le_refl _
        · simpa [CMixToken.word,cChainWord,cLayer,bitsL,pairs] using C0_recover_ones 0 ht.tail hg
      | sealed n =>
        refine ⟨cPadBlocks (n+2) us,cPadBottom (n+2) us ds,18+6*n+k,?_,
          cPad_even _ _ he',cPad_bottom_even _ _ _ hp,?_,?_,?_⟩
        · rw [cPad_size,CMixToken.size,if_neg (by omega : ¬ cSize blocks bs≤2)]
          rw [show cSize us ds=cSize blocks bs-2 by omega]
        · have hh := cPad_bottom_length_ge (n+2) us ds
          omega
        · rw [← hr]
          exact cPad_freshReserve_ge n us ds (by omega)
        · rw [cPad_word]
          exact C0_recover_sealed n ht.tail hg
    obtain ⟨vs,es,j,hcap,hev,hpv,hlv,hrv,h1⟩ := hstep
    obtain ⟨ws,fs,m,hcap',hew,hpw,hlw,hrw,h2⟩ := ih vs es hev hpv
      (by omega) (by simpa [hcap,cMixSize] using hfit)
    refine ⟨ws,fs,j+m,by simpa [hcap,cMixSize] using hcap',hew,hpw,by omega,?_,?_⟩
    · rw [List.map_cons,tokenReserve_cons]
      exact Nat.le_trans (tokenReserve_mono _ hrv) hrw
    · simpa using h1.append h2

theorem F_recover_tokens_shape (ts : List ExtendedToken) (frames : List ExtendedFrame)
    (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (hfit : 0<fRecoverySize ts (extendedSize frames bs)) :
    ∃ frames' cs K, cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      extendedSize frames' cs=fRecoverySize ts (extendedSize frames bs) ∧
      frames'.map ExtendedFrame.kind=(ts.map ExtendedToken.kind).reverse++frames.map ExtendedFrame.kind ∧
      Feed K ⟨F,extendedWord frames (1::(bitsL bs++T)),[]⟩
        (ts.map ExtendedToken.word).flatten
        ⟨F,extendedWord frames' (1::(bitsL cs++T)),[]⟩ := by
  induction ts generalizing frames bs with
  | nil => exact ⟨frames,bs,0,rfl,rfl,rfl,by simp,.nil _⟩
  | cons tok rest ih =>
    let L := extendedWord frames (1::(bitsL bs++T))
    have hg : GoodWord L := extended_good frames
      (good_append (L := [1]) (by simp [GoodWord,allowed]) (good_append (bits_good bs) hT))
    cases tok with
    | counter n =>
      let fs := ExtendedFrame.counter (List.replicate n false)::frames
      have hs := extendedSize_counter (List.replicate n false) frames bs
      simp only [bval_zeros,Nat.add_zero,List.length_replicate] at hs
      have hf : 0<fRecoverySize rest (extendedSize fs bs) := by
        simpa [fs,hs,fRecoverySize] using hfit
      obtain ⟨fs',cs,K,hl,hv,hcap,hshape,hpath⟩ := ih fs bs hf
      have h := F_token_counter n L hg
      exact ⟨fs',cs,_,hl,hv,by simpa [fs,hs,fRecoverySize] using hcap,
        by simp [hshape,fs,ExtendedFrame.kind,ExtendedToken.kind,List.reverse_cons,List.append_assoc],
        by simpa [fs,L,extendedWord] using h.append hpath⟩
    | sealed n =>
      let fs := ExtendedFrame.sealed (List.replicate n false)::frames
      have hs := extendedSize_sealed (List.replicate n false) frames bs
      simp only [bval_zeros,Nat.add_zero,List.length_replicate] at hs
      have hf : 0<fRecoverySize rest (extendedSize fs bs) := by
        simpa [fs,hs,fRecoverySize] using hfit
      obtain ⟨fs',cs,K,hl,hv,hcap,hshape,hpath⟩ := ih fs bs hf
      have h := F_token_sealed n L hg
      exact ⟨fs',cs,_,hl,hv,by simpa [fs,hs,fRecoverySize] using hcap,
        by simp [hshape,fs,ExtendedFrame.kind,ExtendedToken.kind,List.reverse_cons,List.append_assoc],
        by simpa [fs,L,extendedWord] using h.append hpath⟩
    | second =>
      let fs := ExtendedFrame.double::frames
      have hs := extendedSize_double frames bs
      have hf : 0<fRecoverySize rest (extendedSize fs bs) := by
        simpa [fs,hs,fRecoverySize] using hfit
      obtain ⟨fs',cs,K,hl,hv,hcap,hshape,hpath⟩ := ih fs bs hf
      have h := F_token_second L hg
      exact ⟨fs',cs,_,hl,hv,by simpa [fs,hs,fRecoverySize] using hcap,
        by simp [hshape,fs,ExtendedFrame.kind,ExtendedToken.kind,List.reverse_cons,List.append_assoc],
        by simpa [fs,L,extendedWord] using h.append hpath⟩
    | pass =>
      let fs := ExtendedFrame.pass::frames
      have hf : 0<fRecoverySize rest (extendedSize fs bs) := by
        simpa [fs,extendedSize_pass,fRecoverySize] using hfit
      obtain ⟨fs',cs,K,hl,hv,hcap,hshape,hpath⟩ := ih fs bs hf
      have h := F_token_pass L hg
      exact ⟨fs',cs,_,hl,hv,by simpa [fs,extendedSize_pass,fRecoverySize] using hcap,
        by simp [hshape,fs,ExtendedFrame.kind,ExtendedToken.kind,List.reverse_cons,List.append_assoc],
        by simpa [fs,L,extendedWord] using h.append hpath⟩
    | first =>
      have hsize : 2≤extendedSize frames bs := by
        by_cases h : 2≤extendedSize frames bs
        · exact h
        · have h0 : extendedSize frames bs/2=0 := by omega
          simp [fRecoverySize,h0,fRecoverySize_zero] at hfit
      have hsafe : bval bs+2*extendedDemand frames 1<2^bs.length :=
        (extendedSafeLimit_iff frames bs 1).2 (by unfold extendedSize at hsize; omega)
      obtain ⟨us,ds,k,hu,hl,hv,hk,hiter⟩ := extended_binary_range frames 1 bs T hT hsafe
      have h := F_pair_prepend hiter.one hg
      have hc := hu.capacity_sub hl hv
      let fs := ExtendedFrame.double::us
      have hs : extendedSize fs ds=extendedSize frames bs/2 := by
        rw [show fs=ExtendedFrame.double::us from rfl,extendedSize_double]
        unfold extendedSize
        omega
      have hf : 0<fRecoverySize rest (extendedSize fs ds) := by
        simpa [hs,fRecoverySize] using hfit
      obtain ⟨fs',cs,K,hl',hv',hcap,hshape,hpath⟩ := ih fs ds hf
      exact ⟨fs',cs,_,by omega,by omega,by simpa [hs,fRecoverySize] using hcap,
        by simp [hshape,fs,ExtendedFrame.kind,ExtendedToken.kind,List.reverse_cons,List.append_assoc,hu.same_kind],
        by simpa [fs,L,extendedWord,ExtendedToken.word] using h.append hpath⟩


theorem F_recover_tokens_fresh (ts : List ExtendedToken) (frames : List ExtendedFrame)
    (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (hfit : 0<fRecoverySize ts (extendedSize frames bs)) :
    ∃ fs cs K, cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      extendedSize fs cs=fRecoverySize ts (extendedSize frames bs) ∧
      freshReserve fs cs=tokenReserve ts (freshReserve frames bs) ∧
      Feed K ⟨F,extendedWord frames (1::(bitsL bs++T)),[]⟩
        (ts.map ExtendedToken.word).flatten
        ⟨F,extendedWord fs (1::(bitsL cs++T)),[]⟩ := by
  obtain ⟨fs,cs,K,hl,hv,hcap,hshape,hpath⟩ := F_recover_tokens_shape ts frames bs T hT hfit
  exact ⟨fs,cs,K,hl,hv,hcap,by simp [freshReserve,tokenReserve,hshape,hl,reserveCapacity_append],hpath⟩


/-- Two C calls preserve the full structural reserve even though they
consume one unit of the actual phase-sensitive capacity. -/
theorem C0_recover_first_fresh (blocks : List (List Bool))
    (bs : List Bool) (T : List Nat) (hT : GoodWord T) (he : EvenBlocks blocks)
    (hfit : 2≤extendedSize (cLift blocks) bs) :
    ∃ frames cs K, cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      extendedSize frames cs+1=extendedSize (cLift blocks) bs ∧
      freshReserve frames cs=freshReserve (cLift blocks) bs ∧
      Feed K ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩ [1,2]
        ⟨F,extendedWord frames (1::(bitsL cs++T)),[2]⟩ := by
  have hf := (extendedSafeLimit_iff (cLift blocks) bs 1).2
    (by unfold extendedSize at hfit; omega)
  have hd := cLift_demand blocks 1 he
  obtain ⟨us,cs,k,hu,hl,hv,hk,ht⟩ :=
    cChain_binary_range blocks 2 bs T hT (by rw [hd]; exact hf)
  obtain ⟨he',hp⟩ := hu.lift_even (r := 1) he
  rw [hd] at hv
  have hs := hp.capacity_sub hl hv
  have hg := cChain_good blocks (good_append (bits_good bs) hT)
  have H := C0_recover_first ht.tail hg
  rw [cLift_word us _ he'] at H
  exact ⟨cLift us,cs,11+k,hl,by omega,by unfold extendedSize; omega,hp.freshReserve_eq hl,H⟩

def F2Bridge.frame : F2Bridge → ExtendedFrame
  | .counter n => .sealed (List.replicate (n+1) false)
  | .second => .sealed []
  | .first => .pass

theorem F2Bridge.reserve_le_frame (b : F2Bridge) (s : Nat) :
    b.extToken.kind.reserve s≤b.frame.kind.reserve s := by
  cases b with
  | counter n =>
    simp only [F2Bridge.extToken,F2Bridge.frame,ExtendedToken.kind,ExtendedFrame.kind,
      FrameKind.reserve,List.length_replicate,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  | second => simp [F2Bridge.extToken,F2Bridge.frame,ExtendedToken.kind,ExtendedFrame.kind,FrameKind.reserve]; omega
  | first => simp [F2Bridge.extToken,F2Bridge.frame,ExtendedToken.kind,ExtendedFrame.kind,FrameKind.reserve]; omega

theorem F2_recover_bridge_fresh (tok : F2Bridge) (frames : List ExtendedFrame)
    (bs : List Bool) (T : List Nat) (hT : GoodWord T) :
    ∃ fs K, extendedSize fs bs=tok.scale (extendedSize frames bs) ∧
      tok.extToken.kind.reserve (freshReserve frames bs)≤freshReserve fs bs ∧
      Feed K ⟨F,extendedWord frames (1::(bitsL bs++T)),[2]⟩ tok.word
        ⟨F,extendedWord fs (1::(bitsL bs++T)),[]⟩ := by
  let L := extendedWord frames (1::(bitsL bs++T))
  have hg : GoodWord L := extended_good frames
    (good_append (L := [1]) (by simp [GoodWord,allowed]) (good_append (bits_good bs) hT))
  have hr := tok.reserve_le_frame (freshReserve frames bs)
  cases tok with
  | counter n =>
    refine ⟨(.counter n : F2Bridge).frame::frames,10+6*(n+1),?_,hr,?_⟩
    · simpa [F2Bridge.frame,F2Bridge.scale,bval_zeros] using
        extendedSize_sealed (List.replicate (n+1) false) frames bs
    · simpa [F2Bridge.frame,F2Bridge.word,extendedWord,sealBlock_zero_word,L] using
        F2_recover_ones (n+1) L hg
  | second =>
    refine ⟨F2Bridge.second.frame::frames,10,?_,hr,?_⟩
    · simpa [F2Bridge.frame,F2Bridge.scale,bval] using extendedSize_sealed [] frames bs
    · simpa [F2Bridge.frame,F2Bridge.word,extendedWord,sealBlock,L,pairs] using F2_recover_ones 0 L hg
  | first =>
    refine ⟨F2Bridge.first.frame::frames,20,extendedSize_pass _ _,hr,?_⟩
    simpa [F2Bridge.frame,F2Bridge.word,extendedWord,L] using F2_recover_first L hg

def mixedTokens (pre : List CMixToken) (bridge : F2Bridge) (post : List ExtendedToken) :
    List ExtendedToken := pre.map CMixToken.extToken++[.first,bridge.extToken]++post

theorem mixedTokens_word (pre : List CMixToken) (bridge : F2Bridge) (post : List ExtendedToken) :
    ((mixedTokens pre bridge post).map ExtendedToken.word).flatten=
      (pre.map CMixToken.word).flatten++[1,2]++bridge.word++(post.map ExtendedToken.word).flatten := by
  have hp : (pre.map CMixToken.extToken).map ExtendedToken.word=pre.map CMixToken.word := by
    induction pre with
    | nil => rfl
    | cons t ts ih => simp [CMixToken.ext_word,ih]
  have hfirst : ExtendedToken.first.word=[1,2] := rfl
  simp only [mixedTokens,List.map_append,List.flatten_append,List.map_cons,List.map_nil,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc,hp,F2Bridge.ext_word,hfirst]

/-- Recover both the phase-sensitive capacity and the structurally
available reserve at the next epoch. Padding never decreases the
bottom width, and every changed marker pays for its old frame kind. -/
theorem C0_mixed_recover_fresh (pre : List CMixToken) (bridge : F2Bridge)
    (post : List ExtendedToken) (blocks : List (List Bool)) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) (he : EvenBlocks blocks)
    (hb : bval bs%2=0) (hw : 0<bs.length)
    (hfit : 0<tokenReserve (mixedTokens pre bridge post) (cHalfSize (cSize blocks bs))) :
    ∃ fs cs K,
      tokenReserve (mixedTokens pre bridge post) (cHalfSize (cSize blocks bs))≤extendedSize fs cs ∧
      tokenReserve (mixedTokens pre bridge post) (freshReserve (cLift blocks) bs)≤freshReserve fs cs ∧
      bval cs%2=0 ∧ bs.length≤cs.length ∧
      Feed K ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩
        (((mixedTokens pre bridge post).map ExtendedToken.word).flatten)
        ⟨F,extendedWord fs (1::(bitsL cs++T)),[]⟩ := by
  have hle := mixed_recover_ge_reserve pre bridge post (cSize blocks bs)
  have hp : 0<fRecoverySize post (bridge.scale (cHalfSize (cMixSize pre (cSize blocks bs))-1)) :=
    Nat.lt_of_lt_of_le hfit hle
  have hpre : 1<cHalfSize (cMixSize pre (cSize blocks bs)) := by
    by_cases h : 1<cHalfSize (cMixSize pre (cSize blocks bs))
    · exact h
    · have h0 : cHalfSize (cMixSize pre (cSize blocks bs))-1=0 := by omega
      rw [h0,F2Bridge.scale_eq,Nat.mul_zero,fRecoverySize_zero] at hp
      omega
  have hpre' : 0<cMixSize pre (cSize blocks bs) := by unfold cHalfSize at hpre; omega
  obtain ⟨us,ds,i,hsize,he',hb',hl,hr,h1⟩ :=
    C0_recover_mixed_fresh pre blocks bs T hT he hb hw hpre'
  have hc := cSize_lift us ds he'
  have hc' : 2≤extendedSize (cLift us) ds := by
    unfold cHalfSize at hpre
    omega
  obtain ⟨vs,es,j,hl',hv,hcap,hres,h2⟩ := C0_recover_first_fresh us ds T hT he' hc'
  obtain ⟨ws,l,hcap',hres',h3⟩ := F2_recover_bridge_fresh bridge vs es T hT
  have heq : extendedSize vs es=cHalfSize (cMixSize pre (cSize blocks bs))-1 := by
    unfold cHalfSize
    omega
  obtain ⟨fs,cs,m,hl'',hv',hcap'',hres'',h4⟩ :=
    F_recover_tokens_fresh post ws es T hT (by rw [hcap',heq]; exact hp)
  refine ⟨fs,cs,i+j+l+m,?_,?_,by omega,by omega,?_⟩
  · rw [hcap'',hcap',heq]
    exact hle
  · rw [hres'',mixedTokens,tokenReserve_append,tokenReserve_append]
    simp only [tokenReserve_cons,ExtendedToken.kind,FrameKind.reserve]
    have hd : tokenReserve (pre.map CMixToken.extToken) (freshReserve (cLift blocks) bs)/2≤freshReserve vs es := by
      omega
    have H := Nat.le_trans (bridge.extToken.kind.reserve_mono hd) hres'
    have hnil (z : Nat) : tokenReserve [] z=z := rfl
    rw [hnil]
    exact tokenReserve_mono _ H
  · rw [mixedTokens_word]
    exact ((h1.append h2).append h3).append h4


/-- Reinsert the A closing doubler into a recovered F word. The
positive half-bottom reserve supplies the exact unit of slack needed
for the second-child rounding in the final doubler. -/
theorem fresh_close_invariant (fs : List ExtendedFrame) (bs : List Bool)
    (hw : 0<bs.length) (he : bval bs%2=0) (h : 0<freshReserve fs bs) :
    ReserveInvariant (.double::fs) bs := by
  refine ⟨hw,he,?_⟩
  have H := freshReserve_fresh fs bs hw h
  rw [extendedSize_double]
  simp only [List.map_cons,ExtendedFrame.kind,reserveCapacity,FrameKind.reserve]
  omega

theorem fresh_zero_eq (w : Nat) :
    cHalfSize (cSize [] (List.replicate (w+1) false)) =
      freshReserve [] (List.replicate (w+1) false) := by
  simp only [cHalfSize,cSize,freshReserve,List.length_replicate,bval_zeros,
    Nat.sub_zero,Nat.add_sub_cancel,List.map_nil,reserveCapacity,Nat.pow_succ]
  omega

/-- Complete actual A-to-A recurrence for all exceptional descents
whose reversed continuation is C0-staying tokens, a first-child exit,
one ordinary F2 bridge, and any ordinary F suffix. The input and
output obey the same ReserveInvariant, and the true bottom grows. -/
theorem reserve_A_exception_mixed (fs : List ExtendedFrame) (bs : List Bool)
    (h : ReserveInvariant fs bs)
    (pre : List CMixToken) (bridge : F2Bridge) (post : List ExtendedToken)
    (K : Nat)
    (hkind : ((mixedTokens pre bridge post).map ExtendedToken.kind).reverse=
      fs.map ExtendedFrame.kind)
    (hdesc : Path K ⟨D,extendedWord fs (1::bitsL bs),[1,1,2,1]⟩
        ⟨C,List.replicate (bs.length+1) 4,
          0::(((mixedTokens pre bridge post).map ExtendedToken.word).flatten++[1,1,2,1])⟩) :
    ∃ gs cs K', ReserveInvariant gs cs ∧ bs.length<cs.length ∧ 0<K' ∧
      Path K' ⟨A,4::extendedWord fs (1::bitsL bs),[]⟩
        ⟨A,4::extendedWord gs (1::bitsL cs),[]⟩ := by
  obtain ⟨hw,he,hr⟩ := h
  let zs := List.replicate (bs.length+1) false
  let ts := mixedTokens pre bridge post
  have hres : 0<tokenReserve ts (freshReserve [] zs) := by
    have H : 0<extendedSize fs bs := by simp [extendedSize]
    change 0<reserveCapacity (ts.map ExtendedToken.kind).reverse (2^(zs.length-1))
    simpa [ts,zs,hkind] using Nat.lt_of_lt_of_le H hr
  have hfit : 0<tokenReserve ts (cHalfSize (cSize [] zs)) := by
    rw [show zs=List.replicate (bs.length+1) false from rfl,fresh_zero_eq]
    exact hres
  obtain ⟨gs,cs,k,hcap,hres',hp,hl,hfeed⟩ :=
    C0_mixed_recover_fresh pre bridge post [] zs [] (by simp [GoodWord])
      trivial (by simp [zs,bval_zeros]) (by simp [zs]) hfit
  have hf : 0<freshReserve gs cs := Nat.lt_of_lt_of_le hres hres'
  have hw' : 0<cs.length := by simp [zs] at hl; omega
  have inv : ReserveInvariant (.double::gs) cs := fresh_close_invariant gs cs hw' hp hf
  let M := extendedWord gs (1::bitsL cs)
  have hc : OpenRun k ⟨C,List.replicate (bs.length+1) 4,
        0::(ts.map ExtendedToken.word).flatten⟩ ⟨F,M,[]⟩ := by
    simpa [ts,zs,M,cChainWord,bits_zeros,offer] using
      hfeed.sound (show Inv ⟨C,cChainWord [] (bitsL zs++[]),[0]⟩ from
        ⟨by simp, cChain_good [] (good_append (bits_good zs) (by simp [GoodWord]))⟩)
        (by simp) (Or.inl (by simp [Frontier]))
  have hcp : Path k ⟨C,List.replicate (bs.length+1) 4,
        0::((ts.map ExtendedToken.word).flatten++[1,1,2,1])⟩
      ⟨F,M,[1,1,2,1]⟩ := by
    have hg : GoodWord (List.replicate (bs.length+1) 4) := by
      simpa [zs,bits_zeros] using bits_good zs
    simpa [offer,List.cons_append] using (hc.sound (show Inv ⟨C,List.replicate (bs.length+1) 4,
        0::(ts.map ExtendedToken.word).flatten⟩ from ⟨by simp,hg⟩) [1,1,2,1]).2
  have hg := extended_good gs (good_one (bits_good cs))
  have hclose : Path 11 ⟨F,M,[1,1,2,1]⟩ ⟨C,4::1::0::M,[]⟩ := by
    simpa using ((F_close_A M).sound (show Inv ⟨F,M,[1,1,2,1]⟩ from ⟨by simp,hg⟩) []).2
  have hfinish : Path 2 ⟨C,4::1::0::M,[]⟩ ⟨A,4::1::0::M,[]⟩ :=
    .cons (k := 2) rfl (.nil _)
  have hstart := path_append (A4_return (extendedWord fs (1::bitsL bs)))
    (A100_sweep 0 (extendedWord fs (1::bitsL bs)))
  have hall := path_append (path_append (path_append (path_append hstart hdesc) hcp) hclose) hfinish
  refine ⟨.double::gs,cs,23+K+k+11+2,inv,?_,by omega,?_⟩
  · simp [zs] at hl
    omega
  · simpa [M,extendedWord,pairs] using hall

#print axioms C0_recover_mixed_fresh
#print axioms F_recover_tokens_shape
#print axioms C0_mixed_recover_fresh
#print axioms reserve_A_exception_mixed

end H013Separator
