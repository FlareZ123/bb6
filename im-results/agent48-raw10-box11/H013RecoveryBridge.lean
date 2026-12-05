import H013CLift

namespace H013Separator
open Mode

inductive F2Bridge where
  | counter (n : Nat)
  | second
  | first
  deriving DecidableEq

def F2Bridge.word : F2Bridge → List Nat
  | .counter n => pairs 1 1 (n+1+1)++[0]
  | .second => [1,1,0]
  | .first => [1,2]

def F2Bridge.scale : F2Bridge → Nat → Nat
  | .counter n,s => 2^(n+1)*s
  | .second,s => s
  | .first,s => s

theorem F2_recover_bridge (tok : F2Bridge) (frames : List ExtendedFrame)
    (bs : List Bool) (T : List Nat) (hT : GoodWord T) :
    ∃ fs K, extendedSize fs bs=tok.scale (extendedSize frames bs) ∧
      Feed K ⟨F,extendedWord frames (1::(bitsL bs++T)),[2]⟩ tok.word
        ⟨F,extendedWord fs (1::(bitsL bs++T)),[]⟩ := by
  let L := extendedWord frames (1::(bitsL bs++T))
  have hg : GoodWord L := extended_good frames
    (good_append (L := [1]) (by simp [GoodWord,allowed]) (good_append (bits_good bs) hT))
  cases tok with
  | counter n =>
    refine ⟨.sealed (List.replicate (n+1) false)::frames,10+6*(n+1),?_,?_⟩
    · simpa [F2Bridge.scale,bval_zeros] using
        extendedSize_sealed (List.replicate (n+1) false) frames bs
    · simpa [F2Bridge.word,extendedWord,sealBlock_zero_word,L] using F2_recover_ones (n+1) L hg
  | second =>
    refine ⟨.sealed []::frames,10,?_,?_⟩
    · simpa [F2Bridge.scale,bval] using extendedSize_sealed [] frames bs
    · simpa [F2Bridge.word,extendedWord,sealBlock,L,pairs] using F2_recover_ones 0 L hg
  | first =>
    refine ⟨.pass::frames,20,extendedSize_pass _ _,?_⟩
    simpa [F2Bridge.word,extendedWord,L] using F2_recover_first L hg

/-- Compose the full C0 prefix, first-child exit, F2 bridge and arbitrary
F suffix. Only arithmetic capacity premises remain. No bound on token
count, bit width, or ordinary normalization clock is needed. -/
theorem C0_recover_to_F (pre : List CPrefixToken) (bridge : F2Bridge)
    (post : List ExtendedToken) (blocks : List (List Bool)) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) (he : EvenBlocks blocks)
    (hpre : 2≤cPrefixSize pre (extendedSize (cLift blocks) bs))
    (hpost : 0<fRecoverySize post
      (bridge.scale (cPrefixSize pre (extendedSize (cLift blocks) bs)-1))) :
    ∃ fs cs K, cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      extendedSize fs cs=fRecoverySize post
        (bridge.scale (cPrefixSize pre (extendedSize (cLift blocks) bs)-1)) ∧
      Feed K ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩
        ((pre.map CPrefixToken.word).flatten++[1,2]++bridge.word++(post.map ExtendedToken.word).flatten)
        ⟨F,extendedWord fs (1::(bitsL cs++T)),[]⟩ := by
  obtain ⟨us,ds,k,he',hl,hv,hcap,h1⟩ := C0_recover_prefix pre blocks bs T hT he (by omega)
  obtain ⟨vs,es,j,hl',hv',hcap',h2⟩ := C0_recover_first_lift us ds T hT he' (by omega)
  obtain ⟨ws,i,hcap'',h3⟩ := F2_recover_bridge bridge vs es T hT
  have hc : extendedSize vs es=cPrefixSize pre (extendedSize (cLift blocks) bs)-1 := by omega
  obtain ⟨fs,cs,m,hl'',hv'',hc',h4⟩ := F_recover_tokens post ws es T hT (by rw [hcap'',hc]; exact hpost)
  refine ⟨fs,cs,k+j+i+m,by omega,by omega,?_,?_⟩
  · rw [hc',hcap'',hc]
  · exact ((h1.append h2).append h3).append h4

#print axioms F2_recover_bridge
#print axioms C0_recover_to_F

/-- The four-frame grammar alone does not imply nonhalting. This
concrete D configuration has a short exact halting execution. It is
not asserted to be reachable from the blank root. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem extended_grammar_unsafe :
    RawHalt 514 (decode ⟨D,[1,0,1,4,0,1,4,4,0,1,4],[]⟩) := by
  constructor <;> decide +kernel

#print axioms extended_grammar_unsafe

end H013Separator
