import F368GrammarRise
namespace F368.Grammar.Rise
open NestedFatal (U V B C A X Y word)
set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Converse soundness of successful evaluation trees. Every tree denotes
    a genuine finite source return, uniformly over the untouched tail. -/
theorem out_sound (h : Out p w g) :
    ∃ n, ∀ r, run n (entry p w r) = some (a (gTape g) r) := by
  induction h with
  | dZ => exact ⟨23,dZ⟩
  | dU h ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨8+n+6,fun r => run_comp (run_comp (Grammar.dU _ r) (hn (pre Y r))) (restoreV _ r)⟩
  | dV h ih => exact ih
  | dB h ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨10+n+6,fun r => run_comp (run_comp (Grammar.dB _ r) (hn (pre Y r))) (restoreV _ r)⟩
  | dC => exact ⟨19,fun r => Grammar.dC _ r⟩
  | db => exact ⟨7,fun r => Grammar.db _ r⟩
  | eZ => exact ⟨21,eZ⟩
  | eU h ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨8+n+6,fun r => run_comp (run_comp (Grammar.eU _ r) (hn (pre Y r))) (restoreV _ r)⟩
  | eV h ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨10+n+6,fun r => run_comp (run_comp (Grammar.eV _ r) (hn (pre Y r))) (restoreV _ r)⟩
  | eB => exact ⟨21,fun r => Grammar.eB _ r⟩
  | eC h ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨8+n,fun r => run_comp (Grammar.eC _ r) (hn r)⟩
  | eb h ih => exact ih
  | pZ => exact ⟨79,pZ⟩
  | pU h ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨36+n+6,fun r => run_comp (run_comp (Grammar.pU _ r) (hn (pre rawU r))) (restoreU _ r)⟩
  | pV h ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨44+n+12,fun r => run_comp (run_comp (Grammar.pV _ r) (hn (pre rawUV r))) (restoreUV _ r)⟩
  | pB h ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨56+n+14,fun r => run_comp (run_comp (Grammar.pB _ r) (hn (pre rawUB r))) (restoreUB _ r)⟩
  | pb h ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨32+n+10,fun r => run_comp (run_comp (Grammar.pb _ r) (hn (pre rawUb r))) (restoreUb _ r)⟩
  | @pC w h g he hd hb ihe ihd =>
    obtain ⟨n,hn⟩ := ihe
    obtain ⟨m,hm⟩ := ihd
    refine ⟨39+n+2+m+8,fun r => ?_⟩
    rw [(addFour_props g hb).1]
    exact run_comp (run_comp (run_comp (run_comp (Grammar.pC (gTape w) r)
      (hn (pre oddCarry r))) (carryOddExit (gTape h) r))
      (hm (pre rawA4 r))) (restoreA4 (gTape g) r)
  | @mZ k =>
    exact ⟨73+22*k,fun r => by rw [tape_vs]; exact Grammar.mZ k r⟩
  | @mU k w g h ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨8+n,fun r => ?_⟩
    have hf : run 8 (entry (.M k) (.u::w) r) = some (entry (.M (k+1)) w r) := by
      rw [entry,entry,NestedFatal.pre_repeat_succ]
      exact NestedFatal.markedU (gTape w) (pre (repeats X k) (pre Y r))
    exact run_comp hf (hn r)
  | @mV w g k h ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨24+16*k+n+6*(k+1),fun r => ?_⟩
    have hf : run (24+16*k) (entry (.M k) (.v::w) r) =
        some (entry (.M 0) w (pre (repeats Y (k+1)) r)) := by
      rw [show 24+16*k = 14+6*k+2+10*k+8 by omega]
      change run _ (d (cons true (pre V (gTape w))) (pre (repeats X k) (pre Y r))) =
        some (d (cons true (gTape w)) (pre Y (pre (repeats Y (k+1)) r)))
      rw [← NestedFatal.pre_repeat_succ_right Y k r]
      exact NestedFatal.markedV_flush k (gTape w) r
    rw [tape_vs]
    exact run_comp (run_comp hf (hn (pre (repeats Y (k+1)) r))) (restoreVs (k+1) (gTape g) r)
  | @mB w h g k hp he ihp ihe =>
    obtain ⟨n,hn⟩ := ihp
    obtain ⟨m,hm⟩ := ihe
    refine ⟨5+n+(4+16*k)+m+6*(k+1),fun r => ?_⟩
    rw [tape_vs]
    exact run_comp (run_comp (run_comp (run_comp (Grammar.mB (gTape w) (pre (repeats X k) (pre Y r)))
      (hn (pre [false,true,true] (pre (repeats X k) (pre Y r)))))
      (markedOddExit k (gTape h) r)) (hm (pre (repeats Y (k+1)) r)))
      (restoreVs (k+1) (gTape g) r)
  | @mb w h g k he he' ihe ihe' =>
    obtain ⟨n,hn⟩ := ihe
    obtain ⟨m,hm⟩ := ihe'
    refine ⟨7+n+(4+16*k)+m+6*(k+1),fun r => ?_⟩
    rw [tape_vs]
    exact run_comp (run_comp (run_comp (run_comp (Grammar.mb (gTape w) (pre (repeats X k) (pre Y r)))
      (hn (pre [false,true,true] (pre (repeats X k) (pre Y r)))))
      (markedOddExit k (gTape h) r)) (hm (pre (repeats Y (k+1)) r)))
      (restoreVs (k+1) (gTape g) r)

#print axioms out_sound
end F368.Grammar.Rise
