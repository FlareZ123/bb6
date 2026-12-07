import H013OutputShadow

namespace H013Separator

/-- Only the outermost-first token word and the exponent of the
power-of-two service capacity are needed to iterate saturated roots. -/
structure WordRoot where
  tokens : List ExtendedToken
  exp : Nat
  deriving DecidableEq, Repr

def NetView.wordRoot (v : NetView) : WordRoot :=
  ⟨v.tokens,v.size.log2⟩

/-- A genuinely width-independent partial word map. Zero signed
error and safe terminal control are the only checks. The new
exponent is calculated from the exact marker conservation law. -/
def wordStep (v : WordRoot) : Option WordRoot := do
  let z ← wordEpoch v.tokens v.exp
  if z.error=0 then
    some ⟨z.tokens,2*(markerCount v.tokens+2-markerCount z.tokens)⟩
  else none

theorem wordStep_sound {v : NetView} (hv : v.saturatedRanked)
    {z : WordRoot} (hz : wordStep v.wordRoot=some z) :
    ∃ r, scalarEpoch (.stable .f v)=some (.stable .f r) ∧ r.saturatedRanked ∧ r.wordRoot=z := by
  unfold wordStep at hz
  change (wordEpoch v.tokens v.size.log2).bind _=some z at hz
  cases he : wordEpoch v.tokens v.size.log2 with
  | none => simp [he] at hz
  | some a =>
    simp only [he,Option.bind_some] at hz
    split at hz
    · rename_i hzero
      obtain ⟨r,hr,hR,ht,hw⟩ := stableEpoch_word hv he hzero
      have H := stableEpoch_exp_marker (NetView.saturatedRanked_logRank hv).1 hr
      have H' := (NetView.saturatedRanked_logRank hR).1
      have K := stableEpoch_marker_ledger hr
      cases hz
      refine ⟨r,hr,hR,?_⟩
      simp only [NetView.wordRoot,ht,WordRoot.mk.injEq,true_and]
      rw [ht] at H K
      omega
    · contradiction

/-- Exact authenticated seed, after the remaining exceptional
size-63 and dormant epochs. This is reached in 49 scalar steps
from the already verified late root, checked by kernel reduction. -/
def wordSeedNet : NetView :=
  ⟨[.first,.second,.second,.second,.first,.second,.first,.first,.first,.second,
    .pass,.counter 1,.counter 1,.counter 1,.counter 1,.counter 0],16,11⟩

def wordSeed : WordRoot := wordSeedNet.wordRoot

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem wordSeed_reached :
    scalarRun 49 lateScalarRoot=some (.root (.stable .f wordSeedNet)) := by decide

theorem wordSeed_saturated : wordSeedNet.saturatedRanked := by
  refine ⟨4,by decide,by decide,?_,by decide⟩
  unfold NetView.nominalRankBound
  decide

/-- All source-level work is now discharged modulo an invariant of
this explicit word-only map. This theorem uses the authentic seed
and includes all finite exceptional startup epochs. -/
theorem word_invariant_no_halt (P : WordRoot → Prop)
    (h0 : P wordSeed)
    (hs : ∀ s, P s → ∃ t, wordStep s=some t ∧ P t) :
    ∀ n, ¬ RawHalt n (decode start) := by
  apply late_scalar_total_no_halt
  have H (n : Nat) (v : NetView) (hv : v.saturatedRanked) (hp : P v.wordRoot) :
      (scalarRun n (.root (.stable .f v))).isSome := by
    induction n using Nat.strongRecOn generalizing v with
    | ind n ih =>
      obtain ⟨t,ht,hp'⟩ := hs v.wordRoot hp
      obtain ⟨r,hr,hR,hword⟩ := wordStep_sound hv ht
      obtain ⟨k,hk,hpath⟩ := scalarEpoch_sound hr
      by_cases hn : k≤n
      · rw [show n=k+(n-k) by omega,scalarRun_add,hpath]
        exact ih (n-k) (by omega) r hR (hword.symm ▸ hp')
      · obtain ⟨z,hz⟩ := scalarRun_prefix (a:=n) (b:=k-n)
          (s:=.root (.stable .f v)) (v:=.root (.stable .f r))
          (by rwa [show n+(k-n)=k by omega])
        simp [hz]
  intro n
  by_cases hn : 49≤n
  · rw [show n=49+(n-49) by omega,scalarRun_add,wordSeed_reached]
    exact H (n-49) wordSeedNet wordSeed_saturated h0
  · obtain ⟨z,hz⟩ := scalarRun_prefix (a:=n) (b:=49-n)
      (s:=lateScalarRoot) (v:=.root (.stable .f wordSeedNet))
      (by rw [show n+(49-n)=49 by omega]; exact wordSeed_reached)
    simp [hz]

def wordRun : Nat → WordRoot → Option WordRoot
  | 0,s => some s
  | n+1,s => (wordStep s).bind (wordRun n)

/-- Equivalently, proving the totality of this single explicit
word recurrence would prove that the authentic machine never halts. -/
theorem word_total_no_halt (h : ∀ n, (wordRun n wordSeed).isSome) :
    ∀ n, ¬ RawHalt n (decode start) := by
  apply word_invariant_no_halt (fun s => ∀ n,(wordRun n s).isSome) h
  intro s hs
  have H := hs 1
  cases he : wordStep s with
  | none => simp [wordRun,he] at H
  | some t =>
    refine ⟨t,rfl,?_⟩
    intro n
    simpa [wordRun,he] using hs (n+1)

#print axioms wordStep_sound
#print axioms wordSeed_reached
#print axioms wordSeed_saturated
#print axioms word_invariant_no_halt
#print axioms word_total_no_halt
end H013Separator
