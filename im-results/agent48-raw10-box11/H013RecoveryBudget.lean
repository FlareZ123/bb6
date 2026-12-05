import H013RecoveryMixed

namespace H013Separator
open Mode

/-- Ceiling for positive target k and positive divisor p. -/
def recoveryCeil (k p : Nat) : Nat := (k-1)/p+1

theorem recoveryCeil_le_iff {k p s : Nat} (hk : 0<k) (hp : 0<p) :
    recoveryCeil k p≤s ↔ k≤p*s := by
  unfold recoveryCeil
  have H : (k-1)/p<s ↔ k-1<s*p := Nat.div_lt_iff_lt_mul hp
  rw [Nat.mul_comm s p] at H
  omega

/-- Backwards capacity requirement for a C0-staying token.
This is the minimum sufficient budget for the *ordinary two-C-call*
branch, not a claim that every alternative exceptional branch halts. -/
def CMixToken.required (tok : CMixToken) (k : Nat) : Nat :=
  match tok with
  | .counter n => 2*recoveryCeil k (2^(n+1))+1
  | .second => 2*k+1
  | .sealed n => recoveryCeil k (2^(n+2))+2

theorem CMixToken.required_gt_two (tok : CMixToken) {k : Nat} (hk : 0<k) :
    2<tok.required k := by
  cases tok with
  | counter n =>
    change 2<2*((k-1)/2^(n+1)+1)+1
    exact Nat.lt_of_lt_of_le (by decide : 2<3)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_left 1 _)) 1)
  | second => simp [CMixToken.required]; omega
  | sealed n =>
    change 2<(k-1)/2^(n+2)+1+2
    exact Nat.lt_of_lt_of_le (by decide : 2<3)
      (Nat.add_le_add_right (Nat.le_add_left 1 _) 2)

theorem CMixToken.required_iff (tok : CMixToken) {k s : Nat} (hk : 0<k) :
    tok.required k≤s ↔ k≤tok.size s := by
  by_cases hs : s≤2
  · have hh := tok.required_gt_two hk
    simp [CMixToken.size,hs]
    omega
  · cases tok with
    | counter n =>
      simp only [CMixToken.size,CMixToken.required,if_neg hs]
      rw [← recoveryCeil_le_iff hk (Nat.pow_pos (by decide))]
      omega
    | second =>
      simp only [CMixToken.size,CMixToken.required,if_neg hs]
      omega
    | sealed n =>
      simp only [CMixToken.size,CMixToken.required,if_neg hs]
      rw [← recoveryCeil_le_iff hk (Nat.pow_pos (by decide))]
      omega

def cMixRequired : List CMixToken → Nat → Nat
  | [],k => k
  | t::ts,k => t.required (cMixRequired ts k)

theorem cMixRequired_pos (ts : List CMixToken) {k : Nat} (hk : 0<k) :
    0<cMixRequired ts k := by
  induction ts with
  | nil => exact hk
  | cons t ts ih =>
    have H := t.required_gt_two ih
    simp only [cMixRequired]
    omega

theorem cMixRequired_iff (ts : List CMixToken) {k s : Nat} (hk : 0<k) :
    cMixRequired ts k≤s ↔ k≤cMixSize ts s := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [cMixRequired,cMixSize]
    rw [t.required_iff (cMixRequired_pos ts hk),ih]

/-- Exact inverse capacity transformation for an arbitrary F suffix. -/
def ExtendedToken.fRequired (tok : ExtendedToken) (k : Nat) : Nat :=
  match tok with
  | .counter n | .sealed n => recoveryCeil k (2^n)
  | .first => 2*k
  | .second => 2*k-1
  | .pass => k

theorem ExtendedToken.fRequired_pos (tok : ExtendedToken) {k : Nat} (hk : 0<k) :
    0<tok.fRequired k := by
  cases tok <;> simp [ExtendedToken.fRequired,recoveryCeil] <;> omega

def fRequired : List ExtendedToken → Nat → Nat
  | [],k => k
  | t::ts,k => t.fRequired (fRequired ts k)

theorem fRequired_pos (ts : List ExtendedToken) {k : Nat} (hk : 0<k) :
    0<fRequired ts k := by
  induction ts with
  | nil => exact hk
  | cons t ts ih => exact t.fRequired_pos ih

theorem fRequired_iff (ts : List ExtendedToken) {k s : Nat} (hk : 0<k) :
    fRequired ts k≤s ↔ k≤fRecoverySize ts s := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    have hp := fRequired_pos ts hk
    cases t with
    | counter n =>
      simp only [fRequired,ExtendedToken.fRequired,fRecoverySize]
      rw [recoveryCeil_le_iff hp (Nat.pow_pos (by decide)),← ih]
    | sealed n =>
      simp only [fRequired,ExtendedToken.fRequired,fRecoverySize]
      rw [recoveryCeil_le_iff hp (Nat.pow_pos (by decide)),← ih]
    | first =>
      simp only [fRequired,ExtendedToken.fRequired,fRecoverySize,← ih]
      omega
    | second =>
      simp only [fRequired,ExtendedToken.fRequired,fRecoverySize,← ih]
      omega
    | pass => exact ih

/-- The C/F change of units is exact, including the parity bit lost in
a floor-only F capacity. -/
theorem cSize_lift (blocks : List (List Bool)) (bs : List Bool) (he : EvenBlocks blocks) :
    extendedSize (cLift blocks) bs=(cSize blocks bs+1)/2 := by
  have h (r : Nat) : r<extendedSize (cLift blocks) bs ↔ 2*r<cSize blocks bs := by
    rw [cSize_iff,cLift_demand blocks r he]
    have H := extendedSafeLimit_iff (cLift blocks) bs r
    unfold extendedSize
    omega
  have ha := (h (extendedSize (cLift blocks) bs)).2
  have hb := (h (extendedSize (cLift blocks) bs-1)).1
    (by unfold extendedSize; omega)
  omega

def F2Bridge.factor : F2Bridge → Nat
  | .counter n => 2^(n+1)
  | .second | .first => 1

theorem F2Bridge.factor_pos (b : F2Bridge) : 0<b.factor := by
  cases b <;> simp [F2Bridge.factor,Nat.pow_pos]

theorem F2Bridge.scale_eq (b : F2Bridge) (s : Nat) :
    b.scale s=b.factor*s := by cases b <;> simp [F2Bridge.scale,F2Bridge.factor]

/-- Minimal initial C capacity for a mixed C0 prefix, first-child exit,
ordinary F2 bridge and arbitrary F suffix, leaving at least k F units. -/
def mixedRequired (pre : List CMixToken) (bridge : F2Bridge)
    (post : List ExtendedToken) (k : Nat) : Nat :=
  cMixRequired pre (2*recoveryCeil (fRequired post k) bridge.factor+1)

theorem mixedRequired_iff (pre : List CMixToken) (bridge : F2Bridge)
    (post : List ExtendedToken) {s k : Nat} (hk : 0<k) :
    mixedRequired pre bridge post k≤s ↔
      k≤fRecoverySize post
        (bridge.scale ((cMixSize pre s+1)/2-1)) := by
  have hp := fRequired_pos post hk
  unfold mixedRequired
  rw [cMixRequired_iff pre (by omega : 0<2*recoveryCeil (fRequired post k) bridge.factor+1),
    ← fRequired_iff post hk,bridge.scale_eq,
    ← recoveryCeil_le_iff hp bridge.factor_pos]
  have hc : 0<recoveryCeil (fRequired post k) bridge.factor := by simp [recoveryCeil]
  omega

theorem C0_mixed_recover_to_F (pre : List CMixToken) (bridge : F2Bridge)
    (post : List ExtendedToken) (blocks : List (List Bool)) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) (he : EvenBlocks blocks)
    (hb : bval bs%2=0) {k : Nat} (hk : 0<k)
    (hfit : mixedRequired pre bridge post k≤cSize blocks bs) :
    ∃ fs cs K, k≤extendedSize fs cs ∧ bval cs%2=0 ∧
      Feed K ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩
        ((pre.map CMixToken.word).flatten++[1,2]++bridge.word++(post.map ExtendedToken.word).flatten)
        ⟨F,extendedWord fs (1::(bitsL cs++T)),[]⟩ := by
  have hpre := (cMixRequired_iff pre
      (k := 2*recoveryCeil (fRequired post k) bridge.factor+1)
      (by omega : 0<2*recoveryCeil (fRequired post k) bridge.factor+1)).1 hfit
  have hceil : 0<recoveryCeil (fRequired post k) bridge.factor := by simp [recoveryCeil]
  obtain ⟨us,ds,i,hsize,he',hb',h1⟩ := C0_recover_mixed pre blocks bs T hT (by omega)
  have hc := cSize_lift us ds (he' he)
  obtain ⟨vs,es,j,hl,hv,hcap,h2⟩ := C0_recover_first_lift us ds T hT (he' he) (by omega)
  obtain ⟨ws,l,hcap',h3⟩ := F2_recover_bridge bridge vs es T hT
  have hpost := (mixedRequired_iff pre bridge post hk).1 hfit
  have heq : extendedSize vs es=(cMixSize pre (cSize blocks bs)+1)/2-1 := by omega
  have hpos : 0<fRecoverySize post (extendedSize ws es) := by
    rw [hcap',heq]
    omega
  obtain ⟨fs,cs,m,hl',hv',hcap'',h4⟩ := F_recover_tokens post ws es T hT hpos
  refine ⟨fs,cs,i+j+l+m,?_,by rw [hv',hv]; exact hb' hb,?_⟩
  · rw [hcap'',hcap',heq]
    exact hpost
  · exact ((h1.append h2).append h3).append h4

#print axioms recoveryCeil_le_iff
#print axioms cMixRequired_iff
#print axioms fRequired_iff
#print axioms cSize_lift
#print axioms mixedRequired_iff
#print axioms C0_mixed_recover_to_F

end H013Separator
