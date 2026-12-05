import H013Reserve
import H013RecoveryBudget

namespace H013Separator
open Mode

/-- View the C0-staying tokens as actual exceptional continuations. -/
def CMixToken.extToken : CMixToken → ExtendedToken
  | .counter n => .counter n
  | .sealed n => .sealed n
  | .second => .second

theorem CMixToken.ext_word (t : CMixToken) : t.extToken.word=t.word := by
  cases t with
  | counter n =>
    have h : ∀ j, pairs 1 1 j=List.replicate (2*j) 1 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => simp [pairs,ih,Nat.mul_succ,List.replicate_succ]
    simp only [CMixToken.extToken,ExtendedToken.word,CMixToken.word,h]
    rw [show 2*(n+2)=2*n+3+1 by omega, @List.replicate_succ' (2*n+3) Nat 1]
    simp [List.append_assoc]
  | sealed n => rfl
  | second => rfl

/-- A C capacity is expressed in F units by a ceiling half, exactly
the conversion supplied by the even C-lift. -/
def cHalfSize (s : Nat) : Nat := (s+1)/2

theorem cHalfSize_mono {s t : Nat} (h : s≤t) :
    cHalfSize s≤cHalfSize t := by unfold cHalfSize; omega

theorem cHalfSize_even (p s : Nat) : cHalfSize (2*p*s)=p*s := by
  unfold cHalfSize
  rw [Nat.mul_assoc]
  omega

/-- All three C0-staying recovery operations pay no more than the
pessimistic F reserve of their original frame, even for an odd C size. -/
theorem CMixToken.reserve_le_half (t : CMixToken) (s : Nat) :
    t.extToken.kind.reserve (cHalfSize s)≤cHalfSize (t.size s) := by
  by_cases hs : s≤2
  · have hh : cHalfSize s≤1 := by unfold cHalfSize; omega
    have hz : cHalfSize s-1=0 := by omega
    have hd : cHalfSize s/2=0 := by omega
    cases t <;> simp [CMixToken.extToken,ExtendedToken.kind,FrameKind.reserve,
      CMixToken.size,hs,hz,hd,show cHalfSize 0=0 from rfl]
  · have hh : (s-1)/2=cHalfSize s-1 := by unfold cHalfSize; omega
    cases t with
    | counter n =>
      simp only [CMixToken.extToken,ExtendedToken.kind,FrameKind.reserve,
        CMixToken.size,if_neg hs,Nat.pow_succ]
      rw [Nat.mul_comm (2^n) 2,cHalfSize_even,hh]
      exact Nat.le_refl _
    | second =>
      simp only [CMixToken.extToken,ExtendedToken.kind,FrameKind.reserve,
        CMixToken.size,if_neg hs,cHalfSize]
      omega
    | sealed n =>
      simp only [CMixToken.extToken,ExtendedToken.kind,FrameKind.reserve,
        CMixToken.size,if_neg hs]
      rw [show 2^(n+2)=2*2^(n+1) by rw [show n+2=n+1+1 by omega,Nat.pow_succ,Nat.mul_comm]]
      rw [cHalfSize_even,Nat.pow_succ]
      have h : cHalfSize s-1≤2*(s-2) := by unfold cHalfSize; omega
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ h

theorem tokenReserve_append (ts us : List ExtendedToken) (s : Nat) :
    tokenReserve (ts++us) s=tokenReserve us (tokenReserve ts s) := by
  simp [tokenReserve,List.map_append,List.reverse_append,reserveCapacity_append]

theorem tokenReserve_mono (ts : List ExtendedToken) {s t : Nat} (h : s≤t) :
    tokenReserve ts s≤tokenReserve ts t :=
  reserveCapacity_mono _ h

theorem tokenReserve_zero (ts : List ExtendedToken) :
    tokenReserve ts 0=0 := reserveCapacity_zero _

theorem cMix_reserve_le_half (ts : List CMixToken) (s : Nat) :
    tokenReserve (ts.map CMixToken.extToken) (cHalfSize s)≤cHalfSize (cMixSize ts s) := by
  induction ts generalizing s with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [List.map_cons,tokenReserve_cons,cMixSize]
    exact Nat.le_trans (tokenReserve_mono _ (t.reserve_le_half s)) (ih (t.size s))

def F2Bridge.extToken : F2Bridge → ExtendedToken
  | .counter n => .counter n
  | .second => .second
  | .first => .first

theorem F2Bridge.ext_word (b : F2Bridge) : b.extToken.word=b.word := by
  cases b with
  | counter n => exact (CMixToken.ext_word (.counter n))
  | second => rfl
  | first => rfl

theorem F2Bridge.reserve_le_scale (b : F2Bridge) (s : Nat) :
    b.extToken.kind.reserve s≤b.scale s := by
  cases b with
  | counter n =>
    simp only [F2Bridge.extToken,ExtendedToken.kind,FrameKind.reserve,F2Bridge.scale,Nat.pow_succ]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  | second => simp [F2Bridge.extToken,ExtendedToken.kind,FrameKind.reserve,F2Bridge.scale]; omega
  | first => simp [F2Bridge.extToken,ExtendedToken.kind,FrameKind.reserve,F2Bridge.scale]; omega

/-- The arithmetic premises for the entire C0 -> F2 -> F route follow
from the single structural reserve. No enumeration of token stacks
or individual counter widths is needed. -/
theorem mixed_recover_ge_reserve (pre : List CMixToken) (bridge : F2Bridge)
    (post : List ExtendedToken) (s : Nat) :
    tokenReserve (pre.map CMixToken.extToken++[.first,bridge.extToken]++post)
      (cHalfSize s)≤
      fRecoverySize post (bridge.scale (cHalfSize (cMixSize pre s)-1)) := by
  rw [tokenReserve_append,tokenReserve_append]
  simp only [tokenReserve_cons,ExtendedToken.kind,FrameKind.reserve]
  have hpre := cMix_reserve_le_half pre s
  have hh : tokenReserve (pre.map CMixToken.extToken) (cHalfSize s)/2≤
      cHalfSize (cMixSize pre s)-1 := by omega
  have hb : bridge.extToken.kind.reserve
      (tokenReserve (pre.map CMixToken.extToken) (cHalfSize s)/2)≤
      bridge.scale (cHalfSize (cMixSize pre s)-1) :=
    Nat.le_trans (bridge.extToken.kind.reserve_mono hh) (bridge.reserve_le_scale _)
  have he (z : Nat) : tokenReserve [] z=z := rfl
  rw [he]
  exact Nat.le_trans (tokenReserve_mono _ hb) (fRecoverySize_ge_reserve _ _)

/-- Consume actual tokens with a source-faithful lower bound on
the resulting positive F size. The threshold is structural, not
an independent arithmetic hypothesis on every intermediate prefix. -/
theorem C0_mixed_recover_of_reserve (pre : List CMixToken) (bridge : F2Bridge)
    (post : List ExtendedToken) (blocks : List (List Bool)) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) (he : EvenBlocks blocks)
    (hb : bval bs%2=0)
    (hfit : 0<tokenReserve (pre.map CMixToken.extToken++[.first,bridge.extToken]++post)
      (cHalfSize (cSize blocks bs))) :
    ∃ fs cs K,
      tokenReserve (pre.map CMixToken.extToken++[.first,bridge.extToken]++post)
        (cHalfSize (cSize blocks bs))≤extendedSize fs cs ∧
      bval cs%2=0 ∧
      Feed K ⟨C,cChainWord blocks (bitsL bs++T),[0]⟩
        (((pre.map CMixToken.extToken++[.first,bridge.extToken]++post).map ExtendedToken.word).flatten)
        ⟨F,extendedWord fs (1::(bitsL cs++T)),[]⟩ := by
  have hle := mixed_recover_ge_reserve pre bridge post (cSize blocks bs)
  have hreq := (mixedRequired_iff pre bridge post hfit).2 hle
  obtain ⟨fs,cs,K,hcap,hpar,hpath⟩ := C0_mixed_recover_to_F pre bridge post blocks bs T hT he hb hfit hreq
  refine ⟨fs,cs,K,hcap,hpar,?_⟩
  have hp : (pre.map CMixToken.extToken).map ExtendedToken.word=pre.map CMixToken.word := by
    induction pre with
    | nil => rfl
    | cons t ts ih => simp [CMixToken.ext_word,ih]
  have hfirst : ExtendedToken.first.word=[1,2] := rfl
  simpa only [List.map_append,List.flatten_append,List.map_cons,List.map_nil,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc,
    hp,F2Bridge.ext_word,hfirst] using hpath

#print axioms CMixToken.reserve_le_half
#print axioms cMix_reserve_le_half
#print axioms mixed_recover_ge_reserve
#print axioms C0_mixed_recover_of_reserve

end H013Separator
