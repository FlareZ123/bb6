import F421PhysicalCredit
import F421MixedFour

namespace BB6Coverage.Agent41F421.EpochWords
open F421PhysicalCredit
open F421PairedProjection (pDrain pShift pIter zeroHead)
open F421TertiaryGuard (Cell)

theorem shiftZeroMixed (i : Nat) (xs : List Cell) (hg : good B i xs) :
    mixedFour 8 (4*2^i) ((pShift (2^i) xs).map (fun c => c.q+1)) := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih =>
    rcases hg with ⟨⟨_,_,hq,hbad⟩,_,ht⟩
    change 24*2^i≤x.q+1 at hq
    change (x.q+1)%4=0 ∨ 80*2^i≤x.q+2 at hbad
    have hpos : 0<2^i := Nat.pow_pos (by decide)
    have htail := ih (i+1) ht
    rw [Nat.pow_succ,Nat.mul_comm (2^i) 2] at htail
    simp only [pShift,List.map_cons,mixedFour]
    refine ⟨?_,?_⟩
    · rcases hbad with hb|hb
      · right
        omega
      · left
        omega
    · simpa only [Nat.mul_assoc,Nat.mul_comm 2 4,←Nat.mul_assoc] using htail

theorem zeroHeadMixed (xs : List Cell) (hne : xs≠[]) (hg : good A 0 xs) :
    mixedFour 8 4 ((zeroHead (8*2^xs.length-1) xs).map (fun c => c.q+1)) := by
  rcases he : pDrain 2 0 xs with ⟨as,H,r⟩
  have ha := drainBounds true 0 0 2 0 xs (by decide) (by decide) (by decide)
    (by decide) (by decide) (Or.inl rfl) hg
  rw [he] at ha
  have hr := (ha.2.2.1 hne).2
  let N := 2^as.length
  have hN : 0<N := Nat.pow_pos (by decide)
  have hpow : N≤2^xs.length := Nat.pow_le_pow_right (n:=2) (by decide) ha.2.1
  have hH : 2*N≤H := by simpa [N] using ha.2.2.2.1
  have hshift := shiftZeroMixed 0 as ha.1
  let P := 8*2^xs.length-1+4*H+r-8*N+1
  have hP : 4≤P := by dsimp [P]; rw [hr]; omega
  have hPmod : P%4=0 := by dsimp [P]; rw [hr]; omega
  have hm := mixedFour_append 8 4 P ((pShift 1 as).map (fun c => c.q+1))
    (by simpa using hshift) hP hPmod
  simpa [zeroHead,he,P,N] using hm

/-- Uniform eight-cycle safety on the exact paired arithmetic source.
No evaluation of the tertiary epoch is required. -/
theorem pairedArithmeticEight (M S : Nat) (hM : 4≤M) :
    pOnlyFlexSafeIter 8
      ([38*M-2+2*S,20*M-4+4*S] ++
        (zeroHead (8*2^(pIter S 15 [⟨5,15⟩]).length-1)
          (pIter S 15 [⟨5,15⟩])).map (fun c => c.q+1)) := by
  have h := epochGood S
  apply mixedFourSafeIter
  exact ⟨38*M-2+2*S,20*M-4+4*S,_,rfl,by omega,by omega,
    zeroHeadMixed _ h.1 h.2⟩

#print axioms pairedArithmeticEight
end BB6Coverage.Agent41F421.EpochWords
