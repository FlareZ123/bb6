import F421TertiaryPrimaryExact

namespace BB6Coverage.Agent41F421.EpochWords
open F421TertiaryGuard (drain QBudget Marked8 Survives8)

/-- Primary recurrence for the zero crossing from tertiary to secondary. -/
def tZeroNext (a b : Nat) (cs : List PC) : Nat × Nat × List PC :=
  let (as,A,rA) := drain 0 0 (crossDirect b 4 cs)
  let N := 2^as.length
  let bA := a+1+A+rA
  match as with
  | [] => (0,0,[])
  | z::zs => (1+2*(N-1),1+2*A+1+(N-1)+0,strictFinish 1 (crossDirect bA z.p zs))

theorem primaryZeroExact (a b x y z r v : Nat) (cs : List PC) (xs : List TC) (V : List Bool)
    (hg : primary 1 a b cs) (hx : 3≤x) (hy : 2≤y) (hr : 1≤r)
    (hxs : tailValid xs) (hcl : clear xs) :
    let (a',b',ds) := tZeroNext a b cs
    a'=2*2^ds.length-1 ∧ 3*2^ds.length-1≤b' ∧ pLower 3 ds ∧ QBudget 1 1 ds ∧ 3≤ds.length ∧
      reaches 1 (body a b x y cs xs (zeroSuffix z r v V)) (secBody a' b' x y z r v ds xs V) := by
  rcases hg with ⟨ha,hb,hp,d0,d1,d2,hs,rfl,h0,h1,h2,hmod⟩
  have hp0 := hp d0 (by simp)
  have hp1 := hp d1 (by simp)
  have hp2 := hp d2 (by simp)
  have hph : pLower 3 hs := fun t ht => hp t (by simp [ht])
  have hv : valid (d0::d1::d2::hs) := by
    intro t ht
    have ht' := hp t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl|rfl|rfl|ht
    · exact ⟨by omega,by omega⟩
    · exact ⟨by omega,by omega⟩
    · exact ⟨by omega,by omega⟩
    · have hh := hmod t ht; exact ⟨by omega,by omega⟩
  let ah := crossDirect b d2.p hs
  let u0 : PC := ⟨d0.q,x-1⟩
  let u1 : PC := ⟨d1.q,d0.p-1⟩
  let u2 : PC := ⟨d2.q,d1.p-1⟩
  have eCross : crossFar b x (d0::d1::d2::hs)=u0::u1::u2::ah := by rw [crossFarEq]; rfl
  have hQa : QBudget 0 1 (u0::u1::u2::ah) := by rw [←eCross,crossFarEq]; exact crossQ b x 1 _ hx hp
  have hmA : Marked8 ah := crossMarked b d2.p hs hb hmod
  have gA : guarded 0 (u0::u1::u2::ah) := by
    apply guard3
    · dsimp [u0]; omega
    · dsimp [u1]; omega
    · dsimp [u2]; omega
    · dsimp [u0]; omega
    · dsimp [u1]; omega
    · dsimp [u2]; omega
    · exact markedGuard ah 7 8 0 hmA (crossQ b d2.p 8 hs hp2 hph)
  rcases eAh : drain 7 0 ah with ⟨as,A,rA⟩
  let v0 : PC := ⟨u0.p-1,u0.q+1⟩
  let v1 : PC := ⟨u1.p-3,u1.q+2⟩
  let v2 : PC := ⟨u2.p-7,u2.q+4⟩
  have eA : drain 0 0 (u0::u1::u2::ah)=(v0::v1::v2::as,A,rA) := by
    rw [drain3 u0 u1 u2 ah (by dsimp [u0]; omega) (by dsimp [u1]; omega) (by dsimp [u2]; omega),eAh]
  have modA := F421TertiaryGuard.drainMod8 ah 7 0 (by decide) hmA
  rw [eAh] at modA
  obtain ⟨hmAs,hAm⟩ := modA
  have qA := F421TertiaryGuard.drainQ (u0::u1::u2::ah) 0 1 1 0 0 (by decide) (by decide) hQa
  rw [eA] at qA
  obtain ⟨hQA,hLA,hAcount⟩ := qA
  have pA : pLower 3 (v0::v1::v2::as) := by
    exact pLowerCons 3 v0 _ (by dsimp [v0,u0]; omega)
      (pLowerCons 3 v1 _ (by dsimp [v1,u1]; omega)
      (pLowerCons 3 v2 _ (by dsimp [v2,u2]; omega) (survivesLower as hmAs)))
  have validA := validOf _ pA 1 1 hQA
  let N := 2^(v0::v1::v2::as).length
  let M := 2^(d0::d1::d2::hs).length
  have lenA : (v0::v1::v2::as).length≤(d0::d1::d2::hs).length+1 := by
    rw [←eCross,crossLength] at hLA; exact hLA
  have hnM : N≤2*M := by
    have hh := Nat.pow_le_pow_right (n:=2) (by decide : 0<2) lenA
    simpa [N,M,Nat.pow_succ,Nat.mul_comm] using hh
  have hnPos : 0<N := Nat.pow_pos (by decide)
  have hN8 : 8≤N := by
    have hh := Nat.pow_le_pow_right (n:=2) (by decide : 0<2) (show 3≤(v0::v1::v2::as).length by simp)
    exact hh
  let bA := a+1+A+rA
  let ss := v1::v2::as
  have hBudgetC : strictBudget 1 (crossDirect bA v0.p ss) := by
    apply strictCrossOne
    · exact pA v0 (by simp)
    · exact fun t ht => pA t (by simp [ss,ht])
    · exact hQA.2
    · have hN : 2*1*2^ss.length=N := by simp [N,ss,Nat.pow_succ,Nat.mul_comm]
      rw [hN]
      simp only [Nat.one_mul] at hAcount; change N≤A+1 at hAcount
      dsimp [bA,M] at *
      omega
  let ds := strictFinish 1 (crossDirect bA v0.p ss)
  have hDrainC := strictDrain 1 (crossDirect bA v0.p ss) (by decide) hBudgetC
  have eLenC : (crossDirect bA v0.p ss).length=(v0::ss).length := by rw [←crossFarEq,crossLength]; rfl
  have eC : drain 0 0 (crossFar bA v0.p ss)=(ds,N-1,0) := by
    rw [crossFarEq]; simpa [ds,N,ss,eLenC] using hDrainC.2
  have gC : guarded 0 (crossFar bA v0.p ss) := by rw [crossFarEq]; exact hDrainC.1
  have lenC : ds.length=(v0::v1::v2::as).length := by rw [show ds=strictFinish 1 (crossDirect bA v0.p ss) from rfl,finishLength,eLenC]
  let a' := 1+2*(N-1)
  let b' := 1+2*A+1+(N-1)+0
  have ha' : a'=2*2^ds.length-1 := by rw [lenC]; change 1+2*(N-1)=2*N-1; omega
  have hb' : 3*2^ds.length-1≤b' := by rw [lenC]; change 3*N-1≤b'; simp only [Nat.one_mul] at hAcount; change N≤A+1 at hAcount; dsimp [b']; omega
  have step := zeroCycleSource a b x y z r v (d0::d1::d2::hs) ss ds v0 xs V A (N-1) rA 0
    (by have h : 0<M := Nat.pow_pos (by decide); change a=2*M-1 at ha; omega) (by omega) (by omega) hy hr hv hxs hcl
    (eCross.symm ▸ gA) (eCross.symm ▸ eA) validA gC eC
  have ex : v0.q=x := by dsimp [v0,u0]; omega
  rw [ex] at step
  have eAdummy : drain 0 0 (crossDirect b 4 (d0::d1::d2::hs))=(⟨v0.p,4⟩::v1::v2::as,A,rA) := by
    change drain 0 0 (⟨d0.q,3⟩::u1::u2::ah)=_
    rw [drain3 _ u1 u2 ah (by dsimp; omega) (by dsimp [u1]; omega) (by dsimp [u2]; omega),eAh]
  unfold tZeroNext
  rw [eAdummy]
  change a'=2*2^ds.length-1 ∧ _
  exact ⟨ha',hb',finishLower _ _ (by decide) hBudgetC,finishQBudget _ _ hBudgetC,by rw [lenC]; simp,reachesWeak (by omega) step⟩


#print axioms primaryZeroExact
end BB6Coverage.Agent41F421.EpochWords
