import SweepPumping
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Coverage.Agent31Pump.Raw133OneRdCounter

def machine : PartialMachine
  | (0, false) => some (some ⟨true, true, 1⟩)
  | (0, true) => some (some ⟨true, true, 4⟩)
  | (1, false) => some (some ⟨true, true, 2⟩)
  | (1, true) => some (some ⟨false, true, 0⟩)
  | (2, false) => some (some ⟨false, true, 3⟩)
  | (3, false) => some (some ⟨true, false, 4⟩)
  | (3, true) => some (some ⟨true, true, 3⟩)
  | (4, false) => some (some ⟨false, true, 3⟩)
  | (4, true) => some (some ⟨false, false, 5⟩)
  | (5, false) => some (some ⟨true, false, 0⟩)
  | (5, true) => some (some ⟨false, false, 4⟩)
  | _ => none

def pairs : Nat → List Bool
  | 0 => []
  | n+1 => false :: true :: pairs n

theorem dturn (R L : List Bool) :
    ∃ t, ∃ (q : Fin 6), ∃ T, 0 < t ∧
      (q = 5 ∨ (q = 4 ∧ T.headD false = false)) ∧
      run0 machine t ⟨3, true::L, R⟩ = some ⟨q,L,false::T⟩ := by
  induction R generalizing L with
  | nil =>
    exact ⟨3,5,[true],by decide,Or.inl rfl,rfl⟩
  | cons b R ih =>
    cases b
    · exact ⟨3,5,true::R,by decide,Or.inl rfl,rfl⟩
    · obtain ⟨t,q,T,ht,hq,h⟩ := ih (true::L)
      have hstart : run0 machine 1 ⟨3,true::L,true::R⟩ = some ⟨3,true::true::L,R⟩ := rfl
      have hh := join0 hstart h
      rcases hq with he | ⟨he,_⟩
      · subst q
        have hstep : run0 machine 1 ⟨5,true::L,false::T⟩ = some ⟨4,L,false::false::T⟩ := rfl
        exact ⟨1+t+1,4,false::T,by omega,Or.inr ⟨rfl,rfl⟩,join0 hh hstep⟩
      · subst q
        have hstep : run0 machine 1 ⟨4,true::L,false::T⟩ = some ⟨5,L,false::false::T⟩ := rfl
        exact ⟨1+t+1,5,false::T,by omega,Or.inl rfl,join0 hh hstep⟩

theorem fixE (L T : List Bool) (h : T.headD false = false) :
    ∃ U, run0 machine 6 ⟨4,false::L,false::T⟩ = some ⟨5,false::L,false::U⟩ := by
  cases T with
  | nil => exact ⟨[true],rfl⟩
  | cons b T =>
    cases b
    · exact ⟨true::T,rfl⟩
    · simp at h

theorem rightPhase (L R : List Bool) (hR : R.headD false = false) :
    ∃ t U, 0 < t ∧ run0 machine t ⟨2,false::L,R⟩ = some ⟨5,false::L,false::U⟩ := by
  have hstart : run0 machine 3 ⟨2,false::L,R⟩ = some ⟨3,true::false::L,R.tail⟩ := by
    cases R with
    | nil => rfl
    | cons b R =>
      cases b
      · rfl
      · simp at hR
  obtain ⟨t,q,T,ht,hq,h⟩ := dturn R.tail (false::L)
  have hh := join0 hstart h
  rcases hq with he | ⟨he,hT⟩
  · subst q
    exact ⟨3+t,T,by omega,hh⟩
  · subst q
    obtain ⟨U,hU⟩ := fixE L T hT
    exact ⟨3+t+6,U,by omega,join0 hh hU⟩

theorem leftStart (n : Nat) (R : List Bool) :
    run0 machine 5 ⟨5,false::true::true::pairs n,R⟩ =
      some ⟨5,pairs n,false::false::false::R⟩ := rfl

theorem pairs_snoc (n : Nat) (R : List Bool) :
    pairs n ++ (false::true::R) = pairs (n+1) ++ R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false::true::(pairs n ++ (false::true::R)) = false::true::(pairs (n+1) ++ R)
    rw [ih]

theorem leftLoop (n : Nat) (R : List Bool) :
    run0 machine (10*n) ⟨5,pairs n,R⟩ =
      some ⟨5,(if n=0 then [] else [false]),pairs n ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have h : run0 machine 10 ⟨5,pairs (n+2),R⟩ =
          some ⟨5,pairs (n+1),false::true::R⟩ := rfl
      have hh := join0 h (ih (false::true::R))
      rw [pairs_snoc] at hh
      rw [show 10*(n+1+1) = 10+10*(n+1) by omega]
      simpa using hh

theorem rightLoop (n : Nat) (L R : List Bool) :
    run0 machine (2*n) ⟨1,true::true::L,pairs n ++ R⟩ =
      some ⟨1,true::true::(pairs n ++ L),R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h : run0 machine 2 ⟨1,true::true::L,pairs (n+1) ++ R⟩ =
        some ⟨1,true::true::false::true::L,pairs n ++ R⟩ := rfl
    have hh := join0 h (ih (false::true::L))
    rw [pairs_snoc] at hh
    rw [show 2*(n+1) = 2+2*n by omega]
    exact hh

theorem leftPhase (n : Nat) (R : List Bool) :
    ∃ t, 0 < t ∧ run0 machine t ⟨5,false::true::true::pairs n,R⟩ =
      some ⟨2,false::true::true::pairs (n+1),R⟩ := by
  have h1 := leftStart n R
  have h2 := leftLoop n (false::false::false::R)
  have h3 : run0 machine 2 ⟨5,(if n=0 then [] else [false]),pairs n ++ (false::false::false::R)⟩ =
      some ⟨1,[true,true],pairs n ++ (false::false::false::R)⟩ := by
    by_cases h : n = 0
    · simp only [h,if_pos]; rfl
    · simp only [h,if_neg]; rfl
  have h4 := rightLoop n [] (false::false::false::R)
  have h5 : run0 machine 3 ⟨1,true::true::(pairs n ++ []),false::false::false::R⟩ =
      some ⟨2,false::true::true::pairs (n+1),R⟩ := by
    simp only [List.append_nil]
    rfl
  exact ⟨5+10*n+2+2*n+3,by omega,join0 (join0 (join0 (join0 h1 h2) h3) h4) h5⟩

theorem progress (n : Nat) (R : List Bool) (hR : R.headD false = false) :
    ∃ t U, 0 < t ∧ run0 machine t ⟨2,false::true::true::pairs n,R⟩ =
      some ⟨2,false::true::true::pairs (n+1),false::U⟩ := by
  obtain ⟨t,U,ht,h⟩ := rightPhase (true::true::pairs n) R hR
  obtain ⟨k,hk,hh⟩ := leftPhase n (false::U)
  exact ⟨t+k,U,by omega,join0 h hh⟩

theorem arbitrarilyLong (n : Nat) :
    ∃ t k R, n ≤ t ∧ R.headD false = false ∧
      run0 machine t ⟨0,[],[]⟩ = some ⟨2,false::true::true::pairs k,R⟩ := by
  induction n with
  | zero => exact ⟨2,0,[],by decide,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨t,k,R,ht,hR,h⟩ := ih
    obtain ⟨j,U,hj,hh⟩ := progress k R hR
    exact ⟨t+j,k+1,false::U,by omega,rfl,join0 h hh⟩

open Agent50Zipper BB6.Agent13BlankDelay

theorem all_time_never (m : Machine) (hm : compatible machine m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,R,ht,hR,hr⟩ := arbitrarilyLong n
  have hz : (zrun machine t Agent31Pump.start).map project =
      some ⟨2,false::true::true::pairs k,R⟩ :=
    (run_project machine t Agent31Pump.start).trans hr
  cases h : zrun machine t Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound machine m hm t Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms arbitrarilyLong
#print axioms all_time_never
end BB6Coverage.Agent31Pump.Raw133OneRdCounter

namespace BB6Generated.Raw133OneRdCounter
open BB6Coverage BB6.Agent13BlankDelay BB6Coverage.Agent31Pump.Raw133OneRdCounter
def sourceTable : PartialMachine := machine
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (all_time_never m hm)
#print axioms safe
end BB6Generated.Raw133OneRdCounter
