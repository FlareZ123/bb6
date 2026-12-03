import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroREOneLF59
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

-- 1RB1LE1RC0RB0RD0RE1LB---1LF1RE1LA0LF
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def ones := rep [true]
def zeros := rep [false]

theorem oneSnoc (j : Nat) (L : List Bool) :
    ones j ++ true::L = ones (j+1) ++ L := by
  calc
    _ = (rep [true] j ++ [true]) ++ L := by simp [ones,List.append_assoc]
    _ = ([true] ++ rep [true] j) ++ L := by rw [rep_snoc]
    _ = _ := rfl

theorem eScan (U L : List Bool) :
    ∃ j : Nat, ∃ V : List Bool,
      run0 table (j+1) ⟨4,U.headD false::L,U.tail⟩ =
        some ⟨5,ones j ++ L,true::V⟩ := by
  induction U generalizing L with
  | nil => exact ⟨0,[],rfl⟩
  | cons b U ih =>
    cases b with
    | false => exact ⟨0,U,rfl⟩
    | true =>
      obtain ⟨j,V,h⟩ := ih (true::L)
      have h1 : run0 table 1 ⟨4,true::L,U⟩ =
          some ⟨4,U.headD false::true::L,U.tail⟩ := rfl
      refine ⟨j+1,V,?_⟩
      have hh := join0 h1 h
      rw [oneSnoc] at hh
      rw [show j+1+1=1+(j+1) by omega]
      exact hh

theorem fSweep (j : Nat) (L R : List Bool) :
    run0 table j ⟨5,ones j ++ L,R⟩ = some ⟨5,L,zeros j ++ R⟩ := by
  have H := sweepL table 5 [] [] [true] [false] 1 (by intro L R; rfl) j L R
  simpa [ones,zeros] using H

theorem bSweep (j : Nat) (L R : List Bool) :
    run0 table j ⟨1,true::L,ones j ++ R⟩ = some ⟨1,true::(zeros j ++ L),R⟩ := by
  have H := sweepR table 1 [true] [] [true] [false] 1 (by intro L R; rfl) j L R
  simpa [ones,zeros,List.append_assoc] using H

-- Consume a normal A0 configuration after its first move.
-- The two E/F scans leave exactly one leading 1 and at least three 0s on the right.
theorem finish0 (n : Nat) (U X : List Bool) :
    ∃ k : Nat, ∃ V : List Bool, 0 < k ∧
      run0 table k ⟨1,true::true::X,ones (3*n) ++ false::false::false::U⟩ =
        some ⟨0,zeros (3*n) ++ true::X,true::false::false::false::V⟩ := by
  let X' := zeros (3*n) ++ true::X
  let K := true::true::false::X'
  have hB := bSweep (3*n) (true::X) (false::false::false::U)
  have hE : run0 table 6 ⟨1,true::X',false::false::false::U⟩ =
      some ⟨4,U.headD false::false::K,U.tail⟩ := rfl
  obtain ⟨j,V,hE1⟩ := eScan U (false::K)
  have hF1 := fSweep j (false::K) (true::V)
  let S := zeros j ++ true::V
  have hA : run0 table 1 ⟨5,false::K,S⟩ = some ⟨0,K,true::S⟩ := rfl
  have hE2 : run0 table 4 ⟨0,K,true::S⟩ =
      some ⟨4,S.headD false::true::true::true::false::X',S.tail⟩ := rfl
  obtain ⟨i,W,hE3⟩ := eScan S (true::true::true::false::X')
  have hF2 := fSweep i (true::true::true::false::X') (true::W)
  have hA2 : run0 table 4 ⟨5,true::true::true::false::X',zeros i ++ true::W⟩ =
      some ⟨0,X',true::false::false::false::(zeros i ++ true::W)⟩ := rfl
  exact ⟨3*n+6+(j+1)+j+1+4+(i+1)+i+4,zeros i ++ true::W,by omega,
    join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 hB hE) hE1) hF1) hA) hE2) hE3) hF2) hA2⟩

inductive LeftWord : List Bool → Prop
  | nil : LeftWord []
  | endOne : LeftWord [true]
  | zero3 {L : List Bool} : LeftWord L → LeftWord (false::false::false::L)
  | one00 {L : List Bool} : LeftWord L → LeftWord (true::false::false::L)

theorem leftZeros (n : Nat) (L : List Bool) (h : LeftWord L) :
    LeftWord (zeros (3*n) ++ L) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [show 3*(n+1)=3*n+1+1+1 by omega]
    exact LeftWord.zero3 ih

def right (n : Nat) (U : List Bool) : List Bool :=
  true::(ones (3*n) ++ false::false::false::U)

theorem rightShift (n : Nat) (U : List Bool) :
    true::true::true::right n U = right (n+1) U := by
  unfold right
  rw [show 3*(n+1)=3*n+1+1+1 by omega]
  rfl

def Good (z : Z0) : Prop :=
  ∃ (L : List Bool) (n : Nat) (U : List Bool), z = ⟨0,L,right n U⟩ ∧ LeftWord L

def Return (z : Z0) : Prop :=
  ∃ (k : Nat) (z' : Z0), 0 < k ∧ Good z' ∧ run0 table k z = some z'

theorem returnA (z : Z0) (h : Good z) : Return z := by
  obtain ⟨L,n,U,rfl,hl⟩ := h
  cases hl with
  | nil =>
    have h1 : run0 table 1 ⟨0,[],right n U⟩ =
        some ⟨1,[true,true],ones (3*n) ++ false::false::false::U⟩ := rfl
    obtain ⟨k,V,hk,hr⟩ := finish0 n U []
    exact ⟨1+k,⟨0,zeros (3*n) ++ [true],right 0 V⟩,by omega,
      ⟨_,0,V,rfl,leftZeros n [true] LeftWord.endOne⟩,join0 h1 hr⟩
  | endOne =>
    have h1 : run0 table 3 ⟨0,[true],right n U⟩ =
        some ⟨0,[],true::true::true::right n U⟩ := rfl
    rw [rightShift] at h1
    exact ⟨3,⟨0,[],right (n+1) U⟩,by decide,⟨[],n+1,U,rfl,LeftWord.nil⟩,h1⟩
  | @zero3 L hl =>
    have h1 : run0 table 1 ⟨0,false::false::false::L,right n U⟩ =
        some ⟨1,true::true::false::false::L,ones (3*n) ++ false::false::false::U⟩ := rfl
    obtain ⟨k,V,hk,hr⟩ := finish0 n U (false::false::L)
    exact ⟨1+k,⟨0,zeros (3*n) ++ true::false::false::L,right 0 V⟩,by omega,
      ⟨_,0,V,rfl,leftZeros n _ (LeftWord.one00 hl)⟩,join0 h1 hr⟩
  | @one00 L hl =>
    have h1 : run0 table 3 ⟨0,true::false::false::L,right n U⟩ =
        some ⟨0,L,true::true::true::right n U⟩ := rfl
    rw [rightShift] at h1
    exact ⟨3,⟨0,L,right (n+1) U⟩,by decide,⟨L,n+1,U,rfl,hl⟩,h1⟩

def entry : Z0 := ⟨0,[],[true,false,false,false,false,false,true]⟩
theorem seed : run0 table 20 ⟨0,[],[]⟩ = some entry := rfl
theorem seedGood : Good entry :=
  ⟨[],0,[false,false,true],rfl,LeftWord.nil⟩

theorem arbitrary (n : Nat) :
    ∃ (t : Nat) (z : Z0), n ≤ t ∧ Good z ∧ run0 table t ⟨0,[],[]⟩ = some z := by
  induction n with
  | zero => exact ⟨20,entry,by decide,seedGood,seed⟩
  | succ n ih =>
    obtain ⟨t,z,ht,hz,hr⟩ := ih
    obtain ⟨k,z',hk,hz',hr'⟩ := returnA z hz
    exact ⟨t+k,z',by omega,hz',join0 hr hr'⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,u,ht,hu,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some u :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms never
end BB6.Agent32Raw30ZeroREOneLF59
