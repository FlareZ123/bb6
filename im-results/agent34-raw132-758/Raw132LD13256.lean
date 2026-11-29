import SweepPumping
import FARCheck
import Agent46CanonicalCut

/-! Exact nonhalting of Raw132 E0=1LD, E1=1RE residual 13256.
Every finite zipper configuration in state E has a positive defined return
 to E. The only missing transition C1 is never queried after entry to E. -/
namespace BB6Coverage.Agent34Raw132LD13256
open BB6Coverage Agent31Pump Agent50Zipper
open BB6.Agent46CanonicalCut BB6.Agent13BlankDelay

def table : PartialMachine := FAR.fromCodes [7,20,11,1,13,24,17,22,14,19,12,5]
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def D (L R : List Bool) : Z0 := ⟨3,L,R⟩
def A (L R : List Bool) : Z0 := ⟨0,R.headD false :: L,R.tail⟩

private theorem dPair (L R : List Bool) :
    run0 table 2 (D ([true,false] ++ L) R) = some (D L ([false,true] ++ R)) := by rfl
private theorem dSweep (k : Nat) (L R : List Bool) :
    run0 table (2*k) (D (rep [true,false] k ++ L) R) =
      some (D L (rep [false,true] k ++ R)) := by
  simpa only [D,List.nil_append] using
    sweepL table 3 [] [] [true,false] [false,true] 2 dPair k L R
private theorem dTurn (L R : List Bool) :
    run0 table 3 (D (true::true::L) R) = some (A (false::false::L) R) := by rfl
private theorem aPair (L R : List Bool) :
    run0 table 2 (A L ([false,true] ++ R)) = some (A ([false,true] ++ L) R) := by rfl
private theorem aSweep (k : Nat) (L R : List Bool) :
    run0 table (2*k) (A L (rep [false,true] k ++ R)) =
      some (A (rep [false,true] k ++ L) R) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h := join0 (aPair L (rep [false,true] k ++ R)) (ih ([false,true] ++ L))
    rw [Nat.mul_succ,Nat.add_comm (2*k) 2]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep [false,true] k) [false,true] L,
      rep_snoc [false,true] k] using h
private theorem aTurn (L R : List Bool) :
    run0 table 2 (A (false::L) (true::R)) = some (D L (false::false::R)) := by rfl
private theorem aFrame (k : Nat) (L : List Bool) :
    rep [false,true] k ++ false::false::L = false::(rep [true,false] k ++ false::L) := by
  have h := (rotate false [true] k).symm
  simpa only [List.cons_append,List.nil_append,List.append_assoc] using
    congrArg (fun xs => xs ++ false::L) h
private theorem dZero (L R : List Bool) :
    run0 table 1 (D (false::L) R) = some (E (R.headD false::false::L) R.tail) := by rfl
private theorem dEmpty (R : List Bool) :
    run0 table 1 (D [] R) = some (E [R.headD false,false] R.tail) := by rfl
private theorem dLast (R : List Bool) :
    run0 table 2 (D [true] R) = some (D [] (false::true::R)) := by rfl

/-- A D sweep whose first non-pair is 11 is safe because its subsequent
A sweep sees exactly (01)^k 1. The forced 1 terminator prevents B0. -/
theorem doubleSweep (k : Nat) (L R : List Bool) :
    ∃ L' R', run0 table (6*k+6)
      (D (rep [true,false] k ++ true::true::L) (true::R)) = some (E L' R') := by
  have h := join0 (dSweep k (true::true::L) (true::R))
    (dTurn L (rep [false,true] k ++ true::R))
  have h := join0 h (aSweep k (false::false::L) (true::R))
  rw [aFrame] at h
  have h := join0 h (aTurn (rep [true,false] k ++ false::L) R)
  have h := join0 h (dSweep k (false::L) (false::false::R))
  have h := join0 h (dZero L (rep [false,true] k ++ false::false::R))
  rw [show 2*k+3+2*k+2+2*k+1 = 6*k+6 by omega] at h
  exact ⟨_,_,h⟩

private theorem decompose (L : List Bool) :
    ∃ k T, L = rep [true,false] k ++ T ∧
      (T = [] ∨ T = [true] ∨ (∃ U, T = false::U) ∨ (∃ U, T = true::true::U)) := by
  match L with
  | [] => exact ⟨0,[],rfl,Or.inl rfl⟩
  | false::U => exact ⟨0,false::U,rfl,Or.inr (Or.inr (Or.inl ⟨U,rfl⟩))⟩
  | [true] => exact ⟨0,[true],rfl,Or.inr (Or.inl rfl)⟩
  | true::true::U => exact ⟨0,true::true::U,rfl,Or.inr (Or.inr (Or.inr ⟨U,rfl⟩))⟩
  | true::false::U =>
    obtain ⟨k,T,h,hT⟩ := decompose U
    exact ⟨k+1,T,by simp [rep,h],hT⟩
termination_by L.length

/-- Every D configuration with a 1 at its immediate right returns to E. -/
theorem dProgress (L R : List Bool) :
    ∃ t L' R', 0<t ∧ run0 table t (D L (true::R)) = some (E L' R') := by
  obtain ⟨k,T,rfl,hT⟩ := decompose L
  rcases hT with rfl | rfl | ⟨U,rfl⟩ | ⟨U,rfl⟩
  · have h := join0 (dSweep k [] (true::R)) (dEmpty (rep [false,true] k ++ true::R))
    exact ⟨2*k+1,_,_,by omega,h⟩
  · have h := join0 (join0 (dSweep k [true] (true::R)) (dLast (rep [false,true] k ++ true::R))) (dEmpty _)
    exact ⟨2*k+2+1,_,_,by omega,h⟩
  · have h := join0 (dSweep k (false::U) (true::R)) (dZero U _)
    exact ⟨2*k+1,_,_,by omega,h⟩
  · obtain ⟨L',R',h⟩ := doubleSweep k U R
    exact ⟨6*k+6,L',R',by omega,h⟩

/-- State E is an inductive macro region, with no tape restriction. -/
theorem eProgress (L R : List Bool) :
    ∃ t L' R', 0<t ∧ run0 table t (E L R) = some (E L' R') := by
  cases L with
  | nil =>
    obtain ⟨t,L',R',ht,h⟩ := dProgress [] R
    exact ⟨1+t,L',R',by omega,join0 (show run0 table 1 (E [] R) = some (D [] (true::R)) by rfl) h⟩
  | cons b L =>
    cases b with
    | false =>
      obtain ⟨t,L',R',ht,h⟩ := dProgress L R
      exact ⟨1+t,L',R',by omega,join0 (show run0 table 1 (E (false::L) R) = some (D L (true::R)) by rfl) h⟩
    | true => exact ⟨1,R.headD false::true::L,R.tail,by decide,rfl⟩

private theorem first : run0 table 4 ⟨0,[],[]⟩ = some (E [false,false,false,true,true] []) := by decide

theorem arbitrarilyLong (n : Nat) : ∃ t L R, n≤t ∧ run0 table t ⟨0,[],[]⟩ = some (E L R) := by
  induction n with
  | zero => exact ⟨4,_,_,by omega,first⟩
  | succ n ih =>
    obtain ⟨t,L,R,ht,h⟩ := ih
    obtain ⟨u,L',R',hu,h'⟩ := eProgress L R
    exact ⟨t+u,L',R',by omega,join0 h h'⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,L,R,ht,hr⟩ := arbitrarilyLong n
  have hz : (zrun table t start).map project = some (E L R) := (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    change run m t blank = _ at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n (emptyAt 0)).isSome = true
    cases he : run m n (emptyAt 0) with
    | none => simp [he] at H
    | some c => rfl

theorem cover (B : Nat) : Cover (WeightedBound B) table :=
  .leaf table fun m hm => weighted_of_never B m (never m hm)

#print axioms doubleSweep
#print axioms eProgress
#print axioms never
#print axioms cover
end BB6Coverage.Agent34Raw132LD13256
