import SweepPumping
import FARCheck
import Agent46CanonicalCut

/-! Raw132 LD residual 1LF/1684. Pair-coded leftmost A return invariant. -/
namespace BB6Coverage.Agent34Raw132LD1684
open BB6Coverage Agent31Pump Agent50Zipper
open BB6.Agent46CanonicalCut BB6.Agent13BlankDelay
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def table : PartialMachine := FAR.fromCodes [7,20,11,1,13,24,17,15,14,22,2,16]
def ar (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,R.headD false::L,R.tail⟩
def z (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,L,R⟩
def p01 := [false,true]
def p10 := [true,false]
def p11 := [true,true]
def p00 := [false,false]
def hub (k : Nat) (T : List Bool) : Z0 := z 0 [] (true::(rep p01 k ++ [false,false,false] ++ T))

private theorem aFirst (R : List Bool) : run0 table 2 (z 0 [] (true::R)) = some (ar 0 p01 R) := by rfl
private theorem aPair (L R : List Bool) : run0 table 2 (ar 0 L (p01++R)) = some (ar 0 (p01++L) R) := by rfl
private theorem dPair (L R : List Bool) : run0 table 2 (ar 3 L (p11++R)) = some (ar 3 (p11++L) R) := by rfl
private theorem ePair (L R : List Bool) : run0 table 2 (z 4 (p11++L) R) = some (z 4 L (p01++R)) := by rfl
private theorem backPair (L R : List Bool) : run0 table 2 (z 0 (p10++L) R) = some (z 0 L (p10++R)) := by rfl
private theorem unwindPair (L R : List Bool) : run0 table 2 (z 5 (p01++L) R) = some (z 5 L (p01++R)) := by rfl

private theorem sweepAr (q : Fin 6) (P : List Bool)
    (one : ∀ L R, run0 table 2 (ar q L (P++R)) = some (ar q (P++L) R))
    (k : Nat) (L R : List Bool) :
    run0 table (2*k) (ar q L (rep P k ++ R)) = some (ar q (rep P k ++ L) R) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h := join0 (one L (rep P k ++ R)) (ih (P++L))
    rw [Nat.mul_succ,Nat.add_comm (2*k) 2]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep P k) P L,rep_snoc P k] using h

private theorem front (k : Nat) (R : List Bool) :
    run0 table (2+2*k) (z 0 [] (true::(rep p01 k ++ R))) =
      some (ar 0 (rep p01 (k+1)) R) := by
  have h := join0 (aFirst (rep p01 k ++ R)) (sweepAr 0 p01 aPair k p01 R)
  rw [rep_snoc] at h
  exact h
private theorem cTurn (L R : List Bool) :
    run0 table 3 (ar 0 L ([false,false,false]++R)) = some (ar 3 ([false,true,true]++L) R) := by rfl
private theorem turn1 (L R : List Bool) :
    run0 table 3 (ar 3 L (false::true::R)) = some (z 0 L (true::true::R)) := by rfl
private theorem turn0 (L R : List Bool) :
    run0 table 5 (ar 3 L (false::false::R)) = some (z 0 L (true::true::R)) := by rfl
private theorem turnBlank (L : List Bool) :
    run0 table 5 (ar 3 L []) = some (z 0 L [true,true]) := by rfl
private theorem turnOneBlank (L : List Bool) :
    run0 table 5 (ar 3 L [false]) = some (z 0 L [true,true]) := by rfl
private theorem aToE (L R : List Bool) :
    run0 table 2 (z 0 (p11++L) R) = some (z 4 L (p00++R)) := by rfl
private theorem eSweep (n : Nat) (L R : List Bool) :
    run0 table (2*n) (z 4 (rep p11 n ++ L) R) = some (z 4 L (rep p01 n ++ R)) := by
  simpa only [z,List.nil_append] using sweepL table 4 [] [] p11 p01 2 ePair n L R
private theorem secondTurn1 (L R : List Bool) :
    run0 table 6 (z 4 ([false,true,true]++L) (false::true::R)) = some (z 0 ([true,true,true]++L) (true::true::R)) := by rfl
private theorem secondTurn0 (L R : List Bool) :
    run0 table 8 (z 4 ([false,true,true]++L) (false::false::R)) = some (z 0 ([true,true,true]++L) (true::true::R)) := by rfl
private theorem backEnter (L R : List Bool) :
    run0 table 4 (z 0 ([true,true,true,false]++L) R) = some (z 0 L ([true,true,false,false]++R)) := by rfl
private theorem backSweep (k : Nat) (L R : List Bool) :
    run0 table (2*k) (z 0 (rep p10 k ++ L) R) = some (z 0 L (rep p10 k ++ R)) := by
  simpa only [z,List.nil_append] using sweepL table 0 [] [] p10 p10 2 backPair k L R
private theorem backEnd (R : List Bool) : run0 table 2 (z 0 [true] R) = some (z 0 [] (true::false::R)) := by rfl
private theorem backFrame (k : Nat) :
    rep p01 (k+1) = false::(rep p10 k ++ [true]) := by
  have h := rotate false [true] k
  change p01 ++ rep p01 k = _
  -- 01 (01)^k = 0 (10)^k 1
  have hh := rotate true [false] k
  simpa only [p01,p10,List.cons_append,List.nil_append,List.append_assoc] using congrArg (fun xs => false::xs) hh
private theorem backAll (k : Nat) (R : List Bool) :
    run0 table (4+2*k+2) (z 0 ([true,true,true]++rep p01 (k+1)) R) =
      some (z 0 [] (rep p10 (k+1) ++ [true,true,false,false] ++ R)) := by
  rw [backFrame]
  have h := join0 (backEnter (rep p10 k ++ [true]) R)
    (backSweep k [true] ([true,true,false,false]++R))
  have h := join0 h (backEnd (rep p10 k ++ ([true,true,false,false] ++ R)))
  simpa only [rep,p10,List.cons_append,List.nil_append,List.append_assoc] using h

private theorem unwind (n : Nat) (L R : List Bool) :
    run0 table (2*n) (z 5 (rep p01 n ++ L) R) = some (z 5 L (rep p01 n ++ R)) := by
  simpa only [z,List.nil_append] using sweepL table 5 [] [] p01 p01 2 unwindPair n L R
private theorem aEnd (L R : List Bool) : run0 table 1 (ar 0 L (true::R)) = some (z 5 L (false::R)) := by rfl
private theorem fBlank (R : List Bool) : run0 table 1 (z 5 [] R) = some (z 0 [] (true::R)) := by rfl
private theorem rebound (k : Nat) (T : List Bool) :
    run0 table (2+2*(k+1)+1+2*(k+2)+1)
      (z 0 [] (rep p10 (k+1) ++ [true,true,false,false] ++ T)) =
      some (hub (k+2) T) := by
  have hrot := rotate true [false] k
  have hR : rep p10 (k+1) ++ [true,true,false,false] ++ T =
      true::(rep p01 (k+1) ++ true::false::false::T) := by
    have h := rotate true [false] (k+1)
    simpa only [p01,p10,List.cons_append,List.nil_append,List.append_assoc] using
      congrArg (fun xs => xs ++ true::false::false::T) h.symm
  rw [hR]
  have h := join0 (front (k+1) (true::false::false::T)) (aEnd (rep p01 (k+2)) (false::false::T))
  have hu := unwind (k+2) [] (false::false::false::T)
  rw [List.append_nil] at hu
  have h := join0 h hu
  have h := join0 h (fBlank (rep p01 (k+2) ++ false::false::false::T))
  simpa only [List.append_nil,hub,List.append_assoc,List.cons_append,List.nil_append] using h

/-- The tail is a nonempty even-length word beginning in 11. This broad
invariant suffices: after its leading 11 pairs, the next pair starts 0. -/
inductive Paired : List Bool → Prop where
  | nil : Paired []
  | bit (b : Bool) (R : List Bool) : Paired R → Paired (false::b::R)
  | one (R : List Bool) : Paired R → Paired (true::true::R)

private theorem pairRep (n : Nat) (R : List Bool) (h : Paired R) : Paired (rep p01 n ++ R) := by
  induction n with
  | zero => exact h
  | succ n ih => exact Paired.bit true _ ih

/-- After scanning an even nonempty run of ones and turning, the rest
of the return path is independent of the untouched right tail. -/
private theorem returnTail (k n : Nat) (R : List Bool) (hR : Paired R) :
    ∃ t u, 0<t ∧ Paired u ∧
      run0 table t (z 0 (rep p11 (n+1) ++ [false,true,true] ++ rep p01 (k+1)) (true::true::R)) =
        some (hub (k+2) (p11++u)) := by
  have h := join0 (aToE (rep p11 n ++ ([false,true,true] ++ rep p01 (k+1))) (true::true::R))
    (eSweep n ([false,true,true] ++ rep p01 (k+1)) (false::false::true::true::R))
  have h0 : run0 table (2+2*n)
      (z 0 (rep p11 (n+1) ++ [false,true,true] ++ rep p01 (k+1)) (true::true::R)) =
      some (z 4 ([false,true,true] ++ rep p01 (k+1)) (rep p01 n ++ false::false::true::true::R)) := by
    simpa only [rep,List.append_assoc] using h
  cases n with
  | zero =>
    have h := join0 h0 (secondTurn0 (rep p01 (k+1)) (true::true::R))
    have h := join0 h (backAll k (true::true::true::true::R))
    have h := join0 h (rebound k (true::true::true::true::R))
    exact ⟨_,_,by omega,Paired.one _ hR,h⟩
  | succ n =>
    have h := join0 h0 (show run0 table 6
      (z 4 ([false,true,true]++rep p01 (k+1)) (rep p01 (n+1) ++ false::false::true::true::R)) =
        some (z 0 ([true,true,true]++rep p01 (k+1)) (true::true::(rep p01 n ++ false::false::true::true::R))) by
        simpa only [rep,p01,List.cons_append,List.nil_append,List.append_assoc] using
          secondTurn1 (rep p01 (k+1)) (rep p01 n ++ false::false::true::true::R))
    have h := join0 h (backAll k (true::true::(rep p01 n ++ false::false::true::true::R)))
    have h := join0 h (rebound k (true::true::(rep p01 n ++ false::false::true::true::R)))
    exact ⟨_,_,by omega,pairRep n _ (Paired.bit false _ (Paired.one _ hR)),h⟩

private theorem pairedDecompose {T : List Bool} (h : Paired T) :
    ∃ n R, T = rep p11 n ++ R ∧ (R=[] ∨ ∃ b U, R=false::b::U ∧ Paired U) := by
  induction h with
  | nil => exact ⟨0,[],rfl,Or.inl rfl⟩
  | bit b R h => exact ⟨0,_,rfl,Or.inr ⟨b,R,rfl,h⟩⟩
  | one R h ih =>
    obtain ⟨n,U,he,hU⟩ := ih
    exact ⟨n+1,U,by rw [he]; simp only [rep,List.append_assoc]; rfl,hU⟩

private theorem turnProgress (L R : List Bool)
    (hR : R=[] ∨ ∃ b U, R=false::b::U ∧ Paired U) :
    ∃ t W, Paired W ∧ run0 table t (ar 3 L R) = some (z 0 L (true::true::W)) := by
  rcases hR with rfl | ⟨b,U,rfl,h⟩
  · exact ⟨5,[],Paired.nil,turnBlank L⟩
  · cases b
    · exact ⟨5,U,h,turn0 L U⟩
    · exact ⟨3,U,h,turn1 L U⟩

theorem hubProgress (k : Nat) (U : List Bool) (hU : Paired U) :
    ∃ t W, 0<t ∧ Paired W ∧ run0 table t (hub k (p11++U)) = some (hub (k+2) (p11++W)) := by
  obtain ⟨n,R,rfl,hR⟩ := pairedDecompose hU
  have h := join0 (front k ([false,false,false] ++ (p11 ++ (rep p11 n ++ R))))
    (cTurn (rep p01 (k+1)) (p11 ++ (rep p11 n ++ R)))
  have hscan := sweepAr 3 p11 dPair (n+1) ([false,true,true] ++ rep p01 (k+1)) R
  have hscan' : run0 table (2*(n+1)) (ar 3 ([false,true,true] ++ rep p01 (k+1)) (p11 ++ (rep p11 n ++ R))) =
     some (ar 3 (rep p11 (n+1) ++ ([false,true,true] ++ rep p01 (k+1))) R) := by
    simpa only [rep,List.append_assoc] using hscan
  have h := join0 h hscan'
  obtain ⟨t,W,hW,ht⟩ := turnProgress (rep p11 (n+1) ++ ([false,true,true] ++ rep p01 (k+1))) R hR
  have h := join0 h ht
  obtain ⟨u,V,hu,hV,hret⟩ := returnTail k n W hW
  have hret' : run0 table u (z 0 (rep p11 (n+1) ++ ([false,true,true] ++ rep p01 (k+1))) (true::true::W)) = some (hub (k+2) (p11++V)) := by
    simpa only [List.append_assoc] using hret
  have h := join0 h hret'
  refine ⟨2+2*k+3+2*(n+1)+t+u,V,by omega,hV,?_⟩
  simpa only [hub,List.append_assoc] using h

private theorem oneRep (n : Nat) (R : List Bool) (h : Paired R) : Paired (rep p11 n ++ R) := by
  induction n with
  | zero => exact h
  | succ n ih => exact Paired.one _ ih

def seed : List Bool := rep p11 26 ++ (rep p01 5 ++ [false,false,true,true])
private theorem seedPaired : Paired seed := oneRep 26 _ (pairRep 5 _ (Paired.bit false _ (Paired.one _ Paired.nil)))
private theorem first : run0 table 2107 ⟨0,[],[]⟩ = some (hub 1 (p11++seed)) := by decide

theorem arbitrarilyLong (n : Nat) : ∃ t k U, n≤t ∧ Paired U ∧ run0 table t ⟨0,[],[]⟩ = some (hub k (p11++U)) := by
  induction n with
  | zero => exact ⟨2107,1,seed,by omega,seedPaired,first⟩
  | succ n ih =>
    obtain ⟨t,k,U,ht,hU,h⟩ := ih
    obtain ⟨u,V,hu,hV,h'⟩ := hubProgress k U hU
    exact ⟨t+u,k+2,V,by omega,hV,join0 h h'⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,U,ht,hU,hr⟩ := arbitrarilyLong n
  have hz : (zrun table t start).map project = some (hub k (p11++U)) := (run_project table t start).trans hr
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

#print axioms hubProgress
#print axioms never
#print axioms cover
end BB6Coverage.Agent34Raw132LD1684
