import SweepPumping
import Raw34Plan
open BB6Coverage BB6.Agent50Raw34Plan BB6Coverage.Agent31Pump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent23C1ZeroLE.Code25Ten
/- Shared source-level certificate candidate for the ten exact tables in
   C1ZeroLEE0Code25-growth.md. No local compiler was available. -/
inductive V where
  | v17993 | v18086 | v18023 | v18024 | v18026
  | v18108 | v18109 | v18111 | v17463 | v17631
  deriving DecidableEq, Repr

def codes : V → List Nat
  | .v17993 => [21,18,22,0,11,6,16,23,25,14,17,11]
  | .v18086 => [21,18,22,0,11,6,16,23,25,14,23,11]
  | .v18023 => [21,4,22,0,11,6,16,23,25,18,17,8]
  | .v18024 => [21,16,22,0,11,6,16,23,25,18,17,8]
  | .v18026 => [21,23,22,0,11,6,16,23,25,18,17,8]
  | .v18108 => [21,4,22,0,11,6,16,23,25,18,23,8]
  | .v18109 => [21,16,22,0,11,6,16,23,25,18,23,8]
  | .v18111 => [21,23,22,0,11,6,16,23,25,18,23,8]
  | .v17463 => [21,23,22,0,11,6,16,23,25,18,14,8]
  | .v17631 => [21,23,22,0,11,6,16,23,25,18,20,8]
def p (v : V) : PartialMachine := table (codes v)
def delta : V → Nat
  | .v18023 | .v18108 => 4
  | .v18024 | .v18109 => 2
  | _ => 0
def isPair : V → Bool
  | .v17993 | .v18086 => true
  | _ => false
def isLeft : V → Bool
  | .v17993 | .v18023 | .v18024 | .v18026 | .v17463 => true
  | _ => false
def entry : V → Nat
  | .v17993 => 18
  | .v18086 => 16
  | .v18023 | .v18024 | .v18026 | .v17463 => 20
  | _ => 18

def ones (n : Nat) : List Bool := rep [true] n
def tt (n : Nat) : List Bool := rep [true,true] n

theorem rep_append (P : List Bool) (a b : Nat) :
    rep P a ++ rep P b = rep P (a+b) := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [rep,List.append_assoc,ih]

theorem ones_append (a b : Nat) : ones a ++ ones b = ones (a+b) :=
  rep_append [true] a b

theorem tt_ones (n : Nat) : tt n = ones (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2+2*n by omega, ← ones_append 2 (2*n)]
    change [true,true] ++ tt n = [true,true] ++ ones (2*n)
    rw [ih]

-- j encodes physical left-block length j+1. r is the remaining pair count.
def F (j r : Nat) : Z0 :=
  let w := tt r ++ [false] ++ ones (j+1)
  ⟨5,w.headD false :: ones (j+1),w.tail⟩
def DReady (j r : Nat) : Z0 :=
  ⟨3,[true,false] ++ ones (j+1),tt r ++ [false] ++ ones (j+1)⟩
def DStop (j r : Nat) : Z0 :=
  ⟨3,[false,true] ++ tt r ++ [false] ++ ones (j+1),ones (j+1)⟩
def EReady (j r : Nat) : Z0 :=
  ⟨4,tt r ++ [false] ++ ones (j+1),[false,true] ++ ones (j+1)⟩
def EDone (j r : Nat) : Z0 :=
  ⟨4,[false] ++ ones (j+1),tt r ++ [false,true] ++ ones (j+1)⟩

theorem setup (v : V) (j r : Nat) :
    run0 (p v) (2+delta v) (F j (r+1)) =
      run0 (p v) 1 (DReady j r) := by
  cases v <;> cases r <;> rfl

theorem dPair (v : V) (L R : List Bool) :
    run0 (p v) 2 ⟨3,[true]++L,[true,true]++R⟩ =
      some ⟨3,[true]++[true,true]++L,R⟩ := by cases v <;> rfl

theorem dScan (v : V) (j r : Nat) :
    run0 (p v) (2*r+1) (DReady j r) = some (DStop j r) := by
  have hs := sweepR (p v) 3 [true] [] [true,true] [true,true] 2
    (dPair v) r ([false]++ones (j+1)) ([false]++ones (j+1))
  have hs' : run0 (p v) (2*r) (DReady j r) =
      some ⟨3,[true]++tt r++[false]++ones (j+1),[false]++ones (j+1)⟩ := by
    simpa only [DReady,tt,List.nil_append,List.append_assoc,List.cons_append,List.nil_append] using hs
  have he : run0 (p v) 1
      ⟨3,[true]++tt r++[false]++ones (j+1),[false]++ones (j+1)⟩ =
        some (DStop j r) := by cases v <;> rfl
  exact join0 hs' he

theorem toD (v : V) (j r : Nat) :
    run0 (p v) (2+delta v+2*r) (F j (r+1)) = some (DStop j r) := by
  rw [run0_add,setup,← run0_add]
  simpa only [Nat.add_comm 1 (2*r)] using dScan v j r

theorem enterE (v : V) (j r : Nat) :
    run0 (p v) 2 (DStop j r) = some (EReady j r) := by cases v <;> rfl

theorem ePair (v : V) (L R : List Bool) :
    run0 (p v) 2 ⟨4,[]++[true,true]++L,[]++R⟩ =
      some ⟨4,[]++L,[]++[true,true]++R⟩ := by cases v <;> rfl

theorem eScan (v : V) (j r : Nat) :
    run0 (p v) (2*r) (EReady j r) = some (EDone j r) := by
  simpa only [EReady,EDone,tt,List.nil_append,List.append_assoc] using
    sweepL (p v) 4 [] [] [true,true] [true,true] 2
      (ePair v) r ([false]++ones (j+1)) ([false,true]++ones (j+1))

theorem eExit (v : V) (j r : Nat) :
    run0 (p v) 1 (EDone j r) = some (F (j+1) r) := by
  cases v <;> cases r <;> simp [F, EDone, tt, ones, rep, List.append_assoc] <;> rfl

theorem innerStep (v : V) (j r : Nat) :
    run0 (p v) (4*r+5+delta v) (F j (r+1)) = some (F (j+1) r) := by
  have h := join0 (toD v j r) (join0 (enterE v j r)
    (join0 (eScan v j r) (eExit v j r)))
  have hc : 2+delta v+2*r+(2+(2*r+1)) = 4*r+5+delta v := by omega
  simpa only [hc] using h

def innerCost (v : V) : Nat → Nat
  | 0 => 0
  | r+1 => 4*r+5+delta v+innerCost v r

theorem innerReduce (v : V) (j r : Nat) :
    run0 (p v) (innerCost v r) (F j r) = some (F (j+r) 0) := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    have h := join0 (innerStep v j r) (ih (j+1))
    have hj : j+1+r = j+(r+1) := by omega
    simpa only [innerCost,hj,Nat.succ_eq_add_one] using h

def finalReady (v : V) (j : Nat) : Z0 :=
  if isLeft v then ⟨3,[true]++ones j,ones (j+2)⟩
  else ⟨3,[true]++ones (j+2),ones j⟩
def finalD (j : Nat) : Z0 := ⟨3,[false,true]++tt (j+1),[]⟩
def finalCost (v : V) (j : Nat) : Nat := if isLeft v then j+4 else j+2

theorem finalD_eq (j : Nat) :
    finalD j = ⟨3,false::ones (2*j+3),[]⟩ := by
  simp only [finalD,tt_ones]
  rw [show 2*j+3 = 2*(j+1)+1 by omega]
  rfl

theorem finalSetup (v : V) (j : Nat) :
    run0 (p v) 2 (F j 0) = run0 (p v) 1 (finalReady v j) := by
  cases v <;> rfl

theorem dOne (v : V) (L R : List Bool) :
    run0 (p v) 1 ⟨3,[true]++L,[true]++R⟩ =
      some ⟨3,[true]++[true]++L,R⟩ := by cases v <;> rfl

theorem dAll (v : V) (k : Nat) (L : List Bool) :
    run0 (p v) (k+1) ⟨3,[true]++L,ones k⟩ =
      some ⟨3,false::(ones (k+1)++L),[]⟩ := by
  have hs := sweepR (p v) 3 [true] [] [true] [true] 1
    (dOne v) k L []
  have hs' : run0 (p v) k ⟨3,[true]++L,ones k⟩ =
      some ⟨3,[true]++ones k++L,[]⟩ := by
    simpa only [ones,Nat.one_mul,List.nil_append,List.append_nil] using hs
  have he : run0 (p v) 1 ⟨3,[true]++ones k++L,[]⟩ =
      some ⟨3,false::(ones (k+1)++L),[]⟩ := by cases v <;> rfl
  exact join0 hs' he

theorem finalScan (v : V) (j : Nat) :
    run0 (p v) (finalCost v j) (F j 0) = some (finalD j) := by
  cases hv : isLeft v with
  | false =>
    have h0 := dAll v j (ones (j+2))
    have ha : j+1+(j+2) = 2*j+3 := by omega
    have hs : run0 (p v) (j+1) (finalReady v j) = some (finalD j) := by
      simpa [finalReady,hv,finalD_eq,ones_append,ha] using h0
    have hc : finalCost v j = 2+j := by simp [finalCost,hv]; omega
    rw [hc,run0_add,finalSetup,← run0_add]
    simpa only [Nat.add_comm 1 j] using hs
  | true =>
    have h0 := dAll v (j+2) (ones j)
    have ha : j+2+1+j = 2*j+3 := by omega
    have hs : run0 (p v) (j+2+1) (finalReady v j) = some (finalD j) := by
      simpa [finalReady,hv,finalD_eq,ones_append,ha] using h0
    have hc : finalCost v j = 2+(j+2) := by simp [finalCost,hv]; omega
    rw [hc,run0_add,finalSetup,← run0_add]
    simpa only [Nat.add_comm 1 (j+2)] using hs

def G (v : V) (n : Nat) : Z0 :=
  if isPair v then ⟨0,[true],[true]++tt n++[false,true]⟩ else F 0 (n+1)
def startCost (v : V) : Nat := if isPair v then 2 else 0
def endCost (v : V) (j : Nat) : Nat :=
  if isPair v then 2*j+1 else 2*(j+1)+1

theorem startPhase (v : V) (n : Nat) :
    run0 (p v) (startCost v) (G v n) = some (F 0 (n+1)) := by
  cases v <;> simp [G, F, startCost, isPair, tt, ones, rep, List.append_assoc] <;> rfl

theorem lastEnter (v : V) (j : Nat) :
    run0 (p v) 2 (finalD j) = some ⟨4,tt (j+1),[false,true]⟩ := by
  cases v <;> rfl

theorem finishE (v : V) (j : Nat) :
    run0 (p v) (endCost v j) ⟨4,tt (j+1),[false,true]⟩ = some (G v j) := by
  cases hv : isPair v with
  | false =>
    have hs := sweepL (p v) 4 [] [] [true,true] [true,true] 2
      (ePair v) (j+1) [] [false,true]
    have hs' : run0 (p v) (2*(j+1)) ⟨4,tt (j+1),[false,true]⟩ =
        some ⟨4,[],tt (j+1)++[false,true]⟩ := by
      simpa only [tt,List.nil_append,List.append_nil] using hs
    have he : run0 (p v) 1 ⟨4,[],tt (j+1)++[false,true]⟩ = some (G v j) := by
      cases v <;> simp [isPair] at hv <;> simp [G, F, isPair, tt, ones, rep, List.append_assoc] <;> rfl
    simpa only [endCost,hv,Bool.false_eq_true,if_false] using join0 hs' he
  | true =>
    have hs := sweepL (p v) 4 [] [] [true,true] [true,true] 2
      (ePair v) j [true,true] [false,true]
    have hs' : run0 (p v) (2*j) ⟨4,tt (j+1),[false,true]⟩ =
        some ⟨4,[true,true],tt j++[false,true]⟩ := by
      simpa only [tt,List.nil_append,rep_snoc,rep] using hs
    have he : run0 (p v) 1 ⟨4,[true,true],tt j++[false,true]⟩ = some (G v j) := by
      cases v <;> simp [isPair] at hv <;> rfl
    simpa [endCost,hv] using join0 hs' he

def returnCost (v : V) (n : Nat) : Nat :=
  startCost v + (innerCost v (n+1) + (finalCost v (n+1) + (2+endCost v (n+1))))

theorem returnStep (v : V) (n : Nat) :
    run0 (p v) (returnCost v n) (G v n) = some (G v (n+1)) := by
  have h2 : run0 (p v) (innerCost v (n+1)) (F 0 (n+1)) =
      some (F (n+1) 0) := by
    simpa only [Nat.zero_add] using innerReduce v 0 (n+1)
  exact join0 (startPhase v n) (join0 h2 (join0 (finalScan v (n+1))
    (join0 (lastEnter v (n+1)) (finishE v (n+1)))))

def family (v : V) (n : Nat) : Z0 := G v (n+1)
def cost (v : V) (n : Nat) : Nat := returnCost v (n+1)
theorem first (v : V) : run0 (p v) (entry v) ⟨0,[],[]⟩ = some (family v 0) := by
  cases v <;> decide +kernel
theorem positive (v : V) (n : Nat) : 0 < cost v n := by
  unfold cost returnCost
  omega
theorem growth (v : V) (n : Nat) :
    run0 (p v) (cost v n) (family v n) = some (family v (n+1)) :=
  returnStep v (n+1)
theorem never (v : V) (m : Machine) (hm : compatible (p v) m) : NeverHalts m :=
  never_of_growth (p v) (family v) (entry v) (cost v) (first v) (positive v) (growth v) m hm

#print axioms returnStep
#print axioms never
end BB6.Agent23C1ZeroLE.Code25Ten
