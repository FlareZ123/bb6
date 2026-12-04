import SweepPumping
import Raw34Plan
open BB6Coverage BB6.Agent50Raw34Plan BB6Coverage.Agent31Pump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent23C1ZeroLE.E0Code3BinaryDrain

/-- mode = true is row 2623; mode = false is row 2630.
    Both share A1 as the only hole. -/
def p (mode : Bool) : PartialMachine :=
  table [21,0,22,7,11,6,16,23,3,2,8,if mode then 24 else 7]

def oo (n : Nat) := rep [true,true] n
def zz (n : Nat) := rep [false,false] n
def G (n : Nat) (R : List Bool) : Z0 :=
  ⟨3,[false,true,false] ++ oo (n+1) ++ [false],R⟩
def H (n : Nat) (R : List Bool) : Z0 :=
  ⟨3,[false,true,true,false] ++ oo (n+1) ++ [false],R⟩
def out (n : Nat) (R : List Bool) : Z0 :=
  ⟨3,R.headD false :: ([true,true,false] ++ oo (n+1) ++ [false]),R.tail⟩
def seed (R : List Bool) : Z0 := ⟨3,[false,false,true,true,false],R⟩
def a (mode : Bool) : Nat := if mode then 6 else 2
def clearCost (mode : Bool) (n : Nat) : Nat :=
  a mode*n + (if mode then 11 else 9)
def cost (mode : Bool) : Nat → Nat
  | 0 => if mode then 15 else 13
  | n+1 => 2*cost mode n + (if mode then 13 else 9)

theorem ooComm (n : Nat) (R : List Bool) :
    oo n ++ true :: R = true :: (oo n ++ R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [oo,rep,List.cons_append,List.nil_append] at ih ⊢
    rw [ih]

theorem zzComm (n : Nat) (R : List Bool) :
    zz n ++ false :: R = false :: (zz n ++ R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [zz,rep,List.cons_append,List.nil_append] at ih ⊢
    rw [ih]

theorem clearFirst (mode : Bool) (L R : List Bool) :
    run0 (p mode) 4 ⟨3,[false,true,false,true]++L,R⟩ =
      some ⟨5,L,[false,false,false,true]++R⟩ := by cases mode <;> rfl

theorem clearPair (mode : Bool) (L R : List Bool) :
    run0 (p mode) (a mode) ⟨5,[true,true]++L,false::R⟩ =
      some ⟨5,L,false::false::false::R⟩ := by cases mode <;> rfl

theorem clearEnd (mode : Bool) (R : List Bool) :
    run0 (p mode) (if mode then 7 else 5) ⟨5,[true,false],[false,false,false]++R⟩ =
      some (seed R) := by cases mode <;> rfl

theorem clear (mode : Bool) (n : Nat) (R : List Bool) :
    run0 (p mode) (clearCost mode n) (G n R) =
      some (seed (zz n ++ true::R)) := by
  have h1 := clearFirst mode (oo n ++ [true,false]) R
  have h2 := sweepL (p mode) 5 [] [false] [true,true] [false,false]
    (a mode) (clearPair mode) n [true,false] ([false,false,true]++R)
  have h3 := clearEnd mode (zz n ++ true::R)
  simp only [List.nil_append,List.cons_append] at h1 h2 h3
  change run0 (p mode) (a mode*n) ⟨5,oo n++[true,false],false::false::false::true::R⟩ =
    some ⟨5,[true,false],false::(zz n++false::false::true::R)⟩ at h2
  rw [zzComm n,zzComm n] at h2
  have hh := join0 h1 (join0 h2 h3)
  have hc : 4+(a mode*n+(if mode then 7 else 5)) = clearCost mode n := by
    cases mode <;> simp [clearCost,a] <;> omega
  rw [hc] at hh
  change run0 (p mode) (clearCost mode n) ⟨3,false::true::false::true::true::(oo n++[false]),R⟩ = _
  rw [← ooComm n [false]]
  exact hh

theorem seedOne (mode : Bool) (R : List Bool) :
    run0 (p mode) 4 (seed (true::R)) = some (out 0 R) := by cases mode <;> rfl

theorem seedZero (mode : Bool) (R : List Bool) :
    run0 (p mode) 3 (seed (false::false::R)) = some (G 0 (false::R)) := by cases mode <;> rfl

theorem hZero (mode : Bool) (j : Nat) (R : List Bool) :
    run0 (p mode) 7 (H j (false::false::R)) = some (G (j+1) (false::R)) := by cases mode <;> rfl

theorem hOne (mode : Bool) (j : Nat) (R : List Bool) :
    run0 (p mode) 8 (H j (true::R)) = some (out (j+1) R) := by cases mode <;> rfl

theorem hEmpty (mode : Bool) (j : Nat) :
    run0 (p mode) 7 (H j []) = some (G (j+1) []) := by cases mode <;> rfl

theorem outZero (n : Nat) (R : List Bool) : out n (false::R) = H n R := by rfl

def fillCost (mode : Bool) (j : Nat) : Nat → Nat
  | 0 => 8
  | k+1 => 7 + cost mode (j+1) + fillCost mode (j+1) k

/-- Fill the remaining zero-pairs, using only smaller already-proved G drains. -/
theorem fill (mode : Bool) (k j : Nat) (R : List Bool)
    (ih : ∀ i, i ≤ j+k → ∀ V, run0 (p mode) (cost mode i) (G i V) = some (out i V)) :
    run0 (p mode) (fillCost mode j k) (H j (zz k ++ true::R)) =
      some (out (j+k+1) R) := by
  induction k generalizing j with
  | zero => simpa [fillCost,zz,rep] using hOne mode j R
  | succ k hk =>
    have h1 := hZero mode j (zz k ++ true::R)
    have h2 := ih (j+1) (by omega) (false::(zz k ++ true::R))
    rw [outZero] at h2
    have h3 := hk (j+1) (fun i hi => ih i (by omega))
    have hh := join0 (join0 h1 h2) h3
    rw [show j+1+k+1=j+(k+1)+1 by omega] at hh
    simpa only [fillCost,zz,rep,List.cons_append,List.nil_append,Nat.add_assoc] using hh

theorem fillCostLaw (mode : Bool) (j k : Nat) :
    fillCost mode j k + cost mode (j+1) + a mode*k =
      cost mode (j+k+1) + 8 := by
  induction k generalizing j with
  | zero => simp [fillCost]; omega
  | succ k ih =>
    have h := ih (j+1)
    have hc : cost mode (j+1+1) = 2*cost mode (j+1)+(if mode then 13 else 9) := rfl
    have ha : 7 + a mode = (if mode then 13 else 9) := by cases mode <;> decide
    rw [show j+(k+1)+1=j+1+k+1 by omega,fillCost,Nat.mul_succ]
    omega

theorem costJoin (mode : Bool) (k : Nat) :
    clearCost mode (k+1) + (3+cost mode 0+fillCost mode 0 k) = cost mode (k+1) := by
  have h := fillCostLaw mode 0 k
  cases mode <;> simp [clearCost,a,cost,Nat.mul_succ] at h ⊢ <;> omega

/-- Exact, arbitrary-length binary drain. The suffix R is not sampled. -/
theorem drain (mode : Bool) (n : Nat) (R : List Bool) :
    run0 (p mode) (cost mode n) (G n R) = some (out n R) := by
  induction n using Nat.strongRecOn generalizing R with
  | ind n ih =>
    cases n with
    | zero =>
      have h := join0 (clear mode 0 R) (seedOne mode R)
      cases mode <;> simpa [clearCost,a,cost,zz,rep] using h
    | succ k =>
      have h0 := clear mode (k+1) R
      have h1 := seedZero mode (zz k ++ true::R)
      have h2 := ih 0 (by omega) (false::(zz k ++ true::R))
      rw [outZero] at h2
      have h3 := fill mode k 0 R (fun i hi V => ih i (by omega) V)
      have h0' : run0 (p mode) (clearCost mode (k+1)) (G (k+1) R) =
          some (seed (false::false::(zz k ++ true::R))) := by
        simpa [zz,rep,List.append_assoc] using h0
      have h := join0 h0' (join0 (join0 h1 h2) h3)
      simpa only [costJoin,Nat.zero_add] using h

def entry (mode : Bool) : Nat := if mode then 21 else 19
def growCost (mode : Bool) (n : Nat) : Nat := 7+cost mode (n+1)
theorem first (mode : Bool) :
    run0 (p mode) (entry mode) ⟨0,[],[]⟩ = some (H 0 []) := by cases mode <;> decide +kernel

theorem grow (mode : Bool) (n : Nat) :
    run0 (p mode) (growCost mode n) (H n []) = some (H (n+1) []) := by
  exact join0 (hEmpty mode n) (drain mode (n+1) [])

theorem never (mode : Bool) (m : Machine) (hm : compatible (p mode) m) : NeverHalts m :=
  never_of_growth (p mode) (fun n => H n []) (entry mode) (growCost mode)
    (first mode) (fun n => by unfold growCost; omega) (grow mode) m hm

#print axioms drain
#print axioms grow
#print axioms never
end BB6.Agent23C1ZeroLE.E0Code3BinaryDrain
