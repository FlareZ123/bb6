import SweepPumping
import Box11BranchCore

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent48Box11E2Sweep
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent49BoxBridge
open BB6.Agent49Box6 (fromCodes decode)
open BB6.Agent49Box (Fits)
open BB6.Agent13BlankDelay (WeightedBound)
open BB6.Agent48Box11Branch (entry source_compatible)

def table (slow : Bool) : PartialMachine := fromCodes (entry (if slow then 10 else 2) 2)
def P : List Bool := [true,false]
def A (n : Nat) : Z0 := ⟨0,[false,false],rep P n ++ [true]⟩
def speed (slow : Bool) : Nat := if slow then 4 else 2

theorem seed (slow : Bool) : run0 (table slow) 6 ⟨0,[],[]⟩ = some (A 1) := by
  cases slow <;> rfl

theorem oneR (slow : Bool) (L R : List Bool) :
    run0 (table slow) (speed slow) ⟨0,[false,false]++L,P++R⟩ =
      some ⟨0,[false,false]++P++L,R⟩ := by cases slow <;> rfl

theorem endR (slow : Bool) (L : List Bool) :
    run0 (table slow) (speed slow) ⟨0,[false,false]++L,[true]⟩ =
      some ⟨0,[false,false]++P++L,[]⟩ := by cases slow <;> rfl

theorem turnR (slow : Bool) (L : List Bool) :
    run0 (table slow) 2 ⟨0,[false,false]++L,[]⟩ = some ⟨2,P++L,[true]⟩ := by cases slow <;> rfl

theorem oneL (slow : Bool) (L R : List Bool) :
    run0 (table slow) 2 ⟨2,P++L,R⟩ = some ⟨2,L,P++R⟩ := by cases slow <;> rfl

theorem endL (slow : Bool) (R : List Bool) :
    run0 (table slow) 2 ⟨2,[],R⟩ = some ⟨0,[false,false],R⟩ := by cases slow <;> rfl

theorem grow (slow : Bool) (n : Nat) :
    run0 (table slow) (speed slow*n+speed slow+2+2*(n+2)+2) (A n) = some (A (n+2)) := by
  have h1 := sweepR (table slow) 0 [false,false] [] P P (speed slow)
    (by simpa only [List.nil_append] using oneR slow) n [] [true]
  have h1' : run0 (table slow) (speed slow*n) (A n) =
      some ⟨0,[false,false]++rep P n,[true]⟩ := by simpa only [A,List.nil_append,List.append_nil] using h1
  have h2 := endR slow (rep P n)
  have h2' : run0 (table slow) (speed slow) ⟨0,[false,false]++rep P n,[true]⟩ =
      some ⟨0,[false,false]++rep P (n+1),[]⟩ := by simpa only [rep,List.append_assoc] using h2
  have h3 := turnR slow (rep P (n+1))
  have h3' : run0 (table slow) 2 ⟨0,[false,false]++rep P (n+1),[]⟩ =
      some ⟨2,rep P (n+2),[true]⟩ := by simpa only [rep,show n+2=n+1+1 by omega] using h3
  have h4 := sweepL (table slow) 2 [] [] P P 2
    (by simpa only [List.nil_append] using oneL slow) (n+2) [] [true]
  have h4' : run0 (table slow) (2*(n+2)) ⟨2,rep P (n+2),[true]⟩ =
      some ⟨2,[],rep P (n+2)++[true]⟩ := by simpa only [List.nil_append,List.append_nil] using h4
  exact join0 (join0 (join0 (join0 h1' h2') h3') h4') (endL slow (rep P (n+2)++[true]))

def family (k : Nat) := A (2*k+1)
def cost (slow : Bool) (k : Nat) := speed slow*(2*k+1)+speed slow+2+2*(2*k+1+2)+2

theorem never (slow : Bool) (m : Machine) (hm : compatible (table slow) m) : NeverHalts m := by
  apply never_of_growth (table slow) family 6 (cost slow) (seed slow) (fun k => by unfold cost; omega) _ m hm
  intro k
  simpa only [family,cost,show 2*k+1+2=2*(k+1)+1 by omega] using grow slow (2*k+1)

theorem weighted (slow : Bool) (B : Nat) (m : Machine) (hm : compatible (table slow) m) : WeightedBound B m := by
  intro k d hk hd
  have h := never slow m hm (k+1)
  rw [hk.2] at h
  contradiction

theorem source_weighted (slow : Bool) (B : Nat) (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2) (hq : m (1,true) = decode (if slow then 10 else 2)) : WeightedBound B m :=
  weighted slow B m (source_compatible _ 2 m hm (by cases slow <;> decide) (by decide) hq he)

theorem source_b1halt (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2) (hq : m (1,true) = decode 0) : WeightedBound 13 m := by
  have hi := source_compatible 0 2 m hm (by decide) (by decide) hq he
  exact BB6.Agent48Box12.ordinary_weighted 13 8 (by decide) m
    (BB6.Agent48Box12.haltCheck_sound 8 (fromCodes (entry 0 2)) 7 (by decide +kernel) m hi)

#print axioms grow
#print axioms never
#print axioms source_weighted
#print axioms source_b1halt
end BB6.Agent48Box11E2Sweep
