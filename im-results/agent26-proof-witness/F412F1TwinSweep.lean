import F412Partition
import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1TwinSweep
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump

def p (slow : Bool) : PartialMachine :=
  refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩)
    (1,true) (some (if slow then ⟨false,true,3⟩ else ⟨true,false,2⟩)))
    (4,true) (some ⟨true,true,2⟩)) (5,false) (some ⟨true,true,0⟩)

def ones : List Bool := [true,true,true]
def word : List Bool := [true,true,false]
def leftCost (slow : Bool) : Nat := if slow then 5 else 3

def config (k : Nat) : Z0 := ⟨1,[false] ++ rep ones k,[]⟩

theorem initial (slow : Bool) : run0 (p slow) 14 ⟨0,[],[]⟩ = some (config 2) := by
  cases slow <;> rfl

theorem left_block (slow : Bool) (l r : List Bool) :
    run0 (p slow) (leftCost slow) ⟨2,ones++l,r⟩ = some ⟨2,l,word++r⟩ := by
  cases slow <;> rfl

theorem right_block (slow : Bool) (l r : List Bool) :
    run0 (p slow) 3 ⟨2,[false]++l,word++r⟩ = some ⟨2,[false]++ones++l,r⟩ := by
  cases slow <;> rfl

theorem start_left (slow : Bool) (n : Nat) :
    run0 (p slow) 1 (config (n+1)) = some ⟨2,rep ones (n+1),[true]⟩ := by
  cases slow <;> rfl

theorem left_sweep (slow : Bool) (n : Nat) :
    run0 (p slow) (leftCost slow*(n+1)) ⟨2,rep ones (n+1),[true]⟩ =
      some ⟨2,[],rep word (n+1)++[true]⟩ := by
  have h := sweepL (p slow) 2 [] [] ones word (leftCost slow)
    (by intro l r; simpa only [List.nil_append] using left_block slow l r) (n+1) [] [true]
  simpa only [List.nil_append,List.append_nil] using h

theorem first_right (slow : Bool) (n : Nat) :
    run0 (p slow) 3 ⟨2,[],rep word (n+1)++[true]⟩ =
      some ⟨2,[false]++ones,rep word n++[true]⟩ := by
  cases slow <;> rfl

theorem right_sweep (slow : Bool) (n : Nat) :
    run0 (p slow) (3*n) ⟨2,[false]++ones,rep word n++[true]⟩ =
      some ⟨2,[false]++rep ones (n+1),[true]⟩ := by
  have h := sweepR (p slow) 2 [false] [] word ones 3
    (by intro l r; simpa only [List.nil_append] using right_block slow l r) n ones [true]
  simpa only [List.nil_append,List.append_assoc,rep_snoc,rep] using h

theorem extend (slow : Bool) (n : Nat) :
    run0 (p slow) 6 ⟨2,[false]++rep ones (n+1),[true]⟩ = some (config (n+3)) := by
  cases slow <;> rfl

def roundCost (slow : Bool) (n : Nat) := 1+leftCost slow*(n+1)+3+3*n+6

theorem round (slow : Bool) (n : Nat) :
    run0 (p slow) (roundCost slow n) (config (n+1)) = some (config (n+3)) :=
  join0 (join0 (join0 (join0 (start_left slow n) (left_sweep slow n)) (first_right slow n)) (right_sweep slow n)) (extend slow n)

theorem never (slow : Bool) (m : Machine) (hm : compatible (p slow) m) : NeverHalts m := by
  apply never_of_growth (p slow) (fun n => config (2*n+2)) 14 (fun n => roundCost slow (2*n+1)) (initial slow)
  · intro n; unfold roundCost; omega
  · intro n
    have h := round slow (2*n+1)
    rw [show 2*n+1+1 = 2*n+2 by omega, show 2*n+1+3 = 2*(n+1)+2 by omega] at h
    exact h
  · exact hm
#print axioms never
end BB6.Agent26F412F1TwinSweep
