import Raw34CompactPlan
import SweepPumping
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1ZeroLE.Growth3131

def p : PartialMachine := table [21,0,22,7,11,6,16,23,5,3,13,20]
abbrev ones (n : Nat) := rep [true] n
abbrev zeros (n : Nat) := rep [false] n
def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def gate (n : Nat) : Z0 := A (false::true::true::(ones n++zeros (3*n+7)++[true,true])) []
theorem init (L : List Bool) : run0 p 15 (A (false::true::true::L) []) = some (A (false::true::L) [false,false,true,false,true]) := by rfl

theorem transfer (L R : List Bool) : run0 p 13 (A (false::true::true::L) (false::false::true::false::R)) = some (A (false::true::L) (false::false::true::false::true::R)) := by rfl

theorem transferN (n : Nat) (L R : List Bool) : run0 p (13*n) (A ([false,true]++ones n++L) ([false,false,true,false]++R)) = some (A ([false,true]++L) ([false,false,true,false]++ones n++R)) :=
  sweepL p 0 [false,true] [false,false,true,false] [true] [true] 13 transfer n L R

theorem turn (L R : List Bool) : run0 p 17 (A (false::true::false::L) (false::false::true::false::R)) = some (A (false::true::false::false::false::false::L) (true::R)) := by rfl

theorem fill (L R : List Bool) : run0 p 3 (A (false::true::L) (true::R)) = some (A (false::true::true::L) R) := by rfl

theorem fillN (n : Nat) (L R : List Bool) : run0 p (3*n) (A ([false,true]++L) (ones n++R)) = some (A ([false,true]++ones n++L) R) :=
  sweepR p 0 [false,true] [] [true] [true] 3 fill n L R

theorem ones_snoc (n : Nat) : ones n ++ [true] = ones (n+1) := by rw [rep_snoc]; rfl

def cost (n : Nat) := 16*n+38

theorem growth (n : Nat) : run0 p (cost n) (gate n) = some (gate (n+1)) := by
  have h1 := init (ones n++zeros (3*n+7)++[true,true])
  have h2 := transferN n (zeros (3*n+7)++[true,true]) [true]
  rw [List.append_assoc [false,false,true,false] (ones n) [true],ones_snoc] at h2
  have h3 := turn (zeros (3*n+6)++[true,true]) (ones (n+1))
  have h4 := fillN (n+2) (zeros (3*n+10)++[true,true]) []
  simp only [List.append_nil] at h4
  have hh := join0 (join0 (join0 h1 (by simpa only [A,List.cons_append,List.nil_append,List.append_assoc] using h2)) (by simpa only [A,zeros,rep,List.cons_append,List.nil_append,List.append_assoc] using h3)) h4
  rw [show 15+13*n+17+3*(n+2)=cost n by unfold cost; omega] at hh
  unfold gate
  rw [show 3*(n+1)+7=3*n+10 by omega]
  simpa only [ones,zeros,rep,List.cons_append,List.nil_append,List.append_assoc] using hh

theorem first : run0 p 60 ⟨0,[],[]⟩ = some (gate 0) := by rfl
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p gate 60 cost first (fun n => by unfold cost; omega) growth m hm
#print axioms growth
#print axioms first
#print axioms never
end BB6.Agent23C1ZeroLE.Growth3131
