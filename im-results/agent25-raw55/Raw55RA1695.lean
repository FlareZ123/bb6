import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent25Raw55RA.M1695
open BB6Coverage BB6Coverage.Agent31Pump

-- Literal 1RB1LF_1RC---_0RD1LE_1LD0RE_0RD0RA_0LA0LF.
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,3⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

abbrev alt := [false,true]
abbrev zeros := [false,false]
abbrev ones := [true,true]
def stage (a b : Nat) : Z0 := ⟨5,[],rep alt (a+1) ++ rep ones b⟩

theorem entry4 (R : List Bool) : run0 table 4 ⟨5,[],alt ++ R⟩ =
    some ⟨3,[true,false,true,true],R⟩ := by rfl

theorem collectOne (L R : List Bool) :
    run0 table 2 ⟨3,[true,false] ++ L,alt ++ R⟩ =
    some ⟨3,[true,false] ++ zeros ++ L,R⟩ := by rfl

theorem collect (a b : Nat) : run0 table (4+2*a) (stage a b) =
    some ⟨3,[true,false] ++ rep zeros a ++ [true,true],rep ones b⟩ := by
  have h := entry4 (rep alt a ++ rep ones b)
  have g := sweepR table 3 [true,false] [] alt zeros 2 collectOne a [true,true] (rep ones b)
  simpa only [stage,rep,List.append_assoc,List.nil_append,List.cons_append] using join0 h g

theorem turn (L R : List Bool) : run0 table 4
    ⟨3,[true,false] ++ L,ones ++ R⟩ = some ⟨0,zeros ++ L,alt ++ R⟩ := by rfl

theorem dischargeOne (L R : List Bool) : run0 table 8
    ⟨0,zeros ++ L,alt ++ R⟩ = some ⟨0,L,alt ++ alt ++ R⟩ := by rfl

theorem finish (R : List Bool) : run0 table 2 ⟨0,[true,true],R⟩ =
    some ⟨5,[],alt ++ R⟩ := by rfl

/-- Consume a pair of ones, increasing the alternating block by two pairs. -/
theorem reduce (a b : Nat) : run0 table (10*a+18) (stage a (b+1)) =
    some (stage (a+2) b) := by
  have h := collect a (b+1)
  have g := turn (rep zeros a ++ [true,true]) (rep ones b)
  have h1 := join0 h (by simpa only [rep,List.append_assoc] using g)
  have h1' : run0 table (4+2*a+4) (stage a (b+1)) =
      some ⟨0,rep zeros (a+1) ++ [true,true],alt ++ rep ones b⟩ := by
    simpa only [rep,List.append_assoc] using h1
  have h2 := sweepL table 0 [] alt zeros alt 8 dischargeOne (a+1) [true,true] (rep ones b)
  have h2' : run0 table (8*(a+1)) ⟨0,rep zeros (a+1) ++ [true,true],alt ++ rep ones b⟩ =
      some ⟨0,[true,true],alt ++ rep alt (a+1) ++ rep ones b⟩ := by
    simpa only [List.nil_append,List.append_assoc] using h2
  have H := join0 (join0 h1' h2') (finish (alt ++ rep alt (a+1) ++ rep ones b))
  rw [show 4+2*a+4+8*(a+1)+2=10*a+18 by omega] at H
  simpa only [stage,rep,List.append_assoc,List.nil_append] using H

theorem turnBlank (L : List Bool) : run0 table 2 ⟨3,[true,false] ++ L,[]⟩ =
    some ⟨3,[false,false,false,false] ++ L,[]⟩ := by rfl

theorem refillOne (L R : List Bool) : run0 table 2 ⟨3,zeros ++ L,R⟩ =
    some ⟨3,L,ones ++ R⟩ := by rfl

theorem resetFinish (R : List Bool) : run0 table 12 ⟨3,[true,true],ones ++ R⟩ =
    some ⟨5,[],alt ++ alt ++ R⟩ := by rfl

/-- Once all pairs are consumed, replenish the ones and reset the alternating prefix. -/
theorem replenish (a : Nat) : run0 table (4*a+22) (stage a 0) =
    some (stage 1 (a+1)) := by
  have h := collect a 0
  have g := turnBlank (rep zeros a ++ [true,true])
  have h1 := join0 h (by simpa only [rep,List.append_assoc] using g)
  have h1' : run0 table (4+2*a+2) (stage a 0) =
      some ⟨3,rep zeros (a+2) ++ [true,true],[]⟩ := by
    simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using h1
  have h2 := sweepL table 3 [] [] zeros ones 2 refillOne (a+2) [true,true] []
  have h2' : run0 table (2*(a+2)) ⟨3,rep zeros (a+2) ++ [true,true],[]⟩ =
      some ⟨3,[true,true],rep ones (a+2)⟩ := by
    simpa only [List.nil_append,List.append_nil] using h2
  have h3 := resetFinish (rep ones (a+1))
  have H := join0 (join0 h1' h2') (by simpa only [rep] using h3)
  rw [show 4+2*a+2+2*(a+2)+12=4*a+22 by omega] at H
  simpa only [stage,rep,List.append_assoc,List.nil_append] using H

def reduceCost (a : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => (10*a+18) + reduceCost (a+2) b

theorem reduceAll (a b : Nat) : run0 table (reduceCost a b) (stage a b) =
    some (stage (a+2*b) 0) := by
  induction b generalizing a with
  | zero => simp [reduceCost,run0]
  | succ b ih =>
    have H := join0 (reduce a b) (ih (a+2))
    rw [show a+2+2*b=a+2*(b+1) by omega] at H
    exact H

def population : Nat → Nat
  | 0 => 0
  | n+1 => 2*population n+2

def family (n : Nat) : Z0 := stage 1 (population n)
def cost (n : Nat) : Nat := reduceCost 1 (population n) + (4*(1+2*population n)+22)

theorem entry : run0 table 17 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have H := join0 (reduceAll 1 (population n)) (replenish (1+2*population n))
  have he : 1+2*population n+1 = population (n+1) := by simp [population]; omega
  rw [he] at H
  exact H

theorem positive (n : Nat) : 0 < cost n := by unfold cost; omega

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 17 cost entry positive growth m hm

#print axioms growth
#print axioms never
end BB6Coverage.Agent25Raw55RA.M1695
