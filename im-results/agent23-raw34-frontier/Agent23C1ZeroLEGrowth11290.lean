import SweepPumping
import Raw34Plan
open BB6Coverage BB6.Agent50Raw34Plan BB6Coverage.Agent31Pump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent23C1ZeroLE.Growth11290

def p : PartialMachine := table [21,19,22,0,11,6,16,23,17,2,11,14]
def tt (n : Nat) := rep [true,true] n
def ft (n : Nat) := rep [false,true] n
def F (empty : Bool) (n : Nat) (R : List Bool) : Z0 :=
  ⟨5, if empty then [] else [false], true :: (tt n ++ [false,false,true] ++ R)⟩

theorem rotateT (n : Nat) (R : List Bool) :
    tt n ++ true :: R = true :: (tt n ++ R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tt,rep,List.append_assoc,List.cons_append,List.nil_append] at ih ⊢
    rw [ih]

theorem firstF (e : Bool) (n : Nat) (R : List Bool) :
    run0 p 1 (F e n R) = some ⟨3,[true,false],tt n ++ [false,false,true] ++ R⟩ := by
  cases e <;> rfl

theorem dPair (L R : List Bool) :
    run0 p 2 ⟨3,[true]++L,[true,true]++R⟩ =
      some ⟨3,[true]++[true,true]++L,R⟩ := by rfl

theorem postD (L R : List Bool) :
    run0 p 5 ⟨3,[true,true,true]++L,[false,false,true]++R⟩ =
      some ⟨5,L,[true,false,false,true,false,true]++R⟩ := by rfl

theorem fPair (L R : List Bool) :
    run0 p 2 ⟨5,[true,true]++L,R⟩ =
      some ⟨5,L,[true,true]++R⟩ := by rfl

theorem FStep (e : Bool) (n : Nat) (R : List Bool) :
    run0 p (4*n+8) (F e (n+1) R) =
      some (F false n ([false,true]++R)) := by
  have h1 := firstF e (n+1) R
  have h2 := sweepR p 3 [true] [] [true,true] [true,true] 2 dPair (n+1) [false] ([false,false,true]++R)
  have h3 := postD (tt n++[false]) R
  have h4 := sweepL p 5 [] [] [true,true] [true,true] 2 fPair n [false] ([true,false,false,true,false,true]++R)
  simp only [tt,rep,List.nil_append,List.append_assoc,List.cons_append] at h1 h2 h3 h4
  have h := join0 h1 (join0 h2 (join0 h3 h4))
  have hc : 1+(2*(n+1)+(5+2*n)) = 4*n+8 := by omega
  have hr := rotateT n ([false,false,true,false,true]++R)
  change rep [true,true] n ++ true :: ([false,false,true,false,true]++R) =
    true :: (rep [true,true] n ++ ([false,false,true,false,true]++R)) at hr
  rw [hr] at h
  simpa only [F,tt,List.append_assoc,List.cons_append,List.nil_append,hc] using h

theorem FEnd (e : Bool) (R : List Bool) :
    run0 p 5 (F e 0 R) = some ⟨3,[],[true,false,true,false,true]++R⟩ := by cases e <;> rfl

def fCost : Nat → Nat
  | 0 => 5
  | n+1 => 4*n+8+fCost n

theorem FReduce (e : Bool) (n : Nat) (R : List Bool) :
    run0 p (fCost n) (F e n R) =
      some ⟨3,[],[true,false,true,false,true]++ft n++R⟩ := by
  induction n generalizing e R with
  | zero => simpa only [fCost,ft,rep,List.nil_append,List.append_nil] using FEnd e R
  | succ n ih =>
    have h := join0 (FStep e n R) (ih false ([false,true]++R))
    have hr : ft n ++ ([false,true]++R) = ft (n+1) ++ R := by
      unfold ft
      rw [← List.append_assoc,rep_snoc]
      rfl
    simp only [List.append_assoc] at h ⊢
    rw [hr] at h
    exact h

theorem dEntry (R : List Bool) :
    run0 p 7 ⟨3,[],[true,false,true,false]++R⟩ = some ⟨0,[false],[false,false,true,true,false]++R⟩ := by rfl

theorem aPair (L R : List Bool) :
    run0 p 8 ⟨0,[false]++L,[false,false,true,true]++[false,true]++R⟩ =
      some ⟨0,[false]++[true,true]++L,[false,false,true,true]++R⟩ := by rfl

theorem aEnd (L R : List Bool) :
    run0 p 21 ⟨0,[false]++L,[false,false,true,true,true,false]++R⟩ =
      some ⟨5,L,[true,false,false,true,true,false,true]++R⟩ := by rfl

def G (n : Nat) (V : List Bool) := F true n ([true,false]++V)
def costG (n : Nat) := fCost n + (7+(8*(n+1)+(21+2*(n+1))))

theorem returnStep (n : Nat) (V : List Bool) :
    run0 p (costG n) (G n V) = some (G (n+1) (true::V)) := by
  have h1 := FReduce true n ([true,false]++V)
  have h2 := dEntry (true :: (ft n ++ [true,false]++V))
  have h3 := sweepR p 0 [false] [false,false,true,true] [false,true] [true,true] 8 aPair (n+1) [] ([true,false]++V)
  have h4 := aEnd (tt (n+1)) V
  have h5 := sweepL p 5 [] [] [true,true] [true,true] 2 fPair (n+1) [] ([true,false,false,true,true,false,true]++V)
  simp only [tt,ft,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at h1 h2 h3 h4 h5
  have h := join0 h1 (join0 h2 (join0 h3 (join0 h4 h5)))
  have hr := rotateT (n+1) ([false,false,true,true,false,true]++V)
  simp only [tt,rep,List.append_assoc,List.cons_append,List.nil_append] at hr
  rw [hr] at h
  simpa only [costG,G,F,tt,rep,List.append_assoc,List.cons_append,List.nil_append] using h

def family (n : Nat) := G (n+1) (rep [true] (n+1))
def cost (n : Nat) := costG (n+1)
theorem first : run0 p 58 ⟨0,[],[]⟩ = some (family 0) := by decide +kernel
theorem positive (n : Nat) : 0 < cost n := by unfold cost costG; omega
theorem growth (n : Nat) :
    run0 p (cost n) (family n) = some (family (n+1)) :=
  returnStep (n+1) (rep [true] (n+1))
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 58 cost first positive growth m hm

#print axioms returnStep
#print axioms never
end BB6.Agent23C1ZeroLE.Growth11290
