import F412Partition
import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412F1Alternating
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump

inductive V where | a | b | c | d
  deriving DecidableEq

def p (v : V) : PartialMachine :=
  refine (refine (refine (fChild (5 : Fin 9) (match v with
    | .a => ⟨false,false,0⟩ | .b => ⟨false,false,4⟩ | _ => ⟨false,true,4⟩))
    (0,true) (if v = .c then some ⟨false,true,1⟩ else some ⟨true,true,3⟩))
    (4,true) (some ⟨true,true,5⟩)) (5,false) (some ⟨false,true,0⟩)

def L : List Bool := [false,true]
def R : List Bool := [true,false]

theorem repadd (P : List Bool) (m n : Nat) : rep P m ++ rep P n = rep P (m+n) := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [rep, List.append_assoc,ih,show m+1+n=m+n+1 by omega,rep]

theorem repdouble (P : List Bool) (n : Nat) : rep (P++P) n = rep P (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,show 2*(n+1)=2+2*n by omega,← repadd]; simp [rep,List.append_assoc]

theorem rotateLR (n : Nat) : rep L (n+1) = [false] ++ rep R n ++ [true] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,rep]; rfl

def k (v : V) (n : Nat) : Nat := if v = .b then 2*n+6 else 2*n+1
def C (v : V) (n : Nat) : Z0 := ⟨5,[true,true],rep R (k v n)⟩
def entryCost (v : V) : Nat := if v = .b then 93 else 9
def initialCost (v : V) : Nat := if v = .a then 4 else 2
def pairCost (v : V) : Nat := if v = .c then 6 else 4

theorem entry (v : V) : run0 (p v) (entryCost v) ⟨0,[],[]⟩ = some (C v 0) := by
  cases v <;> decide

theorem startOdd (v : V) (h : v ≠ .b) (n : Nat) :
    run0 (p v) (initialCost v) (C v n) = some ⟨5,L++L,rep R (2*n)⟩ := by
  cases v <;> first | contradiction | rfl

theorem startEven (n : Nat) : run0 (p .b) 2 (C .b n) = some ⟨5,L,rep R (2*(n+3))⟩ := by
  have h : 2*n+6 = 2*(n+3) := by omega
  change run0 (p .b) 2 ⟨5,[true,true],rep R (2*n+6)⟩ = _
  rw [h]
  rfl

theorem rightBlock (v : V) (l r : List Bool) :
    run0 (p v) (pairCost v) ⟨5,L++l, (R++R)++r⟩ = some ⟨5,L++(L++L)++l,r⟩ := by
  cases v <;> rfl

theorem rightOdd (v : V) (n : Nat) :
    run0 (p v) (pairCost v*n) ⟨5,L++L,rep R (2*n)⟩ = some ⟨5,rep L (2*n+2),[]⟩ := by
  have h := sweepR (p v) 5 L [] (R++R) (L++L) (pairCost v)
    (by intro l r; simpa only [List.nil_append] using rightBlock v l r) n L []
  simp only [List.nil_append,List.append_nil,repdouble] at h
  have hl : L ++ rep L (2*n) ++ L = rep L (2*n+2) := by
    change rep L 1 ++ rep L (2*n) ++ rep L 1 = _
    rw [repadd,repadd,show 1+2*n+1=2*n+2 by omega]
  rw [hl] at h
  exact h

theorem rightEven (n : Nat) :
    run0 (p .b) (4*(n+3)) ⟨5,L,rep R (2*(n+3))⟩ = some ⟨5,rep L (2*(n+3)+1),[]⟩ := by
  have h := sweepR (p .b) 5 L [] (R++R) (L++L) 4
    (by intro l r; simpa only [List.nil_append,show pairCost .b = 4 by decide] using rightBlock .b l r) (n+3) [] []
  simp only [List.nil_append,List.append_nil,repdouble] at h
  have hl : L ++ rep L (2*(n+3)) = rep L (2*(n+3)+1) := by
    rw [show 2*(n+3)+1=2*(n+3)+1 by rfl,rep]
  rw [hl] at h
  exact h

theorem turn (v : V) (m : Nat) :
    run0 (p v) 6 ⟨5,rep L (m+1),[]⟩ = some ⟨2,[true,true]++rep L (m+1),[]⟩ := by
  cases v <;> rfl

theorem leftBlock (v : V) (l r : List Bool) :
    run0 (p v) 6 ⟨2,[true,true,false]++R++l,r⟩ = some ⟨2,[true,true,false]++l,R++r⟩ := by
  cases v <;> rfl

theorem leftSweep (v : V) (m : Nat) :
    run0 (p v) (6*m) ⟨2,[true,true]++rep L (m+1),[]⟩ = some ⟨2,[true,true,false,true],rep R m⟩ := by
  have h := sweepL (p v) 2 [true,true,false] [] R R 6
    (by intro l r; simpa only [List.nil_append] using leftBlock v l r) m [true] []
  rw [rotateLR]
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem finish (v : V) (m : Nat) :
    run0 (p v) 10 ⟨2,[true,true,false,true],rep R m⟩ = some ⟨5,[true,true],rep R (m+2)⟩ := by
  rw [show m+2=2+m by omega,← repadd]
  cases v <;> rfl

def cost (v : V) (n : Nat) : Nat :=
  if v = .b then 2+4*(n+3)+6+6*(2*(n+3))+10
  else initialCost v + pairCost v*n+6+6*(2*n+1)+10

theorem growth (v : V) (n : Nat) :
    run0 (p v) (cost v n) (C v n) = some (C v (n+1)) := by
  by_cases h : v = .b
  · subst v
    have h0 := join0 (join0 (join0 (join0 (startEven n) (rightEven n)) (turn .b (2*(n+3)))) (leftSweep .b (2*(n+3)))) (finish .b (2*(n+3)))
    have hk : k .b (n+1) = 2*(n+3)+2 := by simp [k]; omega
    simpa only [cost,if_pos rfl,ite_true,C,hk] using h0
  · have h0 := join0 (join0 (join0 (join0 (startOdd v h n) (rightOdd v n)) (turn v (2*n+1))) (leftSweep v (2*n+1))) (finish v (2*n+1))
    have hk : k v (n+1) = 2*n+1+2 := by simp [k,h]; omega
    simpa only [cost,if_neg h,C,hk] using h0

theorem never (v : V) (m : Machine) (hm : compatible (p v) m) : NeverHalts m :=
  never_of_growth (p v) (C v) (entryCost v) (cost v) (entry v)
    (by intro n; cases v <;> simp [cost,initialCost,pairCost] <;> omega)
    (growth v) m hm

theorem bound (v : V) (B : Nat) (m : Machine) (hm : compatible (p v) m) : WeightedBound B m :=
  weighted_never B m (never v m hm)

#print axioms never
end BB6.Agent26F412F1Alternating
