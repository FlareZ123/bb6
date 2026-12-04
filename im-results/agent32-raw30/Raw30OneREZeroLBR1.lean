import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneREZeroLBR1
open BB6Coverage BB6Coverage.Agent31Pump

-- Exact R1 of OneREZeroLB-late.tsv: only D1 absent.
def tab : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,false,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,false,1⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none

def table : PartialMachine := tab
def I : List Bool := [false,true,true,true,true,true]
def P : List Bool := false::I
def J : List Bool := I++[false]
def Q : List Bool := [false,true,true,false,true,true,true]
def B (R : List Bool) : Z0 := ⟨1,[],R⟩
def C (L R : List Bool) : Z0 := ⟨2,false::L,R⟩
def A (L R : List Bool) : Z0 := ⟨0,true::true::L,true::R⟩
def H (n : Nat) (R : List Bool) : Z0 := B (P ++ rep P n ++ false::R)
def S1 : List Bool := [false,true,false,false]
def S2 : List Bool := [false,true,true,true,true,true,true,false]
def S3 : List Bool := [false,true,true,true,false]
def S4 : List Bool := [false,true,true,true,true,true,true,true,false]

theorem cut (n : Nat) (R : List Bool) : rep P n ++ false::R = false::(rep J n++R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc]
    rw [ih]
    rfl

theorem entry (R : List Bool) : run0 tab 10 (B (P++false::R)) = some (C (Q++[true]) R) := rfl
theorem rstep (L R : List Bool) : run0 tab 9 (C L (J++R)) = some (C (Q++L) R) := rfl
theorem lstep (L R : List Bool) : run0 tab 13 (A (Q++L) R) = some (A L (P++R)) := rfl
theorem finish (R : List Bool) : run0 tab 28 (A [true] (false::R)) = some (B (P++false::R)) := rfl

theorem forward (n : Nat) (R : List Bool) :
    run0 tab (10+9*n) (H n R) = some (C (Q++(rep Q n++[true])) R) := by
  have h := sweepR tab 2 [false] [] J Q 9 rstep n (Q++[true]) R
  have h' : run0 tab (9*n) (C (Q++[true]) (rep J n++R)) = some (C (Q++(rep Q n++[true])) R) := by
    simpa only [C,List.nil_append,List.cons_append,List.append_assoc,← List.append_assoc (rep Q n) Q [true],rep_snoc Q n] using h
  have g := join0 (entry (rep J n++R)) h'
  simpa only [H, List.append_assoc,cut] using g

theorem backward (n : Nat) (R : List Bool) :
    run0 tab (13*n+28) (A (rep Q n++[true]) (false::R)) = some (H n R) := by
  have h := sweepL tab 0 [true,true] [true] Q P 13 lstep n [true] (false::R)
  have h' : run0 tab (13*n) (A (rep Q n++[true]) (false::R)) = some (A [true] (rep P n++false::R)) := by
    simpa only [A,List.cons_append,List.nil_append,List.append_assoc] using h
  rw [cut] at h'
  have g := join0 h' (finish (rep J n++R))
  simpa only [H,List.append_assoc,cut] using g

theorem hop (n t : Nat) (u v : List Bool)
    (bridge : ∀ L, run0 tab t (C (Q++L) u) = some (A L (false::v))) :
    run0 tab (22*n+t+38) (H n u) = some (H n v) := by
  have g := join0 (join0 (forward n u) (bridge (rep Q n++[true]))) (backward n v)
  simpa only [show 10+9*n+t+(13*n+28)=22*n+t+38 by omega] using g

theorem b1 (L R : List Bool) : run0 tab 20 (C (Q++L) (S1++R)) = some (A L (false::(S2++R))) := rfl
theorem b2 (L R : List Bool) : run0 tab 34 (C (Q++L) (S2++R)) = some (A L (P++false::(S3++R))) := rfl
theorem b3 (L R : List Bool) : run0 tab 28 (C (Q++L) (S3++R)) = some (A L (false::(S4++R))) := rfl
theorem b4 (L R : List Bool) : run0 tab 32 (C (Q++L) (S4++R)) = some (A L (P++false::(S1++true::true::R))) := rfl

theorem shift (n : Nat) (R : List Bool) : H n (I++false::R) = H (n+1) R := by
  change B (P ++ rep P n ++ (P ++ false::R)) = B (P ++ rep P (n+1) ++ false::R)
  have h : rep P n ++ P = rep P (n+1) := rep_snoc P n
  rw [← h]
  simp only [List.append_assoc]

theorem epoch (n : Nat) (R : List Bool) :
    run0 tab (88*n+310) (H n (S1++R)) = some (H (n+2) (S1++true::true::R)) := by
  have h1 := hop n 20 (S1++R) (S2++R) (fun L => b1 L R)
  have h2 := hop n 34 (S2++R) (I++false::(S3++R)) (fun L => b2 L R)
  rw [shift] at h2
  have h3 := hop (n+1) 28 (S3++R) (S4++R) (fun L => b3 L R)
  have h4 := hop (n+1) 32 (S4++R) (I++false::(S1++true::true::R)) (fun L => b4 L R)
  rw [shift] at h4
  have g := join0 (join0 (join0 h1 h2) h3) h4
  simpa only [show (22*n+20+38)+(22*n+34+38)+(22*(n+1)+28+38)+(22*(n+1)+32+38)=88*n+310 by omega] using g

def family (k : Nat) : Z0 := H (2*k) (S1++rep [true,true] k++[true,false])
def cost (k : Nat) : Nat := 176*k+310

theorem seed : run0 tab 86 ⟨0,[],[]⟩ = some (family 0) := rfl

theorem growth (k : Nat) : run0 tab (cost k) (family k) = some (family (k+1)) := by
  have h := epoch (2*k) (rep [true,true] k++[true,false])
  simpa only [family,cost,rep,List.append_assoc,List.cons_append,List.nil_append,show 88*(2*k)+310=176*k+310 by omega,show 2*k+2=2*(k+1) by omega] using h

theorem never (m : Machine) (hm : compatible tab m) : NeverHalts m :=
  never_of_growth tab family 86 cost seed (by intro k; unfold cost; omega) growth m hm

#print axioms growth
#print axioms seed
#print axioms never
end BB6.Agent32Raw30OneREZeroLBR1
