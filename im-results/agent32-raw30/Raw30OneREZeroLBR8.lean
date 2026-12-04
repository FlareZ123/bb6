import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneREZeroLBR8
open BB6Coverage BB6Coverage.Agent31Pump

-- R8, F0 hole: 1RB0LA1RC1LF0RD1RE1LB1RA0LB0RB---1LD.
def tab : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨false,false,1⟩)
  | 4,true => some (some ⟨false,true,1⟩)
  | 5,true => some (some ⟨true,false,3⟩)
  | _,_ => none

def table : PartialMachine := tab
def P : List Bool := [false,false,false,true]
def Q : List Bool := [false,true,true,true]
def Q0 : List Bool := [false,true,true,true,true,true,true]
def I : List Bool := [true,false,false,false]
def pre : List Bool := [false,false,false,false,false,false,false,false,false,true]
def z3 : List Bool := [false,false,false]
def z4 : List Bool := [false,false,false,false]
def z6 : List Bool := [false,false,false,false,false,false]
def pair : List Bool := [false,true]
def enc : List Bool → List Bool
  | [] => [false]
  | false::w => z4++enc w
  | true::w => pair++pair++enc w

def inc : List Bool → List Bool
  | [] => [true]
  | false::w => true::w
  | true::w => false::inc w

def bits : Nat → List Bool
  | 0 => []
  | k+1 => inc (bits k)

def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def D (L R : List Bool) : Z0 := ⟨3,true::L,R⟩
def H (n : Nat) (R : List Bool) : Z0 := A [] (pre++rep P n++R)

theorem entry (R : List Bool) : run0 tab 34 (A [] (pre++R)) = some (D Q0 (P++R)) := rfl
theorem rstep (L R : List Bool) : run0 tab 4 (D L (P++R)) = some (D (Q++L) R) := rfl
theorem lstep (L R : List Bool) : run0 tab 16 (A (Q++L) (z6++R)) = some (A L (z6++I++R)) := rfl
theorem finish (R : List Bool) : run0 tab 19 (A Q0 (z6++R)) = some (A [] (pre++z3++R)) := rfl

theorem rotate (n : Nat) (R : List Bool) : z3++rep I n++R = rep P n++z3++R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc]
    change P ++ (z3++(rep I n++R)) = P ++ (rep P n++(z3++R))
    rw [← List.append_assoc z3, ih]
    simp only [List.append_assoc]

theorem forward (n : Nat) (R : List Bool) :
    run0 tab (34+4*(n+1)) (H n R) = some (D (Q++(rep Q n++Q0)) R) := by
  have h := sweepR tab 3 [true] [] P Q 4 rstep (n+1) Q0 R
  have h' : run0 tab (4*(n+1)) (D Q0 (P++rep P n++R)) = some (D (Q++(rep Q n++Q0)) R) := by
    simpa only [D,List.nil_append,List.cons_append,rep,List.append_assoc] using h
  have g := join0 (entry (rep P n++R)) h'
  simpa only [H,List.append_assoc] using g

theorem backward (n : Nat) (R : List Bool) :
    run0 tab (16*n+19) (A (rep Q n++Q0) (z6++R)) = some (H n (z3++R)) := by
  have h := sweepL tab 0 [] z6 Q I 16 lstep n Q0 R
  have h' : run0 tab (16*n) (A (rep Q n++Q0) (z6++R)) = some (A Q0 (z6++rep I n++R)) := by
    simpa only [A,List.nil_append,List.append_assoc] using h
  have g := join0 h' (finish (rep I n++R))
  unfold H
  have hr := rotate n R
  simp only [List.append_assoc] at g hr ⊢
  rw [hr] at g
  exact g

theorem carryPair (L R : List Bool) :
    run0 tab 10 (D (false::L) (pair++R)) = some (D (false::true::true::L) R) := rfl

theorem zeroStep (L R : List Bool) : run0 tab 1 (A (true::L) R) = some (A L (false::R)) := rfl

theorem zeroSweep (n : Nat) (L R : List Bool) :
    run0 tab n (A (rep [true] n++L) R) = some (A L (rep [false] n++R)) := by
  have h := sweepL tab 0 [] [] [true] [false] 1 zeroStep n L R
  simpa only [A,List.nil_append,Nat.one_mul] using h

theorem encHead (w : List Bool) : enc w = false::(enc w).tail := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> rfl

theorem turn (L R : List Bool) :
    run0 tab 25 (D (false::L) (z4++false::R)) = some (A (true::true::true::L) (true::false::true::false::R)) := rfl

theorem turnNil (L : List Bool) :
    run0 tab 25 (D (false::L) [false]) = some (A (true::true::true::L) [true,false,true,false]) := rfl

theorem repAdd (p : List Bool) (n k : Nat) : rep p (n+k) = rep p n ++ rep p k := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    have e : rep p (n+k+1) = rep p (n+k)++p := (rep_snoc p (n+k)).symm
    have f : rep p (k+1) = rep p k++p := (rep_snoc p k).symm
    change rep p (n+k+1) = rep p n++rep p (k+1)
    rw [e,ih,f,List.append_assoc]

def carryCost : List Bool → Nat → Nat
  | [], m => m+28
  | false::_, m => m+28
  | true::w, m => 20+carryCost w (m+4)

theorem carry (w : List Bool) (m : Nat) (L : List Bool) :
    run0 tab (carryCost w m) (D (false::(rep [true] m++L)) (enc w)) =
      some (A L (rep [false] (m+2)++enc (inc w))) := by
  induction w generalizing m with
  | nil =>
    have h := turnNil (rep [true] m++L)
    have h' := zeroSweep (m+3) L [true,false,true,false]
    have g := join0 h h'
    have eq1 : rep [false] (m+3)++[true,false,true,false] = rep [false] (m+2)++enc (inc []) := by
      rw [show m+3=(m+2)+1 by omega,repAdd,List.append_assoc]
      rfl
    rw [eq1] at g
    simpa only [enc,carryCost,rep,List.cons_append,List.append_assoc,show 25+(m+3)=m+28 by omega] using g
  | cons b w ih =>
    cases b with
    | false =>
      have h := turn (rep [true] m++L) (enc w).tail
      have h2 := zeroSweep (m+3) L (true::false::true::false::(enc w).tail)
      have g := join0 h h2
      have eq1 : rep [false] (m+3)++(true::false::true::false::(enc w).tail) = rep [false] (m+2)++enc (inc (false::w)) := by
        rw [show m+3=(m+2)+1 by omega,repAdd,List.append_assoc]
        cases w with
        | nil => rfl
        | cons b w => cases b <;> rfl
      rw [eq1] at g
      have eq2 : z4++false::(enc w).tail = enc (false::w) := congrArg (fun t => z4++t) (encHead w).symm
      rw [eq2] at g
      simpa only [carryCost,rep,List.cons_append,List.append_assoc,show 25+(m+3)=m+28 by omega] using g
    | true =>
      have h1 := carryPair (rep [true] m++L) (pair++enc w)
      have h2 := carryPair (true::true::(rep [true] m++L)) (enc w)
      have g := join0 h1 h2
      have h3 := ih (m+4)
      have h := join0 g h3
      have eq1 : rep [false] (m+4+2)++enc (inc w) = rep [false] (m+2)++enc (inc (true::w)) := by
        rw [show m+4+2=(m+2)+4 by omega,repAdd,List.append_assoc]
        rfl
      rw [eq1] at h
      simpa only [enc,carryCost,List.append_assoc] using h

theorem firstHalf (n : Nat) (w : List Bool) :
    run0 tab (20*n+67+carryCost w 5) (H n (pair++enc w)) = some (H n (z4++enc (inc w))) := by
  have h1 := forward n (pair++enc w)
  have h2 := carryPair (true::true::true::(rep Q n++Q0)) (enc w)
  have h3 := carry w 5 (rep Q n++Q0)
  have h4 := backward n (false::enc (inc w))
  have g := join0 (join0 (join0 h1 h2) h3) h4
  simpa only [z3,z4,List.cons_append,List.nil_append,show 34+4*(n+1)+10+carryCost w 5+(16*n+19)=20*n+67+carryCost w 5 by omega] using g

theorem turn2 (L R : List Bool) : run0 tab 31 (D (Q++L) (z4++false::R)) = some (A L (z6++[true,false,true,false]++R)) := rfl

theorem shift (n : Nat) (R : List Bool) : H n (P++R) = H (n+1) R := by
  have h : rep P n ++ P = rep P (n+1) := rep_snoc P n
  unfold H
  rw [← h]
  simp only [List.append_assoc]

theorem secondHalf (n : Nat) (w : List Bool) :
    run0 tab (20*n+88) (H n (z4++enc w)) = some (H (n+1) (pair++enc w)) := by
  have h1 := forward n (z4++enc w)
  have h2 := turn2 (rep Q n++Q0) (enc w).tail
  have eq1 : z4++false::(enc w).tail = z4++enc w := congrArg (fun t => z4++t) (encHead w).symm
  rw [eq1] at h2
  have h3 := backward n ([true,false,true,false]++(enc w).tail)
  have g := join0 (join0 h1 h2) h3
  have eq2 : z3++([true,false,true,false]++(enc w).tail) = P++(pair++enc w) := by
    cases w with
    | nil => rfl
    | cons b w => cases b <;> rfl
  rw [eq2,shift] at g
  simpa only [show 34+4*(n+1)+31+(16*n+19)=20*n+88 by omega] using g

def family (k : Nat) : Z0 := H k (pair++enc (bits k))
def cost (k : Nat) : Nat := 40*k+155+carryCost (bits k) 5

theorem seed : run0 tab 68 ⟨0,[],[]⟩ = some (family 0) := rfl

theorem growth (k : Nat) : run0 tab (cost k) (family k) = some (family (k+1)) := by
  have g := join0 (firstHalf k (bits k)) (secondHalf k (inc (bits k)))
  simpa only [family,cost,bits,show 20*k+67+carryCost (bits k) 5+(20*k+88)=40*k+155+carryCost (bits k) 5 by omega] using g

theorem never (m : Machine) (hm : compatible tab m) : NeverHalts m :=
  never_of_growth tab family 68 cost seed (by intro k; unfold cost; omega) growth m hm

#print axioms growth
#print axioms seed
#print axioms never
end BB6.Agent32Raw30OneREZeroLBR8
