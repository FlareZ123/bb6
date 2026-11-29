import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D12V20Sweeps
open BB6Coverage BB6Coverage.Agent31Pump

def fourOnes : List Bool := [true,true,true,true]
def Q : List Bool := [true,false,true,false]
def QL : List Bool := [false,true,false,true]
def cap : List Bool := [true,false,true]
def triple : List Bool := [true,true,true]
def pair : List Bool := [true,false]

theorem replicate_add_true (a b : Nat) : List.replicate (a+b) true = List.replicate a true ++ List.replicate b true := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [List.replicate_succ, ih, List.cons_append]

theorem rep_ones (n : Nat) : rep fourOnes n = List.replicate (4*n) true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih,show 4*(n+1)=4+4*n by omega,replicate_add_true]
    rfl

theorem pair_commute (n : Nat) : pair++rep Q n = rep Q n++pair := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,← List.append_assoc,show pair++Q=Q++pair by rfl,List.append_assoc,ih,List.append_assoc]

/-- Two distinct exact rows, not a state relabeling of the whole table. -/
def p (b : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,if b then 4 else 5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,_ => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,true,2⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨false,false,if b then 5 else 4⟩)
  | 4,true => some (some ⟨true,false,if b then 2 else 0⟩)
  | 5,true => some (some ⟨true,false,if b then 0 else 2⟩)
  | _,_ => none

def family (k : Nat) : Z0 := ⟨0,[],rep Q k++cap⟩

theorem first (b : Bool) : run0 (p b) 8 ⟨0,[],[]⟩ = some (family 0) := by cases b <;> rfl

theorem enter (b : Bool) (R : List Bool) :
    run0 (p b) 2 ⟨0,[],pair++R⟩ = some ⟨0,[false,true,true],R⟩ := by cases b <;> rfl

theorem rightAtom (b : Bool) (L R : List Bool) :
    run0 (p b) 4 ⟨0,[false]++L,[]++Q++R⟩ = some ⟨0,[false]++fourOnes++L,[]++R⟩ := by cases b <;> rfl

theorem turn (b : Bool) (L : List Bool) :
    run0 (p b) 8 ⟨0,[false]++L,[true]⟩ = some ⟨0,[true]++L,cap⟩ := by cases b <;> rfl

theorem leftAtom (b : Bool) (L R : List Bool) :
    run0 (p b) 6 ⟨0,[]++fourOnes++L,[]++R⟩ = some ⟨0,[]++L,[]++Q++R⟩ := by cases b <;> rfl

theorem finish (b : Bool) (R : List Bool) :
    run0 (p b) 8 ⟨0,triple,R⟩ = some ⟨0,[],Q++R⟩ := by cases b <;> rfl

theorem rotateOne (k : Nat) : [true]++(rep fourOnes k++[true,true]) = rep fourOnes k++triple := by
  rw [rep_ones]
  change List.replicate 1 true ++ (List.replicate (4*k) true ++ List.replicate 2 true) = List.replicate (4*k) true ++ List.replicate 3 true
  simp only [← replicate_add_true]
  rw [show 1+(4*k+2)=4*k+3 by omega]

theorem growth (b : Bool) (k : Nat) : run0 (p b) (18+10*k) (family k) = some (family (k+1)) := by
  have h1 := enter b (rep Q k++[true])
  have he : pair++(rep Q k++[true]) = rep Q k++cap := by
    rw [← List.append_assoc,pair_commute,List.append_assoc]; rfl
  rw [he] at h1
  have h2 := sweepR (p b) 0 [false] [] Q fourOnes 4 (rightAtom b) k [true,true] [true]
  simp only [List.nil_append,List.append_assoc] at h2
  have h3 := turn b (rep fourOnes k++[true,true])
  rw [rotateOne] at h3
  have h4 := sweepL (p b) 0 [] [] fourOnes Q 6 (leftAtom b) k triple cap
  simp only [List.nil_append] at h4
  have h5 := finish b (rep Q k++cap)
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  simpa only [family,rep,List.append_assoc,show 2+4*k+8+6*k+8=18+10*k by omega] using H

-- The third row has a different six-step forward sweep and two-step return.
def pThird : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,3⟩)
  | 2,_ => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,true,2⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,true => some (some ⟨false,false,4⟩)
  | _,_ => none

def capThird : List Bool := [false,true,true]
def sixOnes : List Bool := [true,true,true,true,true,true]
def outSix : List Bool := [false,true,false,true,false,true]
def familyThird (k : Nat) : Z0 := ⟨4,[],rep QL (k+1)++capThird⟩

theorem firstThird : run0 pThird 27 ⟨0,[],[]⟩ = some (familyThird 0) := by rfl

theorem enterThird (R : List Bool) : run0 pThird 1 ⟨4,[],[false]++R⟩ = some ⟨0,[false,true],R⟩ := by rfl

theorem rightThird (L R : List Bool) :
    run0 pThird 6 ⟨0,[false]++L,[]++Q++R⟩ = some ⟨0,[false]++fourOnes++L,[]++R⟩ := by rfl

theorem turnThird (L : List Bool) :
    run0 pThird 10 ⟨0,[false]++L,[true,true]⟩ = some ⟨4,[true,true,true,true,true]++L,[true]⟩ := by rfl

theorem leftThird (L R : List Bool) :
    run0 pThird 4 ⟨4,[]++fourOnes++L,[]++R⟩ = some ⟨4,[]++L,[]++QL++R⟩ := by rfl

theorem finishThird (R : List Bool) :
    run0 pThird 6 ⟨4,sixOnes,R⟩ = some ⟨4,[],outSix++R⟩ := by rfl

theorem rotateThird (n : Nat) : [false]++rep Q n = rep QL n++[false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,rep,← List.append_assoc,show [false]++Q=QL++[false] by rfl,List.append_assoc,ih,List.append_assoc]

theorem onesThird (n : Nat) : [true,true,true,true,true]++(rep fourOnes n++[true]) = rep fourOnes n++sixOnes := by
  rw [rep_ones]
  change List.replicate 5 true ++ (List.replicate (4*n) true ++ List.replicate 1 true) = List.replicate (4*n) true ++ List.replicate 6 true
  simp only [← replicate_add_true]
  rw [show 5+(4*n+1)=4*n+6 by omega]

theorem outThird (n : Nat) : outSix++(rep QL n++[true]) = rep QL (n+1)++capThird := by
  have hc : [false,true]++rep QL n = rep QL n++[false,true] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [rep,← List.append_assoc,show [false,true]++QL=QL++[false,true] by rfl,List.append_assoc,ih,List.append_assoc]
  change (QL++[false,true])++(rep QL n++[true]) = _
  simp only [List.append_assoc,← List.append_assoc [false,true] (rep QL n) [true],hc,rep]
  rfl

theorem growthThird (k : Nat) : run0 pThird (27+10*k) (familyThird k) = some (familyThird (k+1)) := by
  have h1 := enterThird (rep Q (k+1)++[true,true])
  have he : [false]++(rep Q (k+1)++[true,true]) = rep QL (k+1)++capThird := by
    rw [← List.append_assoc,rotateThird,List.append_assoc]; rfl
  rw [he] at h1
  have h2 := sweepR pThird 0 [false] [] Q fourOnes 6 rightThird (k+1) [true] [true,true]
  simp only [List.nil_append,List.append_assoc] at h2
  have h3 := turnThird (rep fourOnes (k+1)++[true])
  rw [onesThird] at h3
  have h4 := sweepL pThird 4 [] [] fourOnes QL 4 leftThird (k+1) sixOnes [true]
  simp only [List.nil_append] at h4
  have h5 := finishThird (rep QL (k+1)++[true])
  rw [outThird] at h5
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  simpa only [familyThird,show 1+6*(k+1)+10+4*(k+1)+6=27+10*k by omega] using H

theorem never (b : Bool) (m : Machine) (hm : compatible (p b) m) : NeverHalts m :=
  never_of_growth (p b) family 8 (fun k => 18+10*k) (first b) (by intro k; omega) (growth b) m hm

theorem neverThird (m : Machine) (hm : compatible pThird m) : NeverHalts m :=
  never_of_growth pThird familyThird 27 (fun k => 27+10*k) firstThird (by intro k; omega) growthThird m hm

#print axioms growth
#print axioms growthThird
#print axioms never
#print axioms neverThird
end BB6.Agent49.Box27D12V20Sweeps
