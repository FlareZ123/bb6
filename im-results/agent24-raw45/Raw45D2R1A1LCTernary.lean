import Raw45CounterPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A1LCTernary
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,false,2⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,false,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨false,false,5⟩)
  | (4,true) => some (some ⟨true,false,4⟩)
  | (5,false) => some (some ⟨false,true,2⟩)
  | _ => none

def I : List Bool := [true,true]
def J : List Bool := [false,true]
def K : List Bool := [true,false]
def marker : List Bool := [true,false,false]
def A (n : Nat) (R : List Bool) : Z0 :=
  ⟨1,R.headD false::(rep I n++marker),R.tail⟩
private theorem put (n : Nat) (R : List Bool) :
    run0 table 2 (A n (K++R)) = some (A (n+1) R) := by rfl
private theorem pre1 (n : Nat) (R : List Bool) :
    run0 table 3 (A n (I++R)) = some ⟨4,rep I n++marker,J++R⟩ := by rfl
private theorem pre2 (n : Nat) (R : List Bool) :
    run0 table 3 (A n (J++R)) = some ⟨4,rep I n++marker,K++R⟩ := by rfl
private theorem packet (L R : List Bool) :
    run0 table 2 ⟨4,I++L,R⟩ = some ⟨4,L,I++R⟩ := by rfl
private theorem turn (R : List Bool) :
    run0 table 5 ⟨4,marker,R⟩ = some (A 0 R) := by rfl
private theorem drain (n : Nat) (R : List Bool) :
    run0 table (2*n+5) ⟨4,rep I n++marker,R⟩ = some (A 0 (rep I n++R)) := by
  have h : run0 table (2*n) ⟨4,rep I n++marker,R⟩ = some ⟨4,marker,rep I n++R⟩ := by
    simpa only [List.nil_append] using sweepL table 4 [] [] I I 2 packet n marker R
  exact join0 h (turn (rep I n++R))
private theorem reset1 (n : Nat) (R : List Bool) :
    run0 table (3+(2*n+5)) (A n (I++R)) = some (A 0 (rep I n++J++R)) := by
  simpa only [List.append_assoc] using join0 (pre1 n R) (drain n (J++R))
private theorem reset2 (n : Nat) (R : List Bool) :
    run0 table (3+(2*n+5)) (A n (J++R)) = some (A 0 (rep I n++K++R)) := by
  simpa only [List.append_assoc] using join0 (pre2 n R) (drain n (K++R))

def countCost : Nat → Nat
  | 0 => 0
  | n+1 => 3*countCost n+4*n+18

theorem countDown (n : Nat) (R : List Bool) :
    run0 table (countCost n) (A 0 (rep I n++R)) = some (A n R) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (I++R)
    have e : rep I (n+1)++R = rep I n++(I++R) := by
      rw [← List.append_assoc,rep_snoc];rfl
    rw [← e] at h1
    have h2 := reset1 n R
    have h3 : run0 table (countCost n) (A 0 (rep I n++J++R)) = some (A n (J++R)) := by
      simpa only [List.append_assoc] using ih (J++R)
    have h4 := reset2 n R
    have h5 : run0 table (countCost n) (A 0 (rep I n++K++R)) = some (A n (K++R)) := by
      simpa only [List.append_assoc] using ih (K++R)
    have H := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) (put n R)
    have t : countCost n+(3+(2*n+5))+countCost n+(3+(2*n+5))+countCost n+2=countCost (n+1) := by
      simp only [countCost];omega
    simpa only [t] using H

def phase (n : Nat) : Z0 := ⟨0,[true,true,true]++rep I (2*n+2)++marker,[]⟩
def epoch (n : Nat) : Nat := 3+(2*(2*n+2)+5)+countCost (2*n+2)+10
private theorem prelude (L : List Bool) :
    run0 table 3 ⟨0,[true,true,true]++L,[]⟩ = some ⟨4,L,[true,false,true]⟩ := by rfl
private theorem overflow (L : List Bool) :
    run0 table 10 ⟨1,true::L,[false,true]⟩ = some ⟨0,[true,true,true,true,true,true,true]++L,[]⟩ := by rfl

theorem entry : run0 table 25 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem growth (n : Nat) : run0 table (epoch n) (phase n) = some (phase (n+1)) := by
  have h1 : run0 table 3 (phase n) = some ⟨4,rep I (2*n+2)++marker,[true,false,true]⟩ := by
    simpa only [phase,List.append_assoc] using prelude (rep I (2*n+2)++marker)
  have h2 := drain (2*n+2) [true,false,true]
  have h3 := countDown (2*n+2) [true,false,true]
  have h4 : run0 table 10 (A (2*n+2) [true,false,true]) = some (phase (n+1)) := by
    have e : 2*(n+1)+2 = (2*n+2)+1+1 := by omega
    unfold phase
    rw [e]
    simpa only [A,rep,I,List.append_assoc,List.cons_append,List.nil_append,List.headD_cons,List.tail_cons] using
      overflow (rep I (2*n+2)++marker)
  exact join0 (join0 (join0 h1 h2) h3) h4

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 25 epoch entry
    (fun n => by simp only [epoch]; omega) growth m hm

#print axioms countDown
#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A1LCTernary
