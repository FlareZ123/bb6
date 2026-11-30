import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A1REDouble
open BB6Coverage BB6Coverage.Agent31Pump
def p : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,true,4⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,true,2⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,false,5⟩)
  | (4,true) => some (some ⟨false,true,5⟩)
  | (5,true) => some (some ⟨false,false,0⟩)
  | _ => none
def U (n : Nat) := rep [true] n
def O (n : Nat) := rep [false] n
private theorem packetA (L R : List Bool) :
    run0 p 3 ⟨0,[true]++L,[false]++R⟩ = some ⟨0,L,[false]++[true]++R⟩ := by rfl
private theorem firstA (L : List Bool) :
    run0 p 3 ⟨0,true::L,[]⟩ = some ⟨0,L,[false,true]⟩ := by rfl
private theorem leftDrain (n : Nat) : run0 p (3*(n+1)) ⟨0,U (n+1),[]⟩ = some ⟨0,[],false::U (n+1)⟩ := by
  have h := sweepL p 0 [] [false] [true] [true] 3 packetA n [] [true]
  have g := join0 (firstA (U n)) (by simpa only [U,List.nil_append,List.append_nil,List.cons_append] using h : run0 p (3*n) ⟨0,U n,[false,true]⟩ = some ⟨0,[],false::(U n++[true])⟩)
  have e : U n++[true]=U (n+1) := by rw [U,rep_snoc];rfl
  rw [e] at g
  simpa only [U,rep,List.cons_append,List.nil_append,show 3+3*n=3*(n+1) by omega] using g
def C (n : Nat) (L : List Bool) : Z0 := ⟨2,(U n).headD false::L,(U n).tail⟩
private theorem cScan (n : Nat) (L : List Bool) : run0 p n (C n L) = some ⟨2,false::(O n++L),[]⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h : run0 p 1 (C (n+1) L) = some (C n (false::L)) := by rfl
    have g := join0 h (ih (false::L))
    have e : O n++false::L=O (n+1)++L := by
      change O n++([false]++L)=O (n+1)++L
      rw [← List.append_assoc];congr 1;exact rep_snoc [false] n
    rw [e] at g
    simpa only [Nat.add_comm 1 n] using g
private theorem packetD (L R : List Bool) : run0 p 1 ⟨3,[false]++L,R⟩ = some ⟨3,L,[true]++R⟩ := by rfl
private theorem dTurn (L : List Bool) (n : Nat) : run0 p 2 ⟨3,[true,true]++L,U (n+2)⟩ = some ⟨0,[true,true,true,true]++L,U n⟩ := by rfl
private theorem convertC (L : List Bool) (n : Nat) : run0 p (n+1+(n+2)+2) (C n ([true,true]++L)) = some ⟨0,[true,true,true,true]++L,U n⟩ := by
  have h1 := cScan n ([true,true]++L)
  have h2 : run0 p 1 ⟨2,false::(O n++([true,true]++L)),[]⟩ = some ⟨3,O (n+2)++([true,true]++L),[]⟩ := by rfl
  have h3 := sweepL p 3 [] [] [false] [true] 1 packetD (n+2) ([true,true]++L) []
  have h3' : run0 p (n+2) ⟨3,O (n+2)++([true,true]++L),[]⟩ = some ⟨3,[true,true]++L,U (n+2)⟩ := by simpa only [O,U,List.nil_append,List.append_nil,Nat.one_mul] using h3
  exact join0 (join0 (join0 h1 h2) h3') (dTurn L n)
private theorem convert (L : List Bool) (n : Nat) : run0 p (2*n+7) ⟨0,false::L,false::U n⟩ = some ⟨0,[true,true,true,true]++L,U n⟩ := by
  have h1 : run0 p 2 ⟨0,false::L,false::U n⟩ = some (C n ([true,true]++L)) := by rfl
  simpa only [show 2+(n+1+(n+2)+2)=2*n+7 by omega] using join0 h1 (convertC L n)
private theorem convertBlank (n : Nat) : run0 p (2*n+7) ⟨0,[],false::U n⟩ = some ⟨0,U 4,U n⟩ := by
  have h1 : run0 p 2 ⟨0,[],false::U n⟩ = some (C n [true,true]) := by rfl
  have h := join0 h1 (convertC [] n)
  rw [show 2+(n+1+(n+2)+2)=2*n+7 by omega] at h
  exact h
private theorem transfer (m n : Nat) : run0 p (2*n+10) ⟨0,true::U m,U (n+2)⟩ = some ⟨0,U (m+5),U n⟩ := by
  have h1 : run0 p 3 ⟨0,true::U m,U (n+2)⟩ = some ⟨0,false::true::U m,false::U n⟩ := by rfl
  have h2 := convert (true::U m) n
  simpa only [U,rep,List.cons_append,List.nil_append,show 3+(2*n+7)=2*n+10 by omega] using join0 h1 h2
def loopCost : Nat → Nat
  | 0 => 0
  | k+1 => 4*k+10+loopCost k
private theorem loop (k m : Nat) : run0 p (loopCost k) ⟨0,U (m+1),U (2*k)⟩ = some ⟨0,U (m+1+4*k),[]⟩ := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    have h1 := transfer m (2*k)
    have h2 := ih (m+4)
    have h := join0 h1 (by simpa only [show m+4+1=m+5 by omega] using h2)
    simpa only [loopCost,show 2*(k+1)=2*k+2 by omega,show 2*(2*k)+10=4*k+10 by omega,show m+4+1+4*k=m+1+4*(k+1) by omega,U,rep,List.cons_append,List.nil_append] using h
def param : Nat → Nat | 0 => 2 | n+1 => 2*param n+2
def phase (n : Nat) : Z0 := ⟨0,U (2*param n),[]⟩
def epoch (n : Nat) := 3*(2*param n)+(2*(2*param n)+7)+loopCost (param n)
private theorem paramPos (n : Nat) : 0<param n := by cases n <;> simp [param]
theorem entry : run0 p 7 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem growth (n : Nat) : run0 p (epoch n) (phase n) = some (phase (n+1)) := by
  have hp := paramPos n
  have e : 2*param n-1+1=2*param n := by omega
  have h1 := leftDrain (2*param n-1)
  rw [e] at h1
  have h2 := convertBlank (2*param n)
  have h3 := loop (param n) 3
  have h := join0 (join0 h1 h2) h3
  simpa only [phase,epoch,param,show 3+1+4*param n=2*(2*param n+2) by omega] using h
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p phase 7 epoch entry (fun n => by simp only [epoch]; omega) growth m hm
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A1REDouble
