import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A1REDoubling
open BB6Coverage BB6Coverage.Agent31Pump
inductive V where | zero | one | lf
def table (v : V) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,true,4⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,false,5⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some (match v with | .zero => ⟨false,false,2⟩ | .one => ⟨true,false,2⟩ | .lf => ⟨true,false,5⟩))
  | (5,false) => some (some ⟨true,false,0⟩)
  | (5,true) => some (some ⟨true,false,2⟩)
  | _ => none
def U := [true,true]
def Z := [true,false]
def A (R : List Bool) : Z0 := ⟨0,[],R⟩
def Q (n : Nat) (R : List Bool) : Z0 := ⟨0,false::rep U n,R⟩
def C (n : Nat) (R : List Bool) : Z0 := ⟨2,rep U n++[true],R⟩
def P (n : Nat) : Z0 := ⟨0,rep U (n+2),[]⟩
private theorem repAdd (P : List Bool) (m n : Nat) : rep P (m+n) = rep P m++rep P n := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [Nat.succ_add];simp only [rep,ih,List.append_assoc]
private theorem packetA (v : V) (L R : List Bool) :
    run0 (table v) 2 ⟨0,[false]++L,Z++R⟩ = some ⟨0,[false]++U++L,R⟩ := by cases v <;> rfl
private theorem readFirst (v : V) (R : List Bool) : run0 (table v) 2 (A (Z++R)) = some (Q 1 R) := by cases v <;> rfl
private theorem readPairs (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (2*(n+1)) (A (rep Z (n+1)++R)) = some (Q (n+1) R) := by
  have h := sweepR (table v) 0 [false] [] Z U 2 (packetA v) n (rep U 1) R
  have h' : run0 (table v) (2*n) (Q 1 (rep Z n++R)) = some (Q (n+1) R) := by
    simpa only [Q,repAdd,List.nil_append,List.append_assoc,List.cons_append] using h
  simpa only [rep,List.append_assoc,show 2+2*n=2*(n+1) by omega] using join0 (readFirst v (rep Z n++R)) h'
private theorem packetC (v : V) (L R : List Bool) :
    run0 (table v) 2 ⟨2,U++L,R⟩ = some ⟨2,L,Z++R⟩ := by cases v <;> rfl
private theorem drainOdd (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (2*n+2) (C n R) = some (A (rep Z (n+1)++R)) := by
  have h := sweepL (table v) 2 [] [] U Z 2 (packetC v) n [true] R
  have h' : run0 (table v) (2*n) (C n R) = some ⟨2,[true],rep Z n++R⟩ := by simpa only [C,List.nil_append] using h
  have h2 : ∀ R,run0 (table v) 2 ⟨2,[true],R⟩ = some (A (Z++R)) := by intro R;cases v <;> rfl
  simpa only [rep,List.append_assoc] using join0 h' (h2 (rep Z n++R))
private theorem enterC (v : V) (k : Nat) (R : List Bool) :
    run0 (table v) 2 (Q k (false::true::R)) = some (C (k+1) R) := by
  have e : rep U (k+1)++[true] = [true,true,true]++rep U k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [rep,U,List.cons_append,List.nil_append] at ih ⊢;rw [ih]
  rw [C,e];cases v <;> rfl
private theorem shift (v : V) (k : Nat) (R : List Bool) :
    run0 (table v) (4*(k+1)+6) (A (rep Z (k+1)++false::(Z++R))) = some (A (rep Z (k+3)++false::R)) := by
  have h1 := readPairs v k (false::(Z++R))
  have h2 := enterC v (k+1) (false::R)
  have h3 := drainOdd v (k+1+1) (false::R)
  have h := join0 (join0 h1 h2) h3
  simpa only [Z,List.cons_append,List.nil_append,show 2*(k+1)+2+(2*(k+1+1)+2)=4*(k+1)+6 by omega] using h
def loopCost (k : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 4*(k+1)+6+loopCost (k+2) j
private theorem loop (v : V) (k j : Nat) (R : List Bool) :
    run0 (table v) (loopCost k j) (A (rep Z (k+1)++false::(rep Z j++R))) =
      some (A (rep Z (k+1+2*j)++false::R)) := by
  induction j generalizing k with
  | zero => simp only [loopCost,rep,List.nil_append,run0]
  | succ j ih =>
    have h1 := shift v k (rep Z j++R)
    have h2 := ih (k+2)
    have h := join0 h1 h2
    simpa only [loopCost,rep,show k+2+1+2*j=k+1+2*(j+1) by omega,List.append_assoc] using h
private theorem begin (v : V) (R : List Bool) :
    run0 (table v) 7 ⟨2,[],Z++Z++R⟩ = some (A (Z++Z++false::R)) := by cases v <;> rfl
private theorem drainEven (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (2*n) ⟨2,rep U n,R⟩ = some ⟨2,[],rep Z n++R⟩ := by
  have h := sweepL (table v) 2 [] [] U Z 2 (packetC v) n [] R
  simpa only [List.nil_append,List.append_nil] using h
private theorem introZero (n : Nat) : run0 (table .zero) 2 (P n) = some ⟨2,rep U (n+2),[false]⟩ := by rfl
private theorem introOne (n : Nat) : run0 (table .one) 2 (P n) = some ⟨2,rep U (n+2),[true]⟩ := by rfl
private theorem stage (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (2*(n+2)+7+loopCost 1 n+2*(2+2*n)) ⟨2,rep U (n+2),R⟩ = some (Q (2+2*n) (false::R)) := by
  have h1 := drainEven v (n+2) R
  have e : rep Z (n+2)++R=Z++Z++(rep Z n++R) := by simp only [rep,List.append_assoc]
  rw [e] at h1
  have h2 := begin v (rep Z n++R)
  have h3 := loop v 1 n R
  have h4 := readPairs v (1+2*n) (false::R)
  rw [show 1+2*n+1=2+2*n by omega] at h4
  have h := join0 (join0 (join0 h1 h2) h3) h4
  exact h
private theorem finishBlank (v : V) (k : Nat) :
    run0 (table v) 7 (Q k []) = some ⟨0,rep U (k+2),[]⟩ := by
  have h : ∀ L,run0 (table v) 7 ⟨0,false::L,[]⟩ = some ⟨0,[true,true,true,true]++L,[]⟩ := by intro L;cases v <;> rfl
  simpa only [Q,rep,U,List.cons_append,List.nil_append,List.append_assoc] using h (rep U k)
private theorem finishZero (k : Nat) : run0 (table .zero) 7 (Q k [false,false]) = some ⟨0,rep U (k+2),[]⟩ := by
  have h : ∀ L,run0 (table .zero) 7 ⟨0,false::L,[false,false]⟩ = some ⟨0,[true,true,true,true]++L,[]⟩ := by intro L;rfl
  simpa only [Q,rep,U,List.cons_append,List.nil_append,List.append_assoc] using h (rep U k)
private theorem finishOne (v : V) (k : Nat) :
    run0 (table v) (2+(2*(k+1)+2)+2*(k+2)+7) (Q k [false,true]) = some ⟨0,rep U (k+4),[]⟩ := by
  have h1 := enterC v k []
  have h2 := drainOdd v (k+1) []
  have h3 := readPairs v (k+1) []
  simp only [List.append_nil] at h2 h3
  have h := join0 (join0 (join0 h1 h2) h3) (finishBlank v (k+2))
  exact h
def costBase (n : Nat) := 2+(2*(n+2)+7+loopCost 1 n+2*(2+2*n))
def tailOne (n : Nat) := 2+(2*(2+2*n+1)+2)+2*(2+2*n+2)+7
private theorem stepZero (n : Nat) : run0 (table .zero) (costBase n+7) (P n) = some (P (2*n+2)) := by
  have h := join0 (join0 (introZero n) (stage .zero n [false])) (finishZero (2+2*n))
  simpa only [P,costBase,show 2+2*n+2=2*n+2+2 by omega] using h
private theorem stepOne (n : Nat) : run0 (table .one) (costBase n+tailOne n) (P n) = some (P (2*n+4)) := by
  have h := join0 (join0 (introOne n) (stage .one n [true])) (finishOne .one (2+2*n))
  simpa only [P,costBase,tailOne,show 2+2*n+4=2*n+4+2 by omega] using h
def oddPhase (n : Nat) : Z0 := ⟨0,true::rep U (n+3),[]⟩
private theorem evenIntro (n : Nat) : run0 (table .lf) 3 (P n) = some (C (n+1) [true,true]) := by
  have e : rep U (n+1)++[true] = true::rep U (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [rep,U,List.cons_append,List.nil_append] at ih ⊢;rw [ih]
  rw [C,e];rfl
private theorem oddIntro (n : Nat) : run0 (table .lf) 3 (oddPhase n) = some ⟨2,rep U (n+3),[true,true]⟩ := by rfl
private theorem endEven (n : Nat) : run0 (table .lf) 2 (Q (n+2) [true,true]) = some (oddPhase n) := by rfl
private theorem evenOdd (n : Nat) : run0 (table .lf) (3+(2*(n+1)+2)+2*(n+2)+2) (P n) = some (oddPhase n) :=
  join0 (join0 (join0 (evenIntro n) (drainOdd .lf (n+1) [true,true])) (readPairs .lf (n+1) [true,true])) (endEven n)
private theorem finishTrue (k : Nat) : run0 (table .lf) 9 (Q k [true]) = some ⟨0,rep U (k+3),[]⟩ := by
  have h : ∀ L,run0 (table .lf) 9 ⟨0,false::L,[true]⟩ = some ⟨0,[true,true,true,true,true,true]++L,[]⟩ := by intro L;rfl
  simpa only [Q,rep,U,List.cons_append,List.nil_append,List.append_assoc] using h (rep U k)
private theorem finishLF (k : Nat) :
    run0 (table .lf) (2+(2*(k+1)+2)+2*(k+2)+9) (Q k [false,true,true]) = some ⟨0,rep U (k+5),[]⟩ := by
  exact join0 (join0 (join0 (enterC .lf k [true]) (drainOdd .lf (k+1) [true])) (readPairs .lf (k+1) [true])) (finishTrue (k+2))
def oddCost (n : Nat) := 3+(2*(n+3)+7+loopCost 1 (n+1)+2*(2+2*(n+1)))+(2+(2*(2+2*(n+1)+1)+2)+2*(2+2*(n+1)+2)+9)
private theorem oddEven (n : Nat) : run0 (table .lf) (oddCost n) (oddPhase n) = some (P (2*n+7)) := by
  have h := join0 (join0 (oddIntro n) (stage .lf (n+1) [true,true])) (finishLF (2+2*(n+1)))
  simpa only [oddCost,P,show 2+2*(n+1)+5=2*n+7+2 by omega] using h
private theorem stepLF (n : Nat) : run0 (table .lf) (3+(2*(n+1)+2)+2*(n+2)+2+oddCost n) (P n) = some (P (2*n+7)) := join0 (evenOdd n) (oddEven n)
def delta (v : V) : Nat := match v with | .zero => 2 | .one => 4 | .lf => 7
def param (v : V) : Nat → Nat
  | 0 => 0
  | n+1 => 2*param v n+delta v
def phase (v : V) (n : Nat) := P (param v n)
def epoch (v : V) (n : Nat) := let k := param v n; match v with
  | .zero => costBase k+7
  | .one => costBase k+tailOne k
  | .lf => 3+(2*(k+1)+2)+2*(k+2)+2+oddCost k
theorem entry (v : V) : run0 (table v) 7 ⟨0,[],[]⟩ = some (phase v 0) := by cases v <;> rfl
theorem growth (v : V) (n : Nat) : run0 (table v) (epoch v n) (phase v n) = some (phase v (n+1)) := by
  cases v with
  | zero => exact stepZero _
  | one => exact stepOne _
  | lf => exact stepLF _
theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (phase v) 7 (epoch v) (entry v)
    (fun n => by cases v <;> simp only [epoch,costBase,oddCost] <;> omega) (growth v) m hm
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A1REDoubling
