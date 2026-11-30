import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A1REMarkedDouble
open BB6Coverage BB6Coverage.Agent31Pump
inductive V where | le | lf
def table (v : V) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,true,4⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,false,5⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some (match v with | .le => ⟨true,false,2⟩ | .lf => ⟨true,false,5⟩))
  | (5,false) => some (some (match v with | .le => ⟨true,false,4⟩ | .lf => ⟨false,false,0⟩))
  | (5,true) => some (some ⟨true,false,2⟩)
  | _ => none
def U := [true,true]
def Z := [true,false]
def mark : V → List Bool | .le => [false] | .lf => [false,true,true]
def A (v : V) (R : List Bool) : Z0 := match v with
  | .le => ⟨4,[],R⟩
  | .lf => ⟨0,[],[false,false,true]++R⟩
def Q (v : V) (n : Nat) (R : List Bool) : Z0 := ⟨0,false::(rep U n++mark v),R⟩
def C (v : V) (n : Nat) (R : List Bool) : Z0 := ⟨2,rep U n++true::mark v,R⟩
def P (v : V) (n : Nat) : Z0 := ⟨0,rep U (n+2)++mark v,[]⟩
def readCost : V → Nat | .le => 4 | .lf => 5
def turnCost : V → Nat | .le => 2 | .lf => 7
private theorem repAdd (P : List Bool) (m n : Nat) : rep P (m+n) = rep P m++rep P n := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [Nat.succ_add];simp only [rep,ih,List.append_assoc]
private theorem packetA (v : V) (L R : List Bool) :
    run0 (table v) 2 ⟨0,[false]++L,Z++R⟩ = some ⟨0,[false]++U++L,R⟩ := by cases v <;> rfl
private theorem readFirst (v : V) (R : List Bool) : run0 (table v) (readCost v) (A v (Z++R)) = some (Q v 1 R) := by cases v <;> rfl
private theorem readPairs (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (readCost v+2*n) (A v (rep Z (n+1)++R)) = some (Q v (n+1) R) := by
  have h := sweepR (table v) 0 [false] [] Z U 2 (packetA v) n (rep U 1++mark v) R
  have h' : run0 (table v) (2*n) (Q v 1 (rep Z n++R)) = some (Q v (n+1) R) := by
    simpa only [Q,repAdd,List.nil_append,List.append_assoc,List.cons_append] using h
  simpa only [rep,List.append_assoc] using join0 (readFirst v (rep Z n++R)) h'
private theorem packetC (v : V) (L R : List Bool) :
    run0 (table v) 2 ⟨2,U++L,R⟩ = some ⟨2,L,Z++R⟩ := by cases v <;> rfl
private theorem drainOdd (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (2*n+turnCost v) (C v n R) = some (A v (rep Z (n+1)++R)) := by
  have h := sweepL (table v) 2 [] [] U Z 2 (packetC v) n (true::mark v) R
  have h' : run0 (table v) (2*n) (C v n R) = some ⟨2,true::mark v,rep Z n++R⟩ := by simpa only [C,List.nil_append] using h
  have h2 : ∀ R,run0 (table v) (turnCost v) ⟨2,true::mark v,R⟩ = some (A v (Z++R)) := by intro R;cases v <;> rfl
  simpa only [rep,List.append_assoc] using join0 h' (h2 (rep Z n++R))
private theorem enterC (v : V) (k : Nat) (R : List Bool) :
    run0 (table v) 2 (Q v k (false::true::R)) = some (C v (k+1) R) := by
  have e : rep U (k+1)++true::mark v = [true,true,true]++(rep U k++mark v) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [rep,U,List.cons_append,List.nil_append] at ih ⊢;rw [ih]
  rw [C,e];cases v <;> rfl
private theorem shift (v : V) (k : Nat) (R : List Bool) :
    run0 (table v) (readCost v+2*k+2+(2*(k+2)+turnCost v)) (A v (rep Z (k+1)++false::(Z++R))) = some (A v (rep Z (k+3)++false::R)) := by
  have h1 := readPairs v k (false::(Z++R))
  have h2 := enterC v (k+1) (false::R)
  have h3 := drainOdd v (k+2) (false::R)
  have h := join0 (join0 h1 h2) h3
  simpa only [Z,List.cons_append,List.nil_append] using h
def loopCost (v : V) (k : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => readCost v+2*k+2+(2*(k+2)+turnCost v)+loopCost v (k+2) j
private theorem loop (v : V) (k j : Nat) (R : List Bool) :
    run0 (table v) (loopCost v k j) (A v (rep Z (k+1)++false::(rep Z j++R))) =
      some (A v (rep Z (k+1+2*j)++false::R)) := by
  induction j generalizing k with
  | zero => simp only [loopCost,rep,List.nil_append,run0]
  | succ j ih =>
    have h1 := shift v k (rep Z j++R)
    have h2 := ih (k+2)
    have h := join0 h1 h2
    simpa only [loopCost,rep,show k+2+1+2*j=k+1+2*(j+1) by omega,List.append_assoc] using h
def beginCost : V → Nat | .le => 7 | .lf => 12
private theorem begin (v : V) (R : List Bool) :
    run0 (table v) (beginCost v) ⟨2,mark v,Z++Z++R⟩ = some (A v (Z++Z++false::R)) := by cases v <;> rfl
private theorem drainEven (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (2*n) ⟨2,rep U n++mark v,R⟩ = some ⟨2,mark v,rep Z n++R⟩ := by
  have h := sweepL (table v) 2 [] [] U Z 2 (packetC v) n (mark v) R
  simpa only [List.nil_append] using h
private theorem introLE (n : Nat) : run0 (table .le) 2 (P .le n) = some ⟨2,rep U (n+2)++mark .le,[true]⟩ := by rfl
private theorem stage (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (2*(n+2)+beginCost v+loopCost v 1 n+(readCost v+2*(1+2*n))) ⟨2,rep U (n+2)++mark v,R⟩ = some (Q v (2+2*n) (false::R)) := by
  have h1 := drainEven v (n+2) R
  have e : rep Z (n+2)++R=Z++Z++(rep Z n++R) := by simp only [rep,List.append_assoc]
  rw [e] at h1
  have h2 := begin v (rep Z n++R)
  have h3 := loop v 1 n R
  have h4 := readPairs v (1+2*n) (false::R)
  have e2 : 1+2*n+1=2+2*n := by omega
  rw [e2] at h4
  exact join0 (join0 (join0 h1 h2) h3) h4
private theorem finishBlank (v : V) (k : Nat) :
    run0 (table v) 7 (Q v k []) = some ⟨0,rep U (k+2)++mark v,[]⟩ := by
  have h : ∀ L,run0 (table v) 7 ⟨0,false::L,[]⟩ = some ⟨0,[true,true,true,true]++L,[]⟩ := by intro L;cases v <;> rfl
  simpa only [Q,rep,U,List.cons_append,List.nil_append,List.append_assoc] using h (rep U k++mark v)
private theorem finishOne (v : V) (k : Nat) :
    run0 (table v) (2+(2*(k+1)+turnCost v)+(readCost v+2*(k+1))+7) (Q v k [false,true]) = some ⟨0,rep U (k+4)++mark v,[]⟩ := by
  have h1 := enterC v k []
  have h2 := drainOdd v (k+1) []
  have h3 := readPairs v (k+1) []
  exact join0 (join0 (join0 h1 h2) h3) (finishBlank v (k+2))
def stageCost (v : V) (n : Nat) := 2*(n+2)+beginCost v+loopCost v 1 n+(readCost v+2*(1+2*n))
def tailCost (v : V) (k : Nat) := 2+(2*(k+1)+turnCost v)+(readCost v+2*(k+1))
def evenCost (n : Nat) := 2+stageCost .le n+(tailCost .le (2+2*n)+7)
private theorem stepLE (n : Nat) : run0 (table .le) (evenCost n) (P .le n) = some (P .le (2*n+4)) := by
  have h := join0 (join0 (introLE n) (stage .le n [true])) (finishOne .le (2+2*n))
  simpa only [P,evenCost,stageCost,tailCost,show 2+2*n+4=2*n+4+2 by omega] using h
def oddPhase (n : Nat) : Z0 := ⟨0,true::(rep U (n+3)++mark .lf),[]⟩
private theorem evenIntro (n : Nat) : run0 (table .lf) 3 (P .lf n) = some (C .lf (n+1) [true,true]) := by
  have e : rep U (n+1)++true::mark .lf = true::(rep U (n+1)++mark .lf) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [rep,U,List.cons_append,List.nil_append] at ih ⊢;rw [ih]
  rw [C,e];rfl
private theorem oddIntro (n : Nat) : run0 (table .lf) 3 (oddPhase n) = some ⟨2,rep U (n+3)++mark .lf,[true,true]⟩ := by rfl
private theorem endEven (n : Nat) : run0 (table .lf) 2 (Q .lf (n+2) [true,true]) = some (oddPhase n) := by rfl
def evenOddCost (n : Nat) := 3+(2*(n+1)+turnCost .lf)+(readCost .lf+2*(n+1))+2
private theorem evenOdd (n : Nat) : run0 (table .lf) (evenOddCost n) (P .lf n) = some (oddPhase n) :=
  join0 (join0 (join0 (evenIntro n) (drainOdd .lf (n+1) [true,true])) (readPairs .lf (n+1) [true,true])) (endEven n)
private theorem finishTrue (k : Nat) : run0 (table .lf) 9 (Q .lf k [true]) = some ⟨0,rep U (k+3)++mark .lf,[]⟩ := by
  have h : ∀ L,run0 (table .lf) 9 ⟨0,false::L,[true]⟩ = some ⟨0,[true,true,true,true,true,true]++L,[]⟩ := by intro L;rfl
  simpa only [Q,rep,U,List.cons_append,List.nil_append,List.append_assoc] using h (rep U k++mark .lf)
private theorem finishLF (k : Nat) :
    run0 (table .lf) (tailCost .lf k+9) (Q .lf k [false,true,true]) = some ⟨0,rep U (k+5)++mark .lf,[]⟩ := by
  exact join0 (join0 (join0 (enterC .lf k [true]) (drainOdd .lf (k+1) [true])) (readPairs .lf (k+1) [true])) (finishTrue (k+2))
def oddCost (n : Nat) := 3+stageCost .lf (n+1)+(tailCost .lf (2+2*(n+1))+9)
private theorem oddEven (n : Nat) : run0 (table .lf) (oddCost n) (oddPhase n) = some (P .lf (2*n+7)) := by
  have h := join0 (join0 (oddIntro n) (stage .lf (n+1) [true,true])) (finishLF (2+2*(n+1)))
  simpa only [oddCost,stageCost,P,show 2+2*(n+1)+5=2*n+7+2 by omega] using h
def param (v : V) : Nat → Nat
  | 0 => match v with | .le => 4 | .lf => 3
  | n+1 => 2*param v n+(match v with | .le => 4 | .lf => 7)
def phase (v : V) (n : Nat) := P v (param v n)
def epoch (v : V) (n : Nat) := let k := param v n; match v with
  | .le => evenCost k
  | .lf => evenOddCost k+oddCost k
def entryTime : V → Nat | .le => 53 | .lf => 44
theorem entry (v : V) : run0 (table v) (entryTime v) ⟨0,[],[]⟩ = some (phase v 0) := by cases v <;> rfl
theorem growth (v : V) (n : Nat) : run0 (table v) (epoch v n) (phase v n) = some (phase v (n+1)) := by
  cases v with
  | le => exact stepLE _
  | lf => exact join0 (evenOdd _) (oddEven _)
theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (phase v) (entryTime v) (epoch v) (entry v)
    (fun n => by cases v <;> simp only [epoch,evenCost,evenOddCost,oddCost] <;> omega) (growth v) m hm
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A1REMarkedDouble
