import Raw45CounterPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A1RETernary
open BB6Coverage BB6Coverage.Agent31Pump

inductive V where | ra | rb | rd

def table (v : V) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,true,4⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,false,4⟩)
  | (4,true) => some (some ⟨false,false,5⟩)
  | (5,false) => some (some (match v with
    | .ra => ⟨false,true,0⟩ | .rb => ⟨false,true,1⟩ | .rd => ⟨false,true,3⟩))
  | (5,true) => some (some ⟨true,false,5⟩)
  | _ => none

def base : V → Nat | .ra => 0 | .rb => 1 | .rd => 2
def start : V → Nat | .ra => 4 | .rb => 3 | .rd => 3
def entryTime : V → Nat | .ra => 103 | .rb => 38 | .rd => 63

def U (n : Nat) := rep [true] n
def H := [true,true]
def M := [true,false]
def L := [false,true]
def A (v : V) (n : Nat) (R : List Bool) : Z0 :=
  ⟨0,R.headD false :: (U (2*n+base v)++[false]),R.tail⟩
private theorem repAdd (P : List Bool) (m n : Nat) : rep P (m+n) = rep P m++rep P n := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [Nat.succ_add]; simp only [rep,ih,List.append_assoc]
private theorem repMult (P : List Bool) (w n : Nat) : rep (rep P w) n = rep P (w*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,Nat.mul_succ,Nat.add_comm (w*n),repAdd]
private theorem pairs (n : Nat) : rep H n = U (2*n) := repMult [true] 2 n

private theorem put (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) 2 (A v n (L++R)) = some (A v (n+1) R) := by
  have e : 2*(n+1)+base v = 2+(2*n+base v) := by omega
  have h : U (2+(2*n+base v)) = [true,true]++U (2*n+base v) := by
    exact repAdd [true] 2 (2*n+base v)
  simp only [A,e,h,List.append_assoc]
  cases v <;> rfl

private theorem sweepPacket (v : V) (l r : List Bool) :
    run0 (table v) 1 ⟨5,[true]++l,r⟩ = some ⟨5,l,[true]++r⟩ := by cases v <;> rfl
private theorem turn (v : V) (R : List Bool) :
    run0 (table v) (base v+1) ⟨5,[false],U (base v)++R⟩ = some (A v 0 R) := by cases v <;> rfl
private theorem drain (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (n+2*base v+1) ⟨5,U (n+base v)++[false],R⟩ = some (A v 0 (U n++R)) := by
  have h : run0 (table v) (n+base v) ⟨5,U (n+base v)++[false],R⟩ =
      some ⟨5,[false],U (n+base v)++R⟩ := by
    simpa only [U,List.nil_append,Nat.one_mul] using
      sweepL (table v) 5 [] [] [true] [true] 1 (sweepPacket v) (n+base v) [false] R
  have e : U (n+base v)++R = U (base v)++(U n++R) := by
    rw [show n+base v=base v+n by omega];simp only [U,repAdd,List.append_assoc]
  rw [e] at h
  simpa only [show n+base v+(base v+1)=n+2*base v+1 by omega] using join0 h (turn v _)
private theorem enterHigh (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) 2 (A v n (H++R)) = some ⟨5,U (2*n+base v+1)++[false],false::R⟩ := by
  rw [show 2*n+base v+1=1+(2*n+base v) by omega]
  have h : U (1+(2*n+base v)) = [true]++U (2*n+base v) := by
    exact repAdd [true] 1 (2*n+base v)
  rw [h]
  cases v <;> rfl
private theorem enterMid (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) 3 (A v n (M++R)) = some ⟨5,U (2*n+base v)++[false],false::true::R⟩ := by rfl

def resetCost (v : V) (n : Nat) := 2*n+2*base v+4
private theorem high (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (resetCost v n) (A v n (H++R)) = some (A v 0 (rep H n++M++R)) := by
  have h := enterHigh v n R
  rw [show 2*n+base v+1=2*n+1+base v by omega] at h
  have g := join0 h (drain v (2*n+1) (false::R))
  rw [pairs]
  have e : U (2*n+1)++false::R=U (2*n)++M++R := by
    simp only [U,repAdd,List.append_assoc,M,List.cons_append,List.nil_append];rfl
  simpa only [resetCost,e,show 2+(2*n+1+2*base v+1)=2*n+2*base v+4 by omega] using g
private theorem mid (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (resetCost v n) (A v n (M++R)) = some (A v 0 (rep H n++L++R)) := by
  have h := join0 (enterMid v n R) (drain v (2*n) (false::true::R))
  simpa only [resetCost,pairs,L,List.append_assoc,List.cons_append,List.nil_append,show 3+(2*n+2*base v+1)=2*n+2*base v+4 by omega] using h

/-- Framed three-valued countdown: 11 -> 10 -> 01. -/
def cost (v : V) : Nat → Nat
  | 0 => 0
  | n+1 => 3*cost v n+2*resetCost v n+2
private theorem count (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (cost v n) (A v 0 (rep H n++R)) = some (A v n R) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (H++R)
    have e : rep H (n+1)++R=rep H n++(H++R) := by rw [← List.append_assoc,rep_snoc];rfl
    rw [← e] at h1
    have h2 := high v n R
    have h3 := ih (M++R)
    rw [← List.append_assoc] at h3
    have h4 := mid v n R
    have h5 := ih (L++R)
    rw [← List.append_assoc] at h5
    have h := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) (put v n R)
    simpa only [cost,show cost v n+resetCost v n+cost v n+resetCost v n+cost v n+2=3*cost v n+2*resetCost v n+2 by omega] using h

def unary (N : Nat) : Z0 := ⟨0,U (N+1)++[false],[]⟩
private theorem unaryEnter (v : V) (N : Nat) :
    run0 (table v) 3 (unary N) = some ⟨5,U N++[false],[false,true]⟩ := by rfl
private theorem unaryDrain (v : V) (N : Nat) :
    run0 (table v) (N+2*base v+4) (unary (N+base v)) = some (A v 0 (U N++[false,true])) := by
  simpa only [show 3+(N+2*base v+1)=N+2*base v+4 by omega] using
    join0 (unaryEnter v (N+base v)) (drain v N [false,true])
def evenPhase (v : V) (n : Nat) := unary (2*n+base v+1)
def oddPhase (v : V) (n : Nat) := unary (2*n+base v+2)
private theorem evenDrain (v : V) (n : Nat) :
    run0 (table v) (2*n+2*base v+5) (evenPhase v n) = some (A v 0 (rep H n++[true,false,true])) := by
  have h := unaryDrain v (2*n+1)
  rw [pairs]
  have e : U (2*n+1)++[false,true]=U (2*n)++[true,false,true] := by
    simp only [U,repAdd,List.append_assoc];rfl
  simpa only [evenPhase,e,show 2*n+1+base v=2*n+base v+1 by omega,show 2*n+1+2*base v+4=2*n+2*base v+5 by omega] using h
private theorem oddDrain (v : V) (n : Nat) :
    run0 (table v) (2*n+2*base v+6) (oddPhase v n) = some (A v 0 (rep H (n+1)++L)) := by
  have h := unaryDrain v (2*(n+1))
  rw [pairs]
  simpa only [oddPhase,L,show 2*(n+1)+base v=2*n+base v+2 by omega,show 2*(n+1)+2*base v+4=2*n+2*base v+6 by omega] using h
private theorem terminalPut (v : V) (n : Nat) :
    run0 (table v) 2 (A v n [false,true,true]) = some (oddPhase v n) := by
  have h := put v n [true]
  have e : A v (n+1) [true] = oddPhase v n := by
    simp only [A,oddPhase,unary,List.headD_cons,List.tail_cons]
    rw [show 2*n+base v+2+1=1+(2*(n+1)+base v) by omega]
    rw [show U (1+(2*(n+1)+base v)) = [true]++U (2*(n+1)+base v) from repAdd [true] 1 _];rfl
  rw [e] at h
  exact h
private theorem evenOdd (v : V) (n : Nat) :
    run0 (table v) (2*n+2*base v+5+cost v n+resetCost v n+cost v n+2) (evenPhase v n) = some (oddPhase v n) := by
  have h := count v n (L++[true])
  rw [← List.append_assoc] at h
  exact join0 (join0 (join0 (join0 (evenDrain v n) (count v n [true,false,true])) (mid v n [true])) h) (terminalPut v n)
private theorem growRaw (v : V) (l : List Bool) :
    run0 (table v) 7 ⟨0,false::l,[]⟩ = some ⟨0,[true,true,true,true]++l,[]⟩ := by cases v <;> rfl
private theorem grow (v : V) (n : Nat) :
    run0 (table v) 7 (A v (n+2) []) = some (evenPhase v (n+3)) := by
  have h := growRaw v (U (2*(n+2)+base v)++[false])
  have e : 2*(n+3)+base v+1+1=4+(2*(n+2)+base v) := by omega
  simp only [A,evenPhase,unary,List.headD_nil,List.tail_nil,e] at h ⊢
  rw [show U (4+(2*(n+2)+base v)) = [true,true,true,true]++U (2*(n+2)+base v) from repAdd [true] 4 _]
  simp only [List.append_assoc] at h ⊢
  exact h
private theorem oddEven (v : V) (n : Nat) :
    run0 (table v) (2*n+2*base v+6+cost v (n+1)+2+7) (oddPhase v n) = some (evenPhase v (n+3)) := by
  have h1 := oddDrain v n
  have h2 := count v (n+1) L
  have h3 := put v (n+1) []
  exact join0 (join0 (join0 h1 h2) h3) (grow v n)

def phase (v : V) (n : Nat) := evenPhase v (start v+3*n)
def epoch (v : V) (n : Nat) := let k := start v+3*n; (2*k+2*base v+5+cost v k+resetCost v k+cost v k+2)+(2*k+2*base v+6+cost v (k+1)+2+7)
theorem entry (v : V) : run0 (table v) (entryTime v) ⟨0,[],[]⟩ = some (phase v 0) := by cases v <;> rfl
theorem growth (v : V) (n : Nat) : run0 (table v) (epoch v n) (phase v n) = some (phase v (n+1)) := by
  have h := join0 (evenOdd v (start v+3*n)) (oddEven v (start v+3*n))
  simpa only [phase,epoch,show start v+3*n+3=start v+3*(n+1) by omega] using h

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (phase v) (entryTime v) (epoch v) (entry v)
    (fun n => by simp only [epoch]; omega) (growth v) m hm

#print axioms count
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A1RETernary
