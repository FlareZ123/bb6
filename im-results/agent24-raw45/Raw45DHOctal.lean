import SweepPumping
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45DHOctal
open BB6Coverage BB6Coverage.Agent31Pump

/-- A1 is unassigned; all compatible completions are nonhalting. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,1⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

/-- Seven terminal phases and eight recursive carry phases. -/
inductive Word where
  | b0 | b1 | b2 | b3 | b4 | b5 | b6
  | w0 (s : Word) | w1 (s : Word) | w2 (s : Word) | w3 (s : Word)
  | w4 (s : Word) | w5 (s : Word) | w6 (s : Word) | w7 (s : Word)

def encode : Word → List Bool
  | .b0 => [true,true]
  | .b1 => [false,true]
  | .b2 => [true,false,false,true,true]
  | .b3 => [false,false,false,true,true]
  | .b4 => [true,true,false,true,true]
  | .b5 => [false,true,false,true,true]
  | .b6 => [true,false,false,false,true]
  | .w0 s => [false,false,false,false,false,false,false,false]++encode s
  | .w1 s => [true,true,false,false,false,false,false,false]++encode s
  | .w2 s => [false,true,false,false,false,false,false,false]++encode s
  | .w3 s => [true,false,false,true,true,false,false,false]++encode s
  | .w4 s => [false,false,false,true,true,false,false,false]++encode s
  | .w5 s => [true,true,false,true,true,false,false,false]++encode s
  | .w6 s => [false,true,false,true,true,false,false,false]++encode s
  | .w7 s => [true,false,false,false,true,false,false,false]++encode s

def next : Word → Word
  | .b0 => .b1 | .b1 => .b2 | .b2 => .b3 | .b3 => .b4
  | .b4 => .b5 | .b5 => .b6 | .b6 => .w0 .b0
  | .w0 s => .w1 s | .w1 s => .w2 s | .w2 s => .w3 s | .w3 s => .w4 s
  | .w4 s => .w5 s | .w5 s => .w6 s | .w6 s => .w7 s | .w7 s => .w0 (next s)

def rank : Word → Nat
  | .b0 => 0 | .b1 => 1 | .b2 => 2 | .b3 => 3
  | .b4 => 4 | .b5 => 5 | .b6 => 6
  | .w0 s => 7+8*rank s | .w1 s => 8+8*rank s
  | .w2 s => 9+8*rank s | .w3 s => 10+8*rank s
  | .w4 s => 11+8*rank s | .w5 s => 12+8*rank s
  | .w6 s => 13+8*rank s | .w7 s => 14+8*rank s

theorem rank_next (w : Word) : rank (next w) = rank w+1 := by
  induction w <;> simp only [rank,next] <;> omega

def scan (L R : List Bool) : Z0 := ⟨2,R.headD false::L,R.tail⟩
def finish (L R : List Bool) : Z0 := ⟨5,L,R⟩
def ones8 : List Bool := [true,true,true,true,true,true,true,true]
def zeros8 : List Bool := [false,false,false,false,false,false,false,false]
private theorem carryPush (L R : List Bool) :
    run0 table 8 (scan (true::L) ([true,false,false,false,true,false,false,false]++R)) =
      some (scan (true::(ones8++L)) R) := by rfl
private theorem carryPop (L R : List Bool) :
    run0 table 8 (finish (true::(ones8++L)) R) = some (finish (true::L) (zeros8++R)) := by rfl

/-- The carry transducer is total on the inductively defined octal language.
Only the w7 case invokes its shorter suffix. -/
theorem suffixRun (w : Word) (L : List Bool) :
    ∃ t, 0<t ∧ run0 table t (scan (true::L) (encode w)) = some (finish (true::L) (encode (next w))) := by
  induction w generalizing L with
  | b0 => exact ⟨3,by decide,rfl⟩
  | b1 => exact ⟨15,by decide,rfl⟩
  | b2 => exact ⟨9,by decide,rfl⟩
  | b3 => exact ⟨7,by decide,rfl⟩
  | b4 => exact ⟨3,by decide,rfl⟩
  | b5 => exact ⟨11,by decide,rfl⟩
  | b6 => exact ⟨23,by decide,rfl⟩
  | w0 s ih => exact ⟨7,by decide,rfl⟩
  | w1 s ih => exact ⟨3,by decide,rfl⟩
  | w2 s ih => exact ⟨15,by decide,rfl⟩
  | w3 s ih => exact ⟨9,by decide,rfl⟩
  | w4 s ih => exact ⟨7,by decide,rfl⟩
  | w5 s ih => exact ⟨3,by decide,rfl⟩
  | w6 s ih => exact ⟨11,by decide,rfl⟩
  | w7 s ih =>
    obtain ⟨t,ht,hr⟩ := ih (ones8++L)
    exact ⟨8+t+8,by omega,join0 (join0 (carryPush L (encode s)) hr) (carryPop L (encode (next s)))⟩

def P : List Bool := [true,false,false]
def S : List Bool := [true,true,false]
def C (k : Nat) (R : List Bool) : Z0 := ⟨2,[],rep P (k+1)++R⟩
private theorem beginPacket (R : List Bool) :
    run0 table 3 ⟨2,[],P++R⟩ = some ⟨2,[false]++S,R⟩ := by rfl
private theorem rightPacket (L R : List Bool) :
    run0 table 3 ⟨2,[false]++L,P++R⟩ = some ⟨2,[false]++S++L,R⟩ := by rfl
private theorem prefixRun (k : Nat) (R : List Bool) :
    run0 table (3*(k+1)) (C k R) = some ⟨2,[false]++rep S (k+1),R⟩ := by
  have h1 := beginPacket (rep P k++R)
  have h2 := sweepR table 2 [false] [] P S 3 rightPacket k S R
  have H := join0 h1 (by simpa only [List.nil_append,List.append_assoc] using h2)
  rw [rep_snoc S k] at H
  simpa only [C,rep,List.append_assoc,show 3+3*k=3*(k+1) by omega] using H

private theorem leftPacket (L R : List Bool) :
    run0 table 5 ⟨5,S++[true]++L,R⟩ = some ⟨5,[true]++L,P++R⟩ := by rfl
private theorem leftEnd (R : List Bool) :
    run0 table 3 ⟨5,S,R⟩ = some ⟨2,[],P++R⟩ := by rfl
private theorem returnRun (k : Nat) (R : List Bool) :
    run0 table (5*k+3) ⟨5,rep S (k+1),R⟩ = some (C k R) := by
  induction k generalizing R with
  | zero => exact leftEnd R
  | succ k ih =>
    have h1 : run0 table 5 ⟨5,rep S (k+1+1),R⟩ = some ⟨5,rep S (k+1),P++R⟩ := by
      simpa only [rep,S,List.append_assoc,List.cons_append,List.nil_append] using leftPacket ([true,false]++rep S k) R
    have h2 := ih (P++R)
    have H := join0 h1 h2
    have he : rep P (k+1)++P = rep P (k+1+1) := rep_snoc P (k+1)
    simpa only [C,List.append_assoc,← List.append_assoc (rep P (k+1)) P,he,show 5+(5*k+3)=5*(k+1)+3 by omega] using H

def pad0 : List Bool := [false,false,false,false]
def pad1 : List Bool := [true,true,false,false,false]
def pad2 : List Bool := [true,false,true,false,false,false]
private theorem firstPacket (L R : List Bool) :
    run0 table 7 ⟨2,[false]++S++L,pad0++R⟩ = some ⟨5,S++L,pad1++R⟩ := by rfl
private theorem secondPacket (L R : List Bool) :
    run0 table 9 ⟨2,[false]++S++L,pad1++R⟩ = some ⟨5,S++L,pad2++R⟩ := by rfl
private theorem first (k : Nat) (R : List Bool) :
    run0 table (8*k+13) (C k (pad0++R)) = some (C k (pad1++R)) := by
  have h1 := prefixRun k (pad0++R)
  have h2 := firstPacket (rep S k) R
  have h3 := returnRun k (pad1++R)
  have H := join0 (join0 h1 (by simpa only [rep,List.append_assoc] using h2)) h3
  simpa only [show 3*(k+1)+7+(5*k+3)=8*k+13 by omega] using H
private theorem second (k : Nat) (R : List Bool) :
    run0 table (8*k+15) (C k (pad1++R)) = some (C k (pad2++R)) := by
  have h1 := prefixRun k (pad1++R)
  have h2 := secondPacket (rep S k) R
  have h3 := returnRun k (pad2++R)
  have H := join0 (join0 h1 (by simpa only [rep,List.append_assoc] using h2)) h3
  simpa only [show 3*(k+1)+9+(5*k+3)=8*k+15 by omega] using H

def ones6 : List Bool := [true,true,true,true,true,true]
private theorem thirdPacket (L R : List Bool) :
    run0 table 7 ⟨2,[false]++L,pad2++R⟩ = some (scan (ones6++[false]++L) R) := by rfl
private theorem thirdReturn (L R : List Bool) :
    run0 table 9 (finish (ones6++[false]++S++L) R) = some ⟨5,S++L,P++pad0++R⟩ := by rfl

/-- One full macro increases the prefix length and executes a carry on the word. -/
theorem cycle (k : Nat) (w : Word) :
    ∃ t, 0<t ∧ run0 table t (C k (pad0++encode w)) = some (C (k+1) (pad0++encode (next w))) := by
  have h1 := first k (encode w)
  have h2 := second k (encode w)
  have h3 := prefixRun k (pad2++encode w)
  have h4 := thirdPacket (rep S (k+1)) (encode w)
  obtain ⟨t,ht,h5⟩ := suffixRun w ([true,true,true,true,true,false]++rep S (k+1))
  have h6 := thirdReturn (rep S k) (encode (next w))
  have h7 := returnRun k (P++pad0++encode (next w))
  have h12 := join0 h1 h2
  have h34 := join0 h3 h4
  have h345 := join0 h34 (by simpa only [ones6,List.append_assoc,List.cons_append,List.nil_append] using h5)
  have h3456 := join0 h345 (by simpa only [finish,ones6,rep,List.append_assoc,List.cons_append,List.nil_append] using h6)
  have H := join0 (join0 h12 h3456) (by simpa only [rep,List.append_assoc] using h7)
  have he : C k (P++(pad0++encode (next w))) = C (k+1) (pad0++encode (next w)) := by
    unfold C
    rw [← List.append_assoc,rep_snoc P (k+1)]
    rfl
  rw [he] at H
  exact ⟨_,by omega,H⟩

def orbit : Nat → Word
  | 0 => .b0
  | n+1 => next (orbit n)
def phase (n : Nat) : Z0 := C (n+1) (pad0++encode (orbit n))
theorem entry : run0 table 56 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem growthExists (n : Nat) : ∃ t, 0<t ∧ run0 table t (phase n) = some (phase (n+1)) := by
  simpa only [phase,orbit] using cycle (n+1) (orbit n)

noncomputable def cost (n : Nat) : Nat := Classical.choose (growthExists n)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 56 cost entry
    (fun n => (Classical.choose_spec (growthExists n)).1)
    (fun n => (Classical.choose_spec (growthExists n)).2) m hm
#print axioms rank_next
#print axioms suffixRun
#print axioms cycle
#print axioms entry
#print axioms growthExists
#print axioms never
end BB6.Agent24Raw45DHOctal
