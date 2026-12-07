import SweepPumping
import OneHoleFirstQuery
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent25Raw55X0LE331
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => none
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨false,false,4⟩)
  | _,_ => none

def w (s : String) : List Bool := s.toList.map (· == '1')
def A (L R : List Bool) : Z0 := ⟨0,false::L,R⟩
def E (L R : List Bool) : Z0 := ⟨4,true::L,R⟩
def D := w "100"
def U := w "10000001010"
def B := w "1000000000000"
def C := w "101010000000"
def F := w "1010101010"

/-- false prohibits an initial short-gap token. This prevents a run of
    five short gaps from merging with another short-gap token. -/
inductive Words : Bool → Type where
  | empty {i : Bool} : Words i
  | end2 : Words true
  | end5 : Words true
  | d {i : Bool} (s : Words true) : Words i
  | a {i : Bool} (s : Words false) : Words i
  | b {i : Bool} (s : Words true) : Words i
  | c (s : Words true) : Words true
  | fd (s : Words true) : Words true
  | fa (s : Words false) : Words true
  | fb (s : Words true) : Words true

def encode : {i : Bool} → Words i → List Bool
  | _, .empty => [true]
  | _, .end2 => w "10101"
  | _, .end5 => F ++ [true]
  | _, .d s => D ++ encode s
  | _, .a s => U ++ encode s
  | _, .b s => B ++ encode s
  | _, .c s => C ++ encode s
  | _, .fd s => F ++ (D ++ encode s)
  | _, .fa s => F ++ (U ++ encode s)
  | _, .fb s => F ++ (B ++ encode s)

def five : Words false → Words true
  | .empty => .end5
  | .d s => .fd s
  | .a s => .fa s
  | .b s => .fb s

theorem five_enc (s : Words false) : encode (five s) = F ++ encode s := by
  cases s <;> rfl

def next : {i : Bool} → Words i → Words true
  | _, .empty => .d .end2
  | _, .end2 => .a .empty
  | _, .end5 => .b .end2
  | _, .d s => .d (next s)
  | _, .a s => .d (five s)
  | _, .b s => .d (.c s)
  | _, .c s => .a (.d s)
  | _, .fd s => .b (next s)
  | _, .fa s => .b (five s)
  | _, .fb s => .b (.c s)

def scanCost : {i : Bool} → Words i → Nat
  | _, .empty => 14
  | _, .end2 => 26
  | _, .end5 => 44
  | _, .d s => 3 + scanCost s + 3
  | _, .a _ => 14
  | _, .b _ => 14
  | _, .c _ => 26
  | _, .fd s => 23 + scanCost s + 13
  | _, .fa _ => 44
  | _, .fb _ => 44

theorem scan {i : Bool} (s : Words i) (L : List Bool) :
    ∃ R, run0 table (scanCost s) (A L (encode s)) = some (E L R) ∧
      w "10" ++ R = encode (next s) := by
  induction s generalizing L with
  | empty => exact ⟨w "010101", rfl, rfl⟩
  | end2 => exact ⟨w "0000010101", rfl, rfl⟩
  | end5 => exact ⟨w "0000000000010101", rfl, rfl⟩
  | @d i s ih =>
    obtain ⟨R,hr,he⟩ := ih (w "011" ++ L)
    have h0 : run0 table 3 (A L (D ++ encode s)) =
      some (A (w "011" ++ L) (encode s)) := by rfl
    have h1 : run0 table 3 (E (w "011" ++ L) R) =
      some (E L (w "010" ++ R)) := by rfl
    refine ⟨w "010" ++ R, join0 (join0 h0 hr) h1, ?_⟩
    change w "10" ++ (w "010" ++ R) = D ++ encode (next s)
    rw [← he]
    rfl
  | @a i s ih =>
    refine ⟨w "01010101010" ++ encode s, ?_, ?_⟩
    · rfl
    · change w "10" ++ (w "01010101010" ++ encode s) = D ++ encode (five s)
      rw [five_enc]
      rfl
  | @b i s ih =>
    exact ⟨w "0101010000000" ++ encode s, rfl, rfl⟩
  | c s ih =>
    exact ⟨w "000001010100" ++ encode s, rfl, rfl⟩
  | fd s ih =>
    obtain ⟨R,hr,he⟩ := ih (w "0111111111111" ++ L)
    have h0 : run0 table 23 (A L (F ++ (D ++ encode s))) =
      some (A (w "0111111111111" ++ L) (encode s)) := by rfl
    have h1 : run0 table 13 (E (w "0111111111111" ++ L) R) =
      some (E L (w "0000000000010" ++ R)) := by rfl
    refine ⟨w "0000000000010" ++ R, join0 (join0 h0 hr) h1, ?_⟩
    change w "10" ++ (w "0000000000010" ++ R) = B ++ encode (next s)
    rw [← he]
    rfl
  | fa s ih =>
    refine ⟨w "000000000001010101010" ++ encode s, ?_, ?_⟩
    · rfl
    · change w "10" ++ (w "000000000001010101010" ++ encode s) = B ++ encode (five s)
      rw [five_enc]
      rfl
  | fb s ih =>
    exact ⟨w "00000000000101010000000" ++ encode s, rfl, rfl⟩

theorem step (s : Words true) :
    run0 table (scanCost s + 4) (A [] (encode s)) =
      some (A [] (encode (next s))) := by
  obtain ⟨R,hr,he⟩ := scan s []
  have h : run0 table 4 (E [] R) = some (A [] (w "10" ++ R)) := by rfl
  rw [← he]
  exact join0 hr h

def iter : Nat → Words true
  | 0 => .end2
  | n+1 => next (iter n)
def epochs (n : Nat) : Z0 := A [] (encode (iter n))
def cost (n : Nat) : Nat := scanCost (iter n) + 4
theorem first : run0 table 12 ⟨0,[],[]⟩ = some (epochs 0) := by rfl

theorem growth (n : Nat) :
    run0 table (cost n) (epochs n) = some (epochs (n+1)) :=
  step (iter n)

open BB6Coverage.FAR BB6.Agent13BlankDelay
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table epochs 12 cost first
    (by intro n; unfold cost; omega) growth m hm

#print axioms scan
#print axioms step
#print axioms never
end BB6.Agent25Raw55X0LE331
