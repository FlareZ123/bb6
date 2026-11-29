import PaddedMacroCounter
import FARCheck
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43.Raw54RootOneRF.ThreeCounter
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/-- B1-hole: 1RB1RC_1RC---_0RD0RA_1LD0LE_0RC1RF_1LE0LF. -/
def p : PartialMachine := FAR.fromCodes [7,11,11,24,13,1,14,16,9,23,18,20]
inductive Digit | zero | one | two
  deriving DecidableEq, Repr

def digit : Digit → List Bool
  | .zero => [false,false,false,false,false,false,false]
  | .one => [false,true,true,false,false,false,false]
  | .two => [false,true,true,true,true,true,false]
def encode : List Digit → List Bool
  | [] => []
  | d::ds => digit d ++ encode ds
abbrev F7 : List Bool := [false,false,false,false,false,false,false]
abbrev block : List Bool := [true,false,true,false,true,true,false]
abbrev frame : List Bool := [true,false]
def A (k : Nat) (L R : List Bool) : Z0 := ⟨0,[false,false]++rep block k++[false]++L,R⟩

theorem pre0 (L R : List Bool) : run0 p 10 ⟨0,[false,false]++L,digit .zero++R⟩ = some ⟨5,frame++L,digit .one++R⟩ := by rfl
theorem pre1 (L R : List Bool) : run0 p 26 ⟨0,[false,false]++L,digit .one++R⟩ = some ⟨5,frame++L,digit .two++R⟩ := by rfl

theorem carry (k : Nat) (L R : List Bool) : run0 p 7 (A k L (digit .two++R)) = some (A (k+1) L R) := by
  simp only [A,rep,List.append_assoc]
  rfl

theorem sweep (k : Nat) (L R : List Bool) :
    run0 p (13*k) ⟨5,frame++rep block k++[false]++L,R⟩ =
      some ⟨5,frame++[false]++L,rep F7 k++R⟩ := by
  simpa only [List.nil_append,List.append_assoc] using
    sweepL p 5 frame [] block F7 13 (by intro L R; rfl) k ([false]++L) R

theorem finish (L R : List Bool) : run0 p 4 ⟨5,frame++[false]++L,R⟩ = some (A 0 L R) := by rfl

theorem reset {d e : Digit} {c : Nat} (pre : ∀ L R : List Bool, run0 p c ⟨0,[false,false]++L,digit d++R⟩ = some ⟨5,frame++L,digit e++R⟩) (k : Nat) (L R : List Bool) :
    run0 p (c+13*k+4) (A k L (digit d++R)) = some (A 0 L (rep F7 k++digit e++R)) := by
  have h : run0 p c (A k L (digit d++R)) = some ⟨5,frame++rep block k++[false]++L,digit e++R⟩ := by
    simpa only [A,List.append_assoc] using pre (rep block k++[false]++L) R
  have h2 := sweep k L (digit e++R)
  have h3 := finish L (rep F7 k++(digit e++R))
  simpa only [List.append_assoc] using join0 (join0 h h2) h3

theorem encode_append (a b : List Digit) : encode (a++b)=encode a++encode b := by
  induction a with
  | nil => rfl
  | cons d ds ih => simp [encode,ih,List.append_assoc]
theorem encode_zeros (k : Nat) : encode (List.replicate k Digit.zero) = rep F7 k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,encode,digit,rep,ih]

theorem advance (k : Nat) (d : Digit) (ds : List Digit) :
    ∃ t k' ds', 0<t ∧ ds.length ≤ ds'.length ∧
      run0 p t (A k [] (encode (d::ds))) = some (A k' [] (encode ds')) := by
  cases d with
  | two => exact ⟨7,k+1,ds,by decide,Nat.le_refl _,by simpa only [encode] using carry k [] (encode ds)⟩
  | zero =>
    refine ⟨10+13*k+4,0,List.replicate k .zero ++ .one::ds,by omega,by simp; omega,?_⟩
    simpa only [encode_append,encode_zeros,encode,List.append_assoc] using reset pre0 k [] (encode ds)
  | one =>
    refine ⟨26+13*k+4,0,List.replicate k .zero ++ .two::ds,by omega,by simp; omega,?_⟩
    simpa only [encode_append,encode_zeros,encode,List.append_assoc] using reset pre1 k [] (encode ds)

theorem encode_zero_cells (k : Nat) : (encode (List.replicate k Digit.zero)).all (!·) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,encode,digit,ih]

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  BB6.Agent43.PaddedMacroCounter.never p (fun k ds => A k [] (encode ds)) Digit.zero
    (fun _ => [false,false,false]) (fun n => encode (List.replicate n Digit.zero)) 0
    (by intro; rfl) encode_zero_cells (by intro; rfl) advance m hm

theorem cover (B : Nat) : Cover (WeightedBound B) p := Cover.leaf p (fun m hm => weighted_never B m (never m hm))
#print axioms never
#print axioms cover
end BB6.Agent43.Raw54RootOneRF.ThreeCounter
