import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace BB6.Agent38Raw44B10LB127
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/-- Raw44 B1=0LB residual 127: 1RB---_1RC0LB_0RD0RE_1LD1LB_1RA0RF_0RD0LE. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨false,true,3⟩)
  | 5,true => some (some ⟨false,false,4⟩)
  | _,_ => none

abbrev P : List Bool := [true,true,true,true,false]
abbrev U : List Bool := [true,true,true,true,true,true,false]
abbrev W : List Bool := [true,true,true,false,true,true,false]
abbrev K : List Bool := [true,true,true,false,true,true]
abbrev H : List Bool := [true,false,true,false,false]
abbrev J : List Bool := [true,false,true]
abbrev G : List Bool := [true,true,true]
inductive Phase where
  | a | b | c | d
  deriving DecidableEq

def next : Phase → Phase
  | .a => .b | .b => .c | .c => .d | .d => .a

def suffix : Phase → List Bool
  | .a => [false,true]
  | .b => [false,true,true]
  | .c => [true]
  | .d => [true,true,true,true,true,true]

def gain : Phase → Nat
  | .c => 0 | _ => 1

def turnCost : Phase → Nat
  | .a => 81 | .b => 59 | .c => 70 | .d => 65

def stage (n : Nat) (p : Phase) : Z0 := ⟨4,J,P++rep U (n+1)++G++suffix p⟩

theorem rep_add (B : List Bool) (n m : Nat) : rep B (n+m) = rep B n ++ rep B m := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [show n+1+m=(n+m)+1 by omega]; simp only [rep,ih,List.append_assoc]

theorem prep (R : List Bool) :
    run0 table 29 ⟨4,J,P++U++R⟩ = some ⟨4,H++K,P++R⟩ := rfl

theorem rightRule (L R : List Bool) :
    run0 table 29 ⟨4,H++L,P++U++R⟩ = some ⟨4,H++W++L,P++R⟩ := rfl

theorem leftRule (L R : List Bool) :
    run0 table 15 ⟨1,W++L,G++R⟩ = some ⟨1,L,U++G++R⟩ := rfl

-- The transferred block U begins with G, rather than preserving G as a
-- separate prefix. Rotate the fixed prefix into the pumped output block.
abbrev V : List Bool := [true,true,true,false,true,true,true]

theorem leftRule' (L R : List Bool) :
    run0 table 15 ⟨1,[]++W++L,G++R⟩ = some ⟨1,[]++L,G++V++R⟩ := rfl

theorem finish (R : List Bool) :
    run0 table 17 ⟨1,K,G++R⟩ = some ⟨4,J,P++G++R⟩ := rfl

theorem turn (p : Phase) (L : List Bool) :
    run0 table (turnCost p) ⟨4,H++L,P++G++suffix p⟩ =
      some ⟨1,rep W (gain p+1)++L,G++suffix (next p)⟩ := by cases p <;> rfl

theorem preSweep (n : Nat) (p : Phase) :
    run0 table (29+29*n) (stage n p) =
      some ⟨4,H++rep W n++K,P++G++suffix p⟩ := by
  have h1 := prep (rep U n++G++suffix p)
  have h2 := sweepR table 4 H P U W 29 rightRule n K (G++suffix p)
  have h1' : run0 table 29 (stage n p) = some ⟨4,H++K,P++rep U n++(G++suffix p)⟩ := by
    simpa only [stage,rep,List.append_assoc] using h1
  exact join0 h1' h2

theorem left_convert (n : Nat) : G++rep V n = rep U n++G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change G++(V++rep V n) = (U++rep U n)++G
    rw [← List.append_assoc G V (rep V n)]
    change (U++G)++rep V n = (U++rep U n)++G
    simp only [List.append_assoc,ih]

theorem postSweep (n : Nat) (p : Phase) :
    run0 table (15*n+17) ⟨1,rep W n++K,G++suffix p⟩ =
      some ⟨4,J,P++rep U n++G++suffix p⟩ := by
  have h1 := sweepL table 1 [] G W V 15 leftRule' n K (suffix p)
  simp only [List.nil_append] at h1
  have h2 := finish (rep V n++suffix p)
  have h := join0 h1 h2
  simpa only [← List.append_assoc G (rep V n) (suffix p), left_convert, List.append_assoc] using h

def clock (n : Nat) (p : Phase) : Nat :=
  29+29*n+turnCost p+(15*(gain p+1+n)+17)

theorem growth (n : Nat) (p : Phase) :
    run0 table (clock n p) (stage n p) = some (stage (n+gain p) (next p)) := by
  have h1 := preSweep n p
  have h2 := turn p (rep W n++K)
  have h12 := join0 h1 h2
  have he : rep W (gain p+1)++(rep W n++K) = rep W (gain p+1+n)++K := by
    rw [rep_add W (gain p+1) n,List.append_assoc]
  rw [he] at h12
  have h3 := postSweep (gain p+1+n) (next p)
  have h := join0 h12 h3
  have hn : gain p+1+n=n+gain p+1 := by omega
  simpa only [clock,stage,hn,List.append_assoc] using h

def family (k : Nat) : Z0 := stage (3*k+2) .a

def cycleCost (k : Nat) : Nat :=
  clock (3*k+2) .a + clock (3*k+3) .b + clock (3*k+4) .c + clock (3*k+4) .d

theorem cycle (k : Nat) :
    run0 table (cycleCost k) (family k) = some (family (k+1)) := by
  have a := growth (3*k+2) .a
  have b := growth (3*k+3) .b
  have c := growth (3*k+4) .c
  have d := growth (3*k+4) .d
  simp only [gain,next] at a b c d
  have h := join0 (join0 (join0 a b) c) d
  have hn : 3*k+4+1=3*(k+1)+2 := by omega
  simpa only [family,cycleCost,hn] using h

theorem entry : run0 table 698 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 698 cycleCost entry
    (by intro k; unfold cycleCost clock; omega) cycle m hm

theorem cover (b : Nat) : Cover (WeightedBound b) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never b m (never m hm)

#print axioms growth
#print axioms cycle
#print axioms never
#print axioms cover
end BB6.Agent38Raw44B10LB127
