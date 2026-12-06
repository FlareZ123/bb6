import HardRootChecks
import SweepPumping
import Lean.Elab.Tactic.Omega

/-! Exact two-sided affine sweep of the E1-hole F03 literal.
    The finite atoms are checked with arbitrary untouched tails. -/
namespace BB6.Agent30F03LastE1
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def parent : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,false,1⟩, some ⟨false,true,3⟩, some ⟨true,false,1⟩, some ⟨true,false,4⟩, some ⟨false,true,1⟩, some ⟨false,false,0⟩, none, some ⟨true,false,1⟩, some ⟨false,false,3⟩])
def word (s : String) : List Bool := s.toList.map (· == '1')
def P := word "10010010100101010010110100101100101001010100101101001011010010110010100101010"
def U := word "10010110"
def S := word "100101"
def Q := word "0011001"
def V := word "00011001"
def Q2 := word "0111001"
def W := word "10100101"
def Lturn := word "00100101"
def T := word "0001100111001110010001100100011001000110011100111001000110010001100111001"
def cfg (n : Nat) : Z0 := ⟨0,P++rep U n++S,word "01"⟩

theorem enter (L : List Bool) :
    run0 parent 401 ⟨0,P++L,word "01"⟩ = some ⟨5,L,Q++T⟩ := by rfl

theorem leftAtom (L R : List Bool) :
    run0 parent 12 ⟨5,[]++U++L,Q++R⟩ = some ⟨5,[]++L,Q++V++R⟩ := by rfl

theorem turn (R : List Bool) :
    run0 parent 52 ⟨5,S,Q++R⟩ = some ⟨1,Lturn,Q2++R⟩ := by rfl

theorem rightAtom (L R : List Bool) :
    run0 parent 50 ⟨1,Lturn++L,Q2++V++R⟩ = some ⟨1,Lturn++W++L,Q2++R⟩ := by rfl

theorem finish (L : List Bool) :
    run0 parent 349 ⟨1,Lturn++L,Q2++T⟩ = some ⟨0,P++U++S++L,word "01"⟩ := by rfl

theorem rotation (n : Nat) : S ++ rep W n = rep U n ++ S := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep]
    calc
      S ++ (W ++ rep W n) = (S ++ W) ++ rep W n := (List.append_assoc _ _ _).symm
      _ = (U ++ S) ++ rep W n := by rw [show S++W=U++S by rfl]
      _ = U ++ (S ++ rep W n) := List.append_assoc _ _ _
      _ = U ++ (rep U n ++ S) := by rw [ih]
      _ = (U ++ rep U n) ++ S := (List.append_assoc _ _ _).symm

theorem growth (n : Nat) :
    run0 parent (802+62*n) (cfg n) = some (cfg (n+1)) := by
  have h1 := enter (rep U n++S)
  have h2 := sweepL parent 5 [] Q U V 12 leftAtom n S T
  have h3 := turn (rep V n++T)
  have h4 := sweepR parent 1 Lturn Q2 V W 50 rightAtom n [] T
  have h5 := finish (rep W n)
  simp only [List.append_assoc,List.nil_append,List.append_nil] at h1 h2 h3 h4 h5
  have h := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show 802+62*n=401+12*n+52+50*n+349 by omega]
  simpa only [cfg,rep,List.append_assoc,rotation] using h

theorem first : run0 parent 3026 ⟨0,[],[]⟩ = some (cfg 0) := by decide +kernel

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=
  never_of_growth parent cfg 3026 (fun n => 802+62*n) first (fun n => by omega) growth m hm

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms enter
#print axioms leftAtom
#print axioms turn
#print axioms rightAtom
#print axioms finish
#print axioms growth
#print axioms first
#print axioms never
#print axioms cover
end BB6.Agent30F03LastE1
