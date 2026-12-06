import HardRootChecks
import SweepPumping
import Lean.Elab.Tactic.Omega
namespace BB6.Agent30F03PeriodicSweep
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def parent : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,5⟩, some ⟨true,false,4⟩, some ⟨false,true,3⟩, some ⟨false,false,0⟩, some ⟨false,true,0⟩, some ⟨false,true,4⟩, some ⟨false,false,3⟩])
def U : List Bool := [false,false,true]
def V : List Bool := [true,true,true]
def S : List Bool := [false,false,false,true,false,false,true,false,false,true,false,false,false,true]
def cfg (n : Nat) : Z0 := ⟨0,[false],rep U n ++ S⟩

theorem v_ones (n : Nat) : rep V n = List.replicate (3*n) true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih,show 3*(n+1)=3*n+3 by omega]
    rfl

theorem prep (R : List Bool) : run0 parent 11 ⟨0,[false],[false,false,true,false,false,true,false]++R⟩ = some ⟨0,[false,false,false,true,true,true,true,true],R⟩ := by rfl

theorem aSweep (L R : List Bool) : run0 parent 5 ⟨0,[false]++L,[false,true]++U++R⟩ = some ⟨0,[false]++V++L,[false,true]++R⟩ := by rfl

theorem b110 (L : List Bool) : run0 parent 110 ⟨0,false::L,[false,true,false,false,false,true,false,false,true,false,false,true,false,false,false,true]⟩ = some ⟨3,[false,false,true,true,true,true,true,true,true,true,true]++L,[false,true,false,false,true,false,false,false,true,false,false,true,false,false,true]⟩ := by rfl

theorem dSweep (L R : List Bool) : run0 parent 5 ⟨3,[false,false]++V++L,[]++R⟩ = some ⟨3,[false,false]++L,[]++U++R⟩ := by rfl

theorem turn1 (R : List Bool) : run0 parent 1 ⟨3,[false,false,false,false,true,true,true,true,true],R⟩ = some ⟨4,[false,false,false,true,true,true,true,true],true::R⟩ := by rfl

theorem eSweep (L R : List Bool) : run0 parent 5 ⟨4,[false,false]++L,[true]++U++R⟩ = some ⟨4,[false,false]++V++L,[true]++R⟩ := by rfl

theorem b53 (L : List Bool) : run0 parent 53 ⟨4,[false,false]++L,[true,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true]⟩ = some ⟨3,[false,false,true,true,true]++L,[false,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true]⟩ := by rfl

theorem turn2 (R : List Bool) : run0 parent 1 ⟨3,[false,false,false,true,true,true,true,true],R⟩ = some ⟨4,[false,false,true,true,true,true,true],true::R⟩ := by rfl

theorem b54 (L : List Bool) : run0 parent 54 ⟨4,[false,false]++L,[true,false,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true]⟩ = some ⟨3,[false,false,true,true,true,true,true,true,true,true]++L,S⟩ := by rfl

theorem finish (R : List Bool) : run0 parent 5 ⟨3,[false,false,true],R⟩ = some ⟨0,[false],U++R⟩ := by rfl


theorem repl_add (a b : Nat) :
    List.replicate (a+b) true = List.replicate a true ++ List.replicate b true := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih]; rfl

theorem final_left (n : Nat) :
    [true,true,true,true,true,true,true,true] ++ rep V (n+1) ++ [true,true,true,true,true] = rep V (n+5) ++ [true] := by
  rw [v_ones,v_ones]
  change List.replicate 8 true ++ List.replicate (3*(n+1)) true ++ List.replicate 5 true =
    List.replicate (3*(n+5)) true ++ List.replicate 1 true
  rw [← repl_add,← repl_add,← repl_add]
  congr 1
  omega

theorem cycle (m : Nat) :
    run0 parent (30*(m+3)+255) (cfg (m+3)) = some (cfg (m+9)) := by
  let n := m+3
  change run0 parent (30*n+255) (cfg n) = some (cfg (m+9))
  have h1 : run0 parent 11 (cfg n) =
      some ⟨0,[false,false,false,true,true,true,true,true],[false,true]++rep U m++S⟩ := by
    simpa [cfg,n,U,rep,List.append_assoc] using prep ([false,true]++rep U m++S)
  have h2 := sweepR parent 0 [false] [false,true] U V 5 aSweep m [false,false,true,true,true,true,true] S
  have h3 := b110 (rep V m ++ [false,false,true,true,true,true,true])
  have h4 := sweepL parent 3 [false,false] [] V U 5 dSweep n [false,false,true,true,true,true,true] [false,true,false,false,true,false,false,false,true,false,false,true,false,false,true]
  have h5 := turn1 (rep U n ++ [false,true,false,false,true,false,false,false,true,false,false,true,false,false,true])
  have h6 := sweepR parent 4 [false,false] [true] U V 5 eSweep n [false,true,true,true,true,true] [false,true,false,false,true,false,false,false,true,false,false,true,false,false,true]
  have h7 := b53 (rep V n ++ [false,true,true,true,true,true])
  have h8 := sweepL parent 3 [false,false] [] V U 5 dSweep (n+1) [false,true,true,true,true,true] [false,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true]
  have h9 := turn2 (rep U (n+1) ++ [false,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true])
  have h10 := sweepR parent 4 [false,false] [true] U V 5 eSweep (n+1) [true,true,true,true,true] [false,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true]
  have h11 := b54 (rep V (n+1) ++ [true,true,true,true,true])
  have h12 := sweepL parent 3 [false,false] [] V U 5 dSweep (n+5) [true] S
  have h13 := finish (rep U (n+5) ++ S)
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have h123 := join0 (join0 h1 h2) h3
  have h1234 := join0 h123 h4
  have h123456 := join0 (join0 h1234 h5) h6
  have h12345678 := join0 (join0 h123456 h7) h8
  have h12345678910 := join0 (join0 h12345678 h9) h10
  have h1234567891011 := join0 h12345678910 h11
  have hh11 : run0 parent (11+5*m+110+5*n+1+5*n+53+5*(n+1)+1+5*(n+1)+54) (cfg n) =
      some ⟨3,[false,false]++rep V (n+5)++[true],S⟩ := by
    have hh := final_left n
    simpa only [List.append_assoc,List.cons_append] using
      (show _ = some ⟨3,[false,false]++([true,true,true,true,true,true,true,true]++rep V (n+1)++[true,true,true,true,true]),S⟩ from h1234567891011).trans
        (congrArg (fun l => some (⟨3,[false,false]++l,S⟩ : Z0)) hh)
  have h := join0 (join0 hh11 h12) h13
  rw [show 30*n+255 = 11+5*m+110+5*n+1+5*n+53+5*(n+1)+1+5*(n+1)+54+5*(n+5)+5 by dsimp [n]; omega]
  exact h

def family (k : Nat) : Z0 := cfg (36+6*k)

theorem first : run0 parent 3699 ⟨0,[],[]⟩ = some (family 0) := by
  decide +kernel

theorem growth (k : Nat) :
    run0 parent (30*(36+6*k)+255) (family k) = some (family (k+1)) := by
  have h := cycle (33+6*k)
  simpa only [family,show 33+6*k+3=36+6*k by omega,
    show 33+6*k+9=36+6*(k+1) by omega] using h

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=
  never_of_growth parent family 3699 (fun k => 30*(36+6*k)+255) first
    (fun k => by omega) growth m hm

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms cover
end BB6.Agent30F03PeriodicSweep
