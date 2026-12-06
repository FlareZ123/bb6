import HardRootChecks
import SweepPumping
import Lean.Elab.Tactic.Omega

/-! Exact affine growth for the two X06 F03 B1-hole residuals.
The previous JS schedule is now decomposed into universally quantified finite bridges
and existing kernel-checked sweepL/sweepR laws. -/
namespace BB6.Agent30F03AffinePair1
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def parent : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,0⟩, some ⟨true,false,4⟩, some ⟨false,true,4⟩, some ⟨false,false,0⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,3⟩])

theorem rep_three (n : Nat) : rep [true,true,true] n = rep [true] (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih,show 3*(n+1)=3*n+3 by omega]
    rfl
theorem rep_2k (k : Nat) : rep [true,true,true] (2*k) = rep [true] (6*k) := by
  rw [rep_three,show 3*(2*k)=6*k by omega]

theorem step0 (k : Nat) : run0 parent 14 ⟨0,[],[false]++rep [true] (6*k+7)++[false,false,false]++rep [true] (6*k+9)++[false,false,false]++[true]⟩ = some ⟨1,[false]++[true,true,true,true],rep [true] (6*k+4)++[false,false,false]++rep [true] (6*k+9)++[false,false,false]++[true]⟩ := by rfl

theorem one1 (L R : List Bool) : run0 parent 13 ⟨1,[false,true,true,true,true]++L,[true,true,true,true]++[true,true,true]++R⟩ = some ⟨1,[false,true,true,true,true]++[true,true,true]++L,[true,true,true,true]++R⟩ := by rfl
theorem step1 (k : Nat) : run0 parent (13*(2*k)) ⟨1,[false]++[true,true,true,true],rep [true] (6*k+4)++[false,false,false]++rep [true] (6*k+9)++[false,false,false]++[true]⟩ = some ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true]++[false,false,false]++rep [true] (6*k+9)++[false,false,false]++[true]⟩ := by
  have h := sweepR parent 1 [false,true,true,true,true] [true,true,true,true] [true,true,true] [true,true,true] 13 one1 (2*k) ([]) ([false,false,false]++rep [true] (6*k+9)++[false,false,false]++[true])
  rw [rep_2k] at h
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step2 (k : Nat) : run0 parent 29 ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true]++[false,false,false]++rep [true] (6*k+9)++[false,false,false]++[true]⟩ = some ⟨1,[false]++[true,true,true,true]++[false]++rep [true] (6*k+8),[false]++rep [true] (6*k+6)++[false,false,false]++[true]⟩ := by rfl

theorem one3 (L R : List Bool) : run0 parent 13 ⟨1,[false,true,true,true,true]++L,[false,true,true,true,true,true,true]++[true,true,true]++R⟩ = some ⟨1,[false,true,true,true,true]++[true,true,true]++L,[false,true,true,true,true,true,true]++R⟩ := by rfl
theorem step3 (k : Nat) : run0 parent (13*(2*k)) ⟨1,[false]++[true,true,true,true]++[false]++rep [true] (6*k+8),[false]++rep [true] (6*k+6)++[false,false,false]++[true]⟩ = some ⟨1,[false]++rep [true] (6*k+4)++[false]++rep [true] (6*k+8),[false]++[true,true,true,true,true,true]++[false,false,false]++[true]⟩ := by
  have h := sweepR parent 1 [false,true,true,true,true] [false,true,true,true,true,true,true] [true,true,true] [true,true,true] 13 one3 (2*k) ([false]++rep [true] (6*k+8)) ([false,false,false]++[true])
  rw [rep_2k] at h
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step4 (k : Nat) : run0 parent 38 ⟨1,[false]++rep [true] (6*k+4)++[false]++rep [true] (6*k+8),[false]++[true,true,true,true,true,true]++[false,false,false]++[true]⟩ = some ⟨4,[false]++rep [true] (6*k+10)++[false]++rep [true] (6*k+8),[true,true]++[false,false]++[true]⟩ := by rfl

theorem one5 (L R : List Bool) : run0 parent 9 ⟨4,[false,true,true,true,true,true,true,true,true,true,true]++[true]++L,[true,true]++R⟩ = some ⟨4,[false,true,true,true,true,true,true,true,true,true,true]++L,[true,true]++[true]++R⟩ := by rfl
theorem step5 (k : Nat) : run0 parent (9*(6*k)) ⟨4,[false]++rep [true] (6*k+10)++[false]++rep [true] (6*k+8),[true,true]++[false,false]++[true]⟩ = some ⟨4,[false]++[true,true,true,true,true,true,true,true,true,true]++[false]++rep [true] (6*k+8),rep [true] (6*k+2)++[false,false]++[true]⟩ := by
  have h := sweepL parent 4 [false,true,true,true,true,true,true,true,true,true,true] [true,true] [true] [true] 9 one5 (6*k) ([false]++rep [true] (6*k+8)) ([false,false]++[true])
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step6 (k : Nat) : run0 parent 77 ⟨4,[false]++[true,true,true,true,true,true,true,true,true,true]++[false]++rep [true] (6*k+8),rep [true] (6*k+2)++[false,false]++[true]⟩ = some ⟨4,rep [true] (6*k+7),[true,true]++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ := by rfl

theorem one7 (L R : List Bool) : run0 parent 1 ⟨4,[true,true,true,true,true,true,true]++[true]++L,[true,true]++R⟩ = some ⟨4,[true,true,true,true,true,true,true]++L,[true,true]++[true]++R⟩ := by rfl
theorem step7 (k : Nat) : run0 parent (1*(6*k)) ⟨4,rep [true] (6*k+7),[true,true]++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ = some ⟨4,[true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ := by
  have h := sweepL parent 4 [true,true,true,true,true,true,true] [true,true] [true] [true] 1 one7 (6*k) ([]) ([false,false,false]++rep [true] (6*k+10)++[false,false]++[true])
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step8 (k : Nat) : run0 parent 22 ⟨4,[true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ = some ⟨1,[false]++[true,true,true,true],rep [true] (6*k+6)++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ := by rfl

theorem one9 (L R : List Bool) : run0 parent 13 ⟨1,[false,true,true,true,true]++L,[true,true,true,true,true,true]++[true,true,true]++R⟩ = some ⟨1,[false,true,true,true,true]++[true,true,true]++L,[true,true,true,true,true,true]++R⟩ := by rfl
theorem step9 (k : Nat) : run0 parent (13*(2*k)) ⟨1,[false]++[true,true,true,true],rep [true] (6*k+6)++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ = some ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true,true,true]++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ := by
  have h := sweepR parent 1 [false,true,true,true,true] [true,true,true,true,true,true] [true,true,true] [true,true,true] 13 one9 (2*k) ([]) ([false,false,false]++rep [true] (6*k+10)++[false,false]++[true])
  rw [rep_2k] at h
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step10 (k : Nat) : run0 parent 33 ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true,true,true]++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ = some ⟨4,rep [true] (6*k+8),[true,true]++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ := by rfl

theorem one11 (L R : List Bool) : run0 parent 1 ⟨4,[true,true,true,true,true,true,true,true]++[true]++L,[true,true]++R⟩ = some ⟨4,[true,true,true,true,true,true,true,true]++L,[true,true]++[true]++R⟩ := by rfl
theorem step11 (k : Nat) : run0 parent (1*(6*k)) ⟨4,rep [true] (6*k+8),[true,true]++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ = some ⟨4,[true,true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ := by
  have h := sweepL parent 4 [true,true,true,true,true,true,true,true] [true,true] [true] [true] 1 one11 (6*k) ([]) ([false,false,false]++rep [true] (6*k+11)++[false,false]++[true])
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step12 (k : Nat) : run0 parent 23 ⟨4,[true,true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ = some ⟨1,[false]++[true,true,true,true],rep [true] (6*k+7)++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ := by rfl

theorem one13 (L R : List Bool) : run0 parent 13 ⟨1,[false,true,true,true,true]++L,[true,true,true,true,true,true,true]++[true,true,true]++R⟩ = some ⟨1,[false,true,true,true,true]++[true,true,true]++L,[true,true,true,true,true,true,true]++R⟩ := by rfl
theorem step13 (k : Nat) : run0 parent (13*(2*k)) ⟨1,[false]++[true,true,true,true],rep [true] (6*k+7)++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ = some ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true,true,true,true]++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ := by
  have h := sweepR parent 1 [false,true,true,true,true] [true,true,true,true,true,true,true] [true,true,true] [true,true,true] 13 one13 (2*k) ([]) ([false,false,false]++rep [true] (6*k+11)++[false,false]++[true])
  rw [rep_2k] at h
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step14 (k : Nat) : run0 parent 42 ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true,true,true,true]++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ = some ⟨1,[false]++[true,true,true,true]++[false]++rep [true] (6*k+11),[false]++rep [true] (6*k+8)++[false,false]++[true]⟩ := by rfl

theorem one15 (L R : List Bool) : run0 parent 13 ⟨1,[false,true,true,true,true]++L,[false,true,true,true,true,true,true,true,true]++[true,true,true]++R⟩ = some ⟨1,[false,true,true,true,true]++[true,true,true]++L,[false,true,true,true,true,true,true,true,true]++R⟩ := by rfl
theorem step15 (k : Nat) : run0 parent (13*(2*k)) ⟨1,[false]++[true,true,true,true]++[false]++rep [true] (6*k+11),[false]++rep [true] (6*k+8)++[false,false]++[true]⟩ = some ⟨1,[false]++rep [true] (6*k+4)++[false]++rep [true] (6*k+11),[false]++[true,true,true,true,true,true,true,true]++[false,false]++[true]⟩ := by
  have h := sweepR parent 1 [false,true,true,true,true] [false,true,true,true,true,true,true,true,true] [true,true,true] [true,true,true] 13 one15 (2*k) ([false]++rep [true] (6*k+11)) ([false,false]++[true])
  rw [rep_2k] at h
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step16 (k : Nat) : run0 parent 56 ⟨1,[false]++rep [true] (6*k+4)++[false]++rep [true] (6*k+11),[false]++[true,true,true,true,true,true,true,true]++[false,false]++[true]⟩ = some ⟨4,[false]++rep [true] (6*k+12)++[false]++rep [true] (6*k+11),[true,true,true,true]++[false,false,false]++[true]⟩ := by rfl

theorem one17 (L R : List Bool) : run0 parent 9 ⟨4,[false,true,true,true,true,true,true,true,true,true,true,true,true]++[true]++L,[true,true,true,true]++R⟩ = some ⟨4,[false,true,true,true,true,true,true,true,true,true,true,true,true]++L,[true,true,true,true]++[true]++R⟩ := by rfl
theorem step17 (k : Nat) : run0 parent (9*(6*k)) ⟨4,[false]++rep [true] (6*k+12)++[false]++rep [true] (6*k+11),[true,true,true,true]++[false,false,false]++[true]⟩ = some ⟨4,[false]++[true,true,true,true,true,true,true,true,true,true,true,true]++[false]++rep [true] (6*k+11),rep [true] (6*k+4)++[false,false,false]++[true]⟩ := by
  have h := sweepL parent 4 [false,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true] [true] [true] 9 one17 (6*k) ([false]++rep [true] (6*k+11)) ([false,false,false]++[true])
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step18 (k : Nat) : run0 parent 95 ⟨4,[false]++[true,true,true,true,true,true,true,true,true,true,true,true]++[false]++rep [true] (6*k+11),rep [true] (6*k+4)++[false,false,false]++[true]⟩ = some ⟨4,rep [true] (6*k+10),[true,true]++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ := by rfl

theorem one19 (L R : List Bool) : run0 parent 1 ⟨4,[true,true,true,true,true,true,true,true,true,true]++[true]++L,[true,true]++R⟩ = some ⟨4,[true,true,true,true,true,true,true,true,true,true]++L,[true,true]++[true]++R⟩ := by rfl
theorem step19 (k : Nat) : run0 parent (1*(6*k)) ⟨4,rep [true] (6*k+10),[true,true]++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ = some ⟨4,[true,true,true,true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ := by
  have h := sweepL parent 4 [true,true,true,true,true,true,true,true,true,true] [true,true] [true] [true] 1 one19 (6*k) ([]) ([false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true])
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step20 (k : Nat) : run0 parent 25 ⟨4,[true,true,true,true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ = some ⟨1,[false]++[true,true,true,true],rep [true] (6*k+9)++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ := by rfl

theorem one21 (L R : List Bool) : run0 parent 13 ⟨1,[false,true,true,true,true]++L,[true,true,true,true,true,true,true,true,true]++[true,true,true]++R⟩ = some ⟨1,[false,true,true,true,true]++[true,true,true]++L,[true,true,true,true,true,true,true,true,true]++R⟩ := by rfl
theorem step21 (k : Nat) : run0 parent (13*(2*k)) ⟨1,[false]++[true,true,true,true],rep [true] (6*k+9)++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ = some ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true,true,true,true,true,true]++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ := by
  have h := sweepR parent 1 [false,true,true,true,true] [true,true,true,true,true,true,true,true,true] [true,true,true] [true,true,true] 13 one21 (2*k) ([]) ([false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true])
  rw [rep_2k] at h
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step22 (k : Nat) : run0 parent 46 ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true,true,true,true,true,true]++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ = some ⟨4,rep [true] (6*k+11),[true,true]++[false,false,false]++rep [true] (6*k+15)++[false,false,false]++[true]⟩ := by rfl

theorem one23 (L R : List Bool) : run0 parent 1 ⟨4,[true,true,true,true,true,true,true,true,true,true,true]++[true]++L,[true,true]++R⟩ = some ⟨4,[true,true,true,true,true,true,true,true,true,true,true]++L,[true,true]++[true]++R⟩ := by rfl
theorem step23 (k : Nat) : run0 parent (1*(6*k)) ⟨4,rep [true] (6*k+11),[true,true]++[false,false,false]++rep [true] (6*k+15)++[false,false,false]++[true]⟩ = some ⟨4,[true,true,true,true,true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+15)++[false,false,false]++[true]⟩ := by
  have h := sweepL parent 4 [true,true,true,true,true,true,true,true,true,true,true] [true,true] [true] [true] 1 one23 (6*k) ([]) ([false,false,false]++rep [true] (6*k+15)++[false,false,false]++[true])
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step24 (k : Nat) : run0 parent 12 ⟨4,[true,true,true,true,true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+15)++[false,false,false]++[true]⟩ = some ⟨0,[],[false]++rep [true] (6*k+13)++[false,false,false]++rep [true] (6*k+15)++[false,false,false]++[true]⟩ := by rfl

def family (k : Nat) : Z0 := ⟨0,[],[false]++rep [true] (6*k+7)++[false,false,false]++rep [true] (6*k+9)++[false,false,false]++[true]⟩

theorem first : run0 parent 256 ⟨0,[],[]⟩ = some (family 0) := by
  decide +kernel

theorem growth (k : Nat) :
    run0 parent (288*k+512) (family k) = some (family (k+1)) := by
  have h0 := step0 k
  have h1 := join0 h0 (step1 k)
  have h2 := join0 h1 (step2 k)
  have h3 := join0 h2 (step3 k)
  have h4 := join0 h3 (step4 k)
  have h5 := join0 h4 (step5 k)
  have h6 := join0 h5 (step6 k)
  have h7 := join0 h6 (step7 k)
  have h8 := join0 h7 (step8 k)
  have h9 := join0 h8 (step9 k)
  have h10 := join0 h9 (step10 k)
  have h11 := join0 h10 (step11 k)
  have h12 := join0 h11 (step12 k)
  have h13 := join0 h12 (step13 k)
  have h14 := join0 h13 (step14 k)
  have h15 := join0 h14 (step15 k)
  have h16 := join0 h15 (step16 k)
  have h17 := join0 h16 (step17 k)
  have h18 := join0 h17 (step18 k)
  have h19 := join0 h18 (step19 k)
  have h20 := join0 h19 (step20 k)
  have h21 := join0 h20 (step21 k)
  have h22 := join0 h21 (step22 k)
  have h23 := join0 h22 (step23 k)
  have h24 := join0 h23 (step24 k)
  rw [show 288*k+512 = 14+13*(2*k)+29+13*(2*k)+38+9*(6*k)+77+1*(6*k)+22+13*(2*k)+33+1*(6*k)+23+13*(2*k)+42+13*(2*k)+56+9*(6*k)+95+1*(6*k)+25+13*(2*k)+46+1*(6*k)+12 by omega]
  simpa only [family,show 6*(k+1)+7=6*k+13 by omega,
    show 6*(k+1)+9=6*k+15 by omega] using h24

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=
  never_of_growth parent family 256 (fun k => 288*k+512) first
    (fun k => by omega) growth m hm

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms cover
end BB6.Agent30F03AffinePair1

namespace BB6.Agent30F03AffinePair2
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def parent : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,0⟩, some ⟨true,false,4⟩, some ⟨false,true,4⟩, some ⟨false,false,0⟩, some ⟨true,false,4⟩, some ⟨true,true,2⟩, some ⟨false,false,3⟩])

theorem rep_three (n : Nat) : rep [true,true,true] n = rep [true] (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih,show 3*(n+1)=3*n+3 by omega]
    rfl
theorem rep_2k (k : Nat) : rep [true,true,true] (2*k) = rep [true] (6*k) := by
  rw [rep_three,show 3*(2*k)=6*k by omega]

theorem step0 (k : Nat) : run0 parent 10 ⟨0,[],[false]++rep [true] (6*k+7)++[false,false,false]++rep [true] (6*k+9)++[false,false,false]++[true]⟩ = some ⟨1,[false]++[true,true,true,true],rep [true] (6*k+4)++[false,false,false]++rep [true] (6*k+9)++[false,false,false]++[true]⟩ := by rfl

theorem one1 (L R : List Bool) : run0 parent 9 ⟨1,[false,true,true,true,true]++L,[true,true,true,true]++[true,true,true]++R⟩ = some ⟨1,[false,true,true,true,true]++[true,true,true]++L,[true,true,true,true]++R⟩ := by rfl
theorem step1 (k : Nat) : run0 parent (9*(2*k)) ⟨1,[false]++[true,true,true,true],rep [true] (6*k+4)++[false,false,false]++rep [true] (6*k+9)++[false,false,false]++[true]⟩ = some ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true]++[false,false,false]++rep [true] (6*k+9)++[false,false,false]++[true]⟩ := by
  have h := sweepR parent 1 [false,true,true,true,true] [true,true,true,true] [true,true,true] [true,true,true] 9 one1 (2*k) ([]) ([false,false,false]++rep [true] (6*k+9)++[false,false,false]++[true])
  rw [rep_2k] at h
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step2 (k : Nat) : run0 parent 22 ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true]++[false,false,false]++rep [true] (6*k+9)++[false,false,false]++[true]⟩ = some ⟨2,[false]++[true,true,true,true,true]++[false]++rep [true] (6*k+8),rep [true] (6*k+6)++[false,false,false]++[true]⟩ := by rfl

theorem one3 (L R : List Bool) : run0 parent 9 ⟨2,[false,true,true,true,true,true]++L,[true,true,true,true,true,true]++[true,true,true]++R⟩ = some ⟨2,[false,true,true,true,true,true]++[true,true,true]++L,[true,true,true,true,true,true]++R⟩ := by rfl
theorem step3 (k : Nat) : run0 parent (9*(2*k)) ⟨2,[false]++[true,true,true,true,true]++[false]++rep [true] (6*k+8),rep [true] (6*k+6)++[false,false,false]++[true]⟩ = some ⟨2,[false]++rep [true] (6*k+5)++[false]++rep [true] (6*k+8),[true,true,true,true,true,true]++[false,false,false]++[true]⟩ := by
  have h := sweepR parent 2 [false,true,true,true,true,true] [true,true,true,true,true,true] [true,true,true] [true,true,true] 9 one3 (2*k) ([false]++rep [true] (6*k+8)) ([false,false,false]++[true])
  rw [rep_2k] at h
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step4 (k : Nat) : run0 parent 29 ⟨2,[false]++rep [true] (6*k+5)++[false]++rep [true] (6*k+8),[true,true,true,true,true,true]++[false,false,false]++[true]⟩ = some ⟨4,[false]++rep [true] (6*k+10)++[false]++rep [true] (6*k+8),[true,true]++[false,false]++[true]⟩ := by rfl

theorem one5 (L R : List Bool) : run0 parent 9 ⟨4,[false,true,true,true,true,true,true,true,true,true,true]++[true]++L,[true,true]++R⟩ = some ⟨4,[false,true,true,true,true,true,true,true,true,true,true]++L,[true,true]++[true]++R⟩ := by rfl
theorem step5 (k : Nat) : run0 parent (9*(6*k)) ⟨4,[false]++rep [true] (6*k+10)++[false]++rep [true] (6*k+8),[true,true]++[false,false]++[true]⟩ = some ⟨4,[false]++[true,true,true,true,true,true,true,true,true,true]++[false]++rep [true] (6*k+8),rep [true] (6*k+2)++[false,false]++[true]⟩ := by
  have h := sweepL parent 4 [false,true,true,true,true,true,true,true,true,true,true] [true,true] [true] [true] 9 one5 (6*k) ([false]++rep [true] (6*k+8)) ([false,false]++[true])
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step6 (k : Nat) : run0 parent 77 ⟨4,[false]++[true,true,true,true,true,true,true,true,true,true]++[false]++rep [true] (6*k+8),rep [true] (6*k+2)++[false,false]++[true]⟩ = some ⟨4,rep [true] (6*k+7),[true,true]++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ := by rfl

theorem one7 (L R : List Bool) : run0 parent 1 ⟨4,[true,true,true,true,true,true,true]++[true]++L,[true,true]++R⟩ = some ⟨4,[true,true,true,true,true,true,true]++L,[true,true]++[true]++R⟩ := by rfl
theorem step7 (k : Nat) : run0 parent (1*(6*k)) ⟨4,rep [true] (6*k+7),[true,true]++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ = some ⟨4,[true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ := by
  have h := sweepL parent 4 [true,true,true,true,true,true,true] [true,true] [true] [true] 1 one7 (6*k) ([]) ([false,false,false]++rep [true] (6*k+10)++[false,false]++[true])
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step8 (k : Nat) : run0 parent 18 ⟨4,[true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ = some ⟨1,[false]++[true,true,true,true],rep [true] (6*k+6)++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ := by rfl

theorem one9 (L R : List Bool) : run0 parent 9 ⟨1,[false,true,true,true,true]++L,[true,true,true,true,true,true]++[true,true,true]++R⟩ = some ⟨1,[false,true,true,true,true]++[true,true,true]++L,[true,true,true,true,true,true]++R⟩ := by rfl
theorem step9 (k : Nat) : run0 parent (9*(2*k)) ⟨1,[false]++[true,true,true,true],rep [true] (6*k+6)++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ = some ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true,true,true]++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ := by
  have h := sweepR parent 1 [false,true,true,true,true] [true,true,true,true,true,true] [true,true,true] [true,true,true] 9 one9 (2*k) ([]) ([false,false,false]++rep [true] (6*k+10)++[false,false]++[true])
  rw [rep_2k] at h
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step10 (k : Nat) : run0 parent 25 ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true,true,true]++[false,false,false]++rep [true] (6*k+10)++[false,false]++[true]⟩ = some ⟨4,rep [true] (6*k+8),[true,true]++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ := by rfl

theorem one11 (L R : List Bool) : run0 parent 1 ⟨4,[true,true,true,true,true,true,true,true]++[true]++L,[true,true]++R⟩ = some ⟨4,[true,true,true,true,true,true,true,true]++L,[true,true]++[true]++R⟩ := by rfl
theorem step11 (k : Nat) : run0 parent (1*(6*k)) ⟨4,rep [true] (6*k+8),[true,true]++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ = some ⟨4,[true,true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ := by
  have h := sweepL parent 4 [true,true,true,true,true,true,true,true] [true,true] [true] [true] 1 one11 (6*k) ([]) ([false,false,false]++rep [true] (6*k+11)++[false,false]++[true])
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step12 (k : Nat) : run0 parent 19 ⟨4,[true,true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ = some ⟨1,[false]++[true,true,true,true],rep [true] (6*k+7)++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ := by rfl

theorem one13 (L R : List Bool) : run0 parent 9 ⟨1,[false,true,true,true,true]++L,[true,true,true,true,true,true,true]++[true,true,true]++R⟩ = some ⟨1,[false,true,true,true,true]++[true,true,true]++L,[true,true,true,true,true,true,true]++R⟩ := by rfl
theorem step13 (k : Nat) : run0 parent (9*(2*k)) ⟨1,[false]++[true,true,true,true],rep [true] (6*k+7)++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ = some ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true,true,true,true]++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ := by
  have h := sweepR parent 1 [false,true,true,true,true] [true,true,true,true,true,true,true] [true,true,true] [true,true,true] 9 one13 (2*k) ([]) ([false,false,false]++rep [true] (6*k+11)++[false,false]++[true])
  rw [rep_2k] at h
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step14 (k : Nat) : run0 parent 31 ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true,true,true,true]++[false,false,false]++rep [true] (6*k+11)++[false,false]++[true]⟩ = some ⟨2,[false]++[true,true,true,true,true]++[false]++rep [true] (6*k+11),rep [true] (6*k+8)++[false,false]++[true]⟩ := by rfl

theorem one15 (L R : List Bool) : run0 parent 9 ⟨2,[false,true,true,true,true,true]++L,[true,true,true,true,true,true,true,true]++[true,true,true]++R⟩ = some ⟨2,[false,true,true,true,true,true]++[true,true,true]++L,[true,true,true,true,true,true,true,true]++R⟩ := by rfl
theorem step15 (k : Nat) : run0 parent (9*(2*k)) ⟨2,[false]++[true,true,true,true,true]++[false]++rep [true] (6*k+11),rep [true] (6*k+8)++[false,false]++[true]⟩ = some ⟨2,[false]++rep [true] (6*k+5)++[false]++rep [true] (6*k+11),[true,true,true,true,true,true,true,true]++[false,false]++[true]⟩ := by
  have h := sweepR parent 2 [false,true,true,true,true,true] [true,true,true,true,true,true,true,true] [true,true,true] [true,true,true] 9 one15 (2*k) ([false]++rep [true] (6*k+11)) ([false,false]++[true])
  rw [rep_2k] at h
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step16 (k : Nat) : run0 parent 47 ⟨2,[false]++rep [true] (6*k+5)++[false]++rep [true] (6*k+11),[true,true,true,true,true,true,true,true]++[false,false]++[true]⟩ = some ⟨4,[false]++rep [true] (6*k+12)++[false]++rep [true] (6*k+11),[true,true,true,true]++[false,false,false]++[true]⟩ := by rfl

theorem one17 (L R : List Bool) : run0 parent 9 ⟨4,[false,true,true,true,true,true,true,true,true,true,true,true,true]++[true]++L,[true,true,true,true]++R⟩ = some ⟨4,[false,true,true,true,true,true,true,true,true,true,true,true,true]++L,[true,true,true,true]++[true]++R⟩ := by rfl
theorem step17 (k : Nat) : run0 parent (9*(6*k)) ⟨4,[false]++rep [true] (6*k+12)++[false]++rep [true] (6*k+11),[true,true,true,true]++[false,false,false]++[true]⟩ = some ⟨4,[false]++[true,true,true,true,true,true,true,true,true,true,true,true]++[false]++rep [true] (6*k+11),rep [true] (6*k+4)++[false,false,false]++[true]⟩ := by
  have h := sweepL parent 4 [false,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true] [true] [true] 9 one17 (6*k) ([false]++rep [true] (6*k+11)) ([false,false,false]++[true])
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step18 (k : Nat) : run0 parent 95 ⟨4,[false]++[true,true,true,true,true,true,true,true,true,true,true,true]++[false]++rep [true] (6*k+11),rep [true] (6*k+4)++[false,false,false]++[true]⟩ = some ⟨4,rep [true] (6*k+10),[true,true]++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ := by rfl

theorem one19 (L R : List Bool) : run0 parent 1 ⟨4,[true,true,true,true,true,true,true,true,true,true]++[true]++L,[true,true]++R⟩ = some ⟨4,[true,true,true,true,true,true,true,true,true,true]++L,[true,true]++[true]++R⟩ := by rfl
theorem step19 (k : Nat) : run0 parent (1*(6*k)) ⟨4,rep [true] (6*k+10),[true,true]++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ = some ⟨4,[true,true,true,true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ := by
  have h := sweepL parent 4 [true,true,true,true,true,true,true,true,true,true] [true,true] [true] [true] 1 one19 (6*k) ([]) ([false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true])
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step20 (k : Nat) : run0 parent 21 ⟨4,[true,true,true,true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ = some ⟨1,[false]++[true,true,true,true],rep [true] (6*k+9)++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ := by rfl

theorem one21 (L R : List Bool) : run0 parent 9 ⟨1,[false,true,true,true,true]++L,[true,true,true,true,true,true,true,true,true]++[true,true,true]++R⟩ = some ⟨1,[false,true,true,true,true]++[true,true,true]++L,[true,true,true,true,true,true,true,true,true]++R⟩ := by rfl
theorem step21 (k : Nat) : run0 parent (9*(2*k)) ⟨1,[false]++[true,true,true,true],rep [true] (6*k+9)++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ = some ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true,true,true,true,true,true]++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ := by
  have h := sweepR parent 1 [false,true,true,true,true] [true,true,true,true,true,true,true,true,true] [true,true,true] [true,true,true] 9 one21 (2*k) ([]) ([false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true])
  rw [rep_2k] at h
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step22 (k : Nat) : run0 parent 34 ⟨1,[false]++rep [true] (6*k+4),[true,true,true,true,true,true,true,true,true]++[false,false,false]++rep [true] (6*k+14)++[false,false,false]++[true]⟩ = some ⟨4,rep [true] (6*k+11),[true,true]++[false,false,false]++rep [true] (6*k+15)++[false,false,false]++[true]⟩ := by rfl

theorem one23 (L R : List Bool) : run0 parent 1 ⟨4,[true,true,true,true,true,true,true,true,true,true,true]++[true]++L,[true,true]++R⟩ = some ⟨4,[true,true,true,true,true,true,true,true,true,true,true]++L,[true,true]++[true]++R⟩ := by rfl
theorem step23 (k : Nat) : run0 parent (1*(6*k)) ⟨4,rep [true] (6*k+11),[true,true]++[false,false,false]++rep [true] (6*k+15)++[false,false,false]++[true]⟩ = some ⟨4,[true,true,true,true,true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+15)++[false,false,false]++[true]⟩ := by
  have h := sweepL parent 4 [true,true,true,true,true,true,true,true,true,true,true] [true,true] [true] [true] 1 one23 (6*k) ([]) ([false,false,false]++rep [true] (6*k+15)++[false,false,false]++[true])
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem step24 (k : Nat) : run0 parent 12 ⟨4,[true,true,true,true,true,true,true,true,true,true,true],rep [true] (6*k+2)++[false,false,false]++rep [true] (6*k+15)++[false,false,false]++[true]⟩ = some ⟨0,[],[false]++rep [true] (6*k+13)++[false,false,false]++rep [true] (6*k+15)++[false,false,false]++[true]⟩ := by rfl

def family (k : Nat) : Z0 := ⟨0,[],[false]++rep [true] (6*k+7)++[false,false,false]++rep [true] (6*k+9)++[false,false,false]++[true]⟩

theorem first : run0 parent 232 ⟨0,[],[]⟩ = some (family 0) := by
  decide +kernel

theorem growth (k : Nat) :
    run0 parent (240*k+440) (family k) = some (family (k+1)) := by
  have h0 := step0 k
  have h1 := join0 h0 (step1 k)
  have h2 := join0 h1 (step2 k)
  have h3 := join0 h2 (step3 k)
  have h4 := join0 h3 (step4 k)
  have h5 := join0 h4 (step5 k)
  have h6 := join0 h5 (step6 k)
  have h7 := join0 h6 (step7 k)
  have h8 := join0 h7 (step8 k)
  have h9 := join0 h8 (step9 k)
  have h10 := join0 h9 (step10 k)
  have h11 := join0 h10 (step11 k)
  have h12 := join0 h11 (step12 k)
  have h13 := join0 h12 (step13 k)
  have h14 := join0 h13 (step14 k)
  have h15 := join0 h14 (step15 k)
  have h16 := join0 h15 (step16 k)
  have h17 := join0 h16 (step17 k)
  have h18 := join0 h17 (step18 k)
  have h19 := join0 h18 (step19 k)
  have h20 := join0 h19 (step20 k)
  have h21 := join0 h20 (step21 k)
  have h22 := join0 h21 (step22 k)
  have h23 := join0 h22 (step23 k)
  have h24 := join0 h23 (step24 k)
  rw [show 240*k+440 = 10+9*(2*k)+22+9*(2*k)+29+9*(6*k)+77+1*(6*k)+18+9*(2*k)+25+1*(6*k)+19+9*(2*k)+31+9*(2*k)+47+9*(6*k)+95+1*(6*k)+21+9*(2*k)+34+1*(6*k)+12 by omega]
  simpa only [family,show 6*(k+1)+7=6*k+13 by omega,
    show 6*(k+1)+9=6*k+15 by omega] using h24

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=
  never_of_growth parent family 232 (fun k => 240*k+440) first
    (fun k => by omega) growth m hm

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms cover
end BB6.Agent30F03AffinePair2

