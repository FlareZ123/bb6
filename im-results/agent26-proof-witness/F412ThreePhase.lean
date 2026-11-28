import F412TripleSweep

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412ThreePhase
open BB6Coverage BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent13BlankDelay
open BB6.Agent26F412TripleSweep hiding p C growth initial rightBlock leftBlock turn finish never cover

/-- A1=1RE, F0=1RA, B1=0RD. E1 remains unspecified. -/
def p : PartialMachine :=
  refine (refine (fChild (6 : Fin 9) ⟨true,true,4⟩)
    (5,false) (some ⟨true,true,0⟩)) (1,true) (some ⟨false,true,3⟩)

def H : List Bool := [true,true,false]
def S0 : List Bool := [true,false,true,true,false,true,true,false,true]
def S1 : List Bool := H ++ S0
def S2 : List Bool := [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true]
def C (n : Nat) (S : List Bool) : Z0 := ⟨2,[],rep I (n+2) ++ S⟩

theorem initial (R : List Bool) : run0 p 22 ⟨2,[],I++R⟩ = some ⟨2,A++Z,R⟩ := by rfl
theorem rightBlock (L R : List Bool) : run0 p 22 ⟨2,A++L,I++R⟩ = some ⟨2,A++O++L,R⟩ := by rfl
theorem leftBlock (L R : List Bool) : run0 p 8 ⟨2,B++O++L,R⟩ = some ⟨2,B++L,I++R⟩ := by rfl
theorem finish (R : List Bool) : run0 p 13 ⟨2,B++Z,R⟩ = some ⟨2,[],three++R⟩ := by rfl

theorem turn0 (L : List Bool) :
    run0 p 420 ⟨2,A++O++L,S0⟩ = some ⟨2,B++L,rep I 4++S0⟩ := by rfl
theorem turn1 (L : List Bool) :
    run0 p 108 ⟨2,A++O++L,S1⟩ = some ⟨2,B++L,H++S2⟩ := by rfl
theorem turn2 (L : List Bool) :
    run0 p 552 ⟨2,A++O++L,S2⟩ = some ⟨2,B++L,rep I 5++S1⟩ := by rfl

/-- Compose an arbitrary-length right and left sweep with a fixed end-turn.
    Every unused tape tail is universally quantified in the primitive blocks. -/
theorem epoch (n t : Nat) (S T : List Bool)
    (turn : ∀ L, run0 p t ⟨2,A++O++L,S⟩ = some ⟨2,B++L,T⟩) :
    run0 p (30*n+t+57) (C n S) = some ⟨2,[],three++(rep I n++T)⟩ := by
  have h1 : run0 p 22 (C n S) = some ⟨2,A++Z,rep I (n+1)++S⟩ := by
    simpa only [C,rep,List.append_assoc] using initial (rep I (n+1)++S)
  have h2 := sweepR p 2 A [] I O 22
    (by intro L R; simpa only [List.nil_append] using rightBlock L R) (n+1) Z S
  have h2' : run0 p (22*(n+1)) ⟨2,A++Z,rep I (n+1)++S⟩ =
      some ⟨2,A++O++(rep O n++Z),S⟩ := by
    simpa only [List.nil_append,rep,List.append_assoc] using h2
  have h3 := turn (rep O n++Z)
  have h4 := sweepL p 2 B [] O I 8
    (by intro L R; simpa only [List.nil_append] using leftBlock L R) n Z T
  have h4' : run0 p (8*n) ⟨2,B++(rep O n++Z),T⟩ =
      some ⟨2,B++Z,rep I n++T⟩ := by
    simpa only [List.nil_append,List.append_assoc] using h4
  have h5 := finish (rep I n++T)
  have hh := join0 (join0 (join0 (join0 h1 h2') h3) h4') h5
  have ht : 22+22*(n+1)+t+8*n+13 = 30*n+t+57 := by omega
  rw [ht] at hh
  exact hh

theorem prepend_normal (n m k : Nat) (S T : List Bool)
    (hf : three ++ rep I m ++ S = rep I k ++ T) :
    three ++ (rep I n ++ (rep I m ++ S)) = rep I (n+k) ++ T := by
  rw [← List.append_assoc three (rep I n) _,three_comm n,List.append_assoc (rep I n),
    ← List.append_assoc three (rep I m),hf,← List.append_assoc,rep_add]

theorem phase0 (n : Nat) : run0 p (30*n+477) (C n S0) = some (C (n+3) S1) := by
  have h := epoch n 420 S0 (rep I 4++S0) turn0
  have hnorm := prepend_normal n 4 5 S0 S1 (by rfl)
  rw [hnorm] at h
  exact h

theorem phase1 (n : Nat) : run0 p (30*n+165) (C n S1) = some (C n S2) := by
  have h := epoch n 108 S1 (H++S2) turn1
  have hnorm : three ++ (rep I n ++ (H++S2)) = rep I (n+2) ++ S2 := by
    rw [← List.append_assoc three (rep I n) _,three_comm n,List.append_assoc (rep I n),
      ← List.append_assoc three H]
    change rep I n ++ (rep I 2 ++ S2) = rep I (n+2) ++ S2
    rw [← List.append_assoc,rep_add]
  rw [hnorm] at h
  exact h

theorem phase2 (n : Nat) : run0 p (30*n+609) (C n S2) = some (C (n+5) S0) := by
  have h := epoch n 552 S2 (rep I 5++S1) turn2
  have hnorm := prepend_normal n 5 7 S1 S0 (by rfl)
  rw [hnorm] at h
  exact h

theorem cycle (n : Nat) : run0 p (90*n+1431) (C n S0) = some (C (n+8) S0) := by
  have hh := join0 (join0 (phase0 n) (phase1 (n+3))) (phase2 (n+3))
  have ht : 30*n+477+(30*(n+3)+165)+(30*(n+3)+609) = 90*n+1431 := by omega
  rw [ht] at hh
  exact hh

def family (n : Nat) := C (8*n+7) S0

theorem entry : run0 p 1423 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem growth (n : Nat) : run0 p (720*n+2061) (family n) = some (family (n+1)) := by
  have h := cycle (8*n+7)
  have h1 : 90*(8*n+7)+1431 = 720*n+2061 := by omega
  have h2 : 8*n+7+8 = 8*(n+1)+7 := by omega
  rw [h1,h2] at h
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 1423 (fun n => 720*n+2061) entry (by intro n; omega) growth m hm

theorem cover (bound : Nat) (m : Machine) (hm : compatible p m) : WeightedBound bound m :=
  weighted_never bound m (never m hm)

#print axioms entry
#print axioms phase0
#print axioms phase1
#print axioms phase2
#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent26F412ThreePhase
