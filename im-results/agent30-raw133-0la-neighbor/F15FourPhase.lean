import F09CounterCore

namespace BB6.Agent10F15FourPhase
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
open BB6.Agent10F09Counter (A cfg)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def parent (v : Bool) : PartialMachine := if v then forgetHaltRows (literal [some ⟨true,true,1⟩,some ⟨false,false,5⟩,some ⟨true,true,2⟩,some ⟨true,false,2⟩,some ⟨false,true,3⟩,some ⟨false,true,3⟩,some ⟨true,false,4⟩,some ⟨true,true,1⟩,some ⟨false,false,0⟩,some ⟨false,false,4⟩,none,some ⟨true,false,3⟩]) else forgetHaltRows (literal [some ⟨true,true,1⟩,some ⟨false,false,5⟩,some ⟨true,true,2⟩,some ⟨true,false,2⟩,some ⟨false,true,3⟩,some ⟨false,true,1⟩,some ⟨true,false,4⟩,some ⟨true,true,1⟩,some ⟨false,false,0⟩,some ⟨false,false,4⟩,none,some ⟨true,false,3⟩])
def E := cfg 4
def rawA (R : List Bool) : Z0 := ⟨0,[],R.tail⟩
def H : List Bool := [false,false,true,true,false,false,true]
def X : List Bool := [true,true,false,false,true,false,true,true,false,false,true,true,true,false,false,false]
def W : List Bool := [true,true,false,true,true,false,true,true,false,false,false,true,true,false,true,true]
def U : List Bool := [false,true,true,false,false,true,true,true,false,false,false,true,true,false,false,true]
def I : List Bool := [true,true,false,false,true]
def Y : List Bool := [true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true]
def K : List Bool := [false,true,true]
def F : List Bool := [false,false,true,true,false,false,false]
def S1 : List Bool := [false,false,true,true,false,false,false,false,true,true,false,false]
def S2 : List Bool := [false,false,false,false,true,true,false,false,true,false,true,true,false,false]
def S3 : List Bool := [false,false,true,true,false,false,true,true,true,false,false,true,false,true,true,false,false]
def B1 : List Bool := [true,true,true,false,false,false,true,true,false,false,true]
def T0 : List Bool := [false,true,true,false,false,true,true,true,false,false,true,true,true,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true]
def T1 : List Bool := [true,true,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,false,false,true]
def T2 : List Bool := [true,true,false,false,true,false,false,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,false,false,true]
def T3 : List Bool := [true,true,false,false,true,false,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,false,false,true]
def V0 : List Bool := [false,true,true,false,false,false,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,false,false,true]
def V1 : List Bool := [false,false,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,false,false,true]
def V2 : List Bool := [false,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,false,false,true]
def V3 : List Bool := [false,true,true,false,false,true,true,true,false,false,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true]

def T (p : Fin 4) : List Bool :=
  if p=0 then T0 else if p=1 then T1 else if p=2 then T2 else T3
def V (p : Fin 4) : List Bool :=
  if p=0 then V0 else if p=1 then V1 else if p=2 then V2 else V3
def fCost (v : Bool) : Nat := if v then 36 else 48
def bCost (v : Bool) : Nat := if v then 32 else 34
def sCost (v : Bool) : Nat := if v then 14 else 16
def tCost (v : Bool) (p : Fin 4) : Nat :=
  if p=0 then (if v then 79 else 95) else
  if p=1 then (if v then 47 else 57) else
  if p=2 then (if v then 35 else 41) else (if v then 121 else 143)
def outer (n : Nat) (p : Fin 4) (R : List Bool) : Z0 :=
  rawA (H++rep X (n+1)++T p++R)

theorem forward (v : Bool) (L R : List Bool) :
    run0 (parent v) (fCost v) (A L (H++X++R)) =
      some (A (W++L) (H++R)) := by cases v <;> rfl
theorem forwardRaw (v : Bool) (R : List Bool) :
    run0 (parent v) (fCost v) (rawA (H++X++R)) =
      some (A W (H++R)) := by cases v <;> rfl
theorem turn (v : Bool) (p : Fin 4) (L R : List Bool) :
    run0 (parent v) (tCost v p) (A L (H++T p++R)) =
      some (E (K++L) (true::(V p++R))) := by
  have hp : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
  rcases hp with rfl|rfl|rfl|rfl <;> cases v <;> rfl
theorem backward (v : Bool) (L R : List Bool) :
    run0 (parent v) (bCost v) (E (K++W++L) (true::R)) =
      some (E (K++L) (true::(U++R))) := by cases v <;> rfl
theorem finish (v : Bool) (R : List Bool) :
    run0 (parent v) 6 (E K (true::R)) = some (rawA (F++R)) := by cases v <;> rfl
theorem short1 (v : Bool) (R : List Bool) :
    run0 (parent v) (sCost v) (rawA (S1++R)) = some (rawA (S2++R)) := by cases v <;> rfl
theorem short2 (v : Bool) (R : List Bool) :
    run0 (parent v) 9 (rawA (S2++R)) = some (rawA (S3++R)) := by cases v <;> rfl

theorem forwardRep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (parent v) (fCost v*n) (A L (H++rep X n++R)) =
      some (A (rep W n++L) (H++R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := forward v L (rep X n++R)
    have h2 := ih (W++L)
    simp only [List.append_assoc] at h1 h2
    have hh := join0 h1 h2
    rw [show fCost v+fCost v*n=fCost v*(n+1) by rw [Nat.mul_succ,Nat.add_comm]] at hh
    simpa only [rep,List.append_assoc,← List.append_assoc (rep W n) W L,rep_snoc W n] using hh

theorem backwardRep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (parent v) (bCost v*n) (E (K++rep W n++L) (true::R)) =
      some (E (K++L) (true::(rep U n++R))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := backward v (rep W n++L) R
    have h2 := ih (U++R)
    simp only [List.append_assoc] at h1 h2
    have hh := join0 h1 h2
    rw [show bCost v+bCost v*n=bCost v*(n+1) by rw [Nat.mul_succ,Nat.add_comm]] at hh
    simpa only [rep,List.append_assoc,← List.append_assoc (rep U n) U R,rep_snoc U n] using hh

theorem rot (n : Nat) (R : List Bool) :
    I++rep U n++R = rep X n++I++R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : I++U = X++I := by rfl
    simp only [rep,List.append_assoc] at *
    calc
      I++(U++(rep U n++R)) = (I++U)++(rep U n++R) := by rw [List.append_assoc]
      _ = (X++I)++(rep U n++R) := by rw [h]
      _ = X++(I++(rep U n++R)) := by rw [List.append_assoc]
      _ = X++(rep X n++(I++R)) := by rw [ih]

def next (p : Fin 4) : Fin 4 := if p=0 then 1 else if p=1 then 2 else if p=2 then 3 else 0
def count (n : Nat) (p : Fin 4) : Nat := if p=3 then n+1 else n
def tail (p : Fin 4) (R : List Bool) : List Bool := if p=3 then Y++R else R

theorem nextWord (n : Nat) (p : Fin 4) (R : List Bool) :
    S3++B1++rep U n++V p++R =
      H++rep X (count n p+1)++T (next p)++tail p R := by
  have h : S3++B1 = H++X++I := by rfl
  have h1 : S3++B1++rep U n++V p++R = H++X++(I++rep U n++(V p++R)) := by
    rw [h]
    simp only [List.append_assoc]
  rw [h1,rot]
  simp only [List.append_assoc]
  have hp : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
  rcases hp with rfl|rfl|rfl|rfl
  · have h0 : I++V 0 = T 1 := by rfl
    rw [← List.append_assoc I, h0]
    simp only [next,count,tail]
    rfl
  · have h0 : I++V 1 = T 2 := by rfl
    rw [← List.append_assoc I, h0]
    rfl
  · have h0 : I++V 2 = T 3 := by rfl
    rw [← List.append_assoc I, h0]
    rfl
  · have h0 : I++V 3 = X++T 0++Y := by rfl
    rw [← List.append_assoc I, h0]
    simp only [List.append_assoc]
    have h2 : rep X n++(X++(T 0++(Y++R))) =
        rep X (n+1)++(T 0++(Y++R)) := by
      rw [← List.append_assoc (rep X n) X, rep_snoc]
      rfl
    rw [h2]
    rfl

theorem step (v : Bool) (n : Nat) (p : Fin 4) (R : List Bool) :
    Live (parent v) (outer n p R) (outer (count n p) (next p) (tail p R)) := by
  have h1 := forwardRaw v (rep X n++T p++R)
  have h2 := forwardRep v n W (T p++R)
  have h3 := turn v p (rep W (n+1)) R
  have h4 := backwardRep v (n+1) [] (V p++R)
  have h5 := finish v (rep U (n+1)++V p++R)
  have hh2 : rep W n++W = rep W (n+1) := by rw [rep_snoc]; rfl
  rw [hh2] at h2
  simp only [List.append_nil,List.append_assoc] at h1 h2 h3 h4 h5
  have hh := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  have he : F++rep U (n+1)++V p++R = S1++B1++rep U n++V p++R := by
    have h : F++U = S1++B1 := by rfl
    simp only [rep,List.append_assoc]
    rw [← List.append_assoc F U, h]
    simp only [List.append_assoc]
  have hh' : run0 (parent v) (fCost v + fCost v*n + tCost v p + bCost v*(n+1) + 6) (outer n p R) =
      some (rawA (S1++B1++rep U n++V p++R)) := by
    rw [show F++(rep U (n+1)++(V p++R)) = S1++B1++rep U n++V p++R by simpa only [List.append_assoc] using he] at hh
    simpa only [outer,rep,List.append_assoc] using hh
  have h6 := short1 v (B1++rep U n++V p++R)
  have h7 := short2 v (B1++rep U n++V p++R)
  simp only [List.append_assoc] at hh' h6 h7
  have hfinal := join0 (join0 hh' h6) h7
  have hf : S3++(B1++(rep U n++(V p++R))) =
      H++rep X (count n p+1)++T (next p)++tail p R := by
    simpa only [List.append_assoc] using nextWord n p R
  rw [hf] at hfinal
  exact live_exact _ (by omega) hfinal

def Inv (z : Z0) : Prop := ∃ n p R, ZEq z (outer n p R)
def entryCost (v : Bool) : Nat := if v then 737 else 855
theorem entry (v : Bool) :
    run0 (parent v) (entryCost v) ⟨0,[],[]⟩ = some (outer 1 0 []) := by cases v <;> rfl

theorem progress (v : Bool) (z : Z0) (h : Inv z) :
    ∃ k z', 0<k ∧ run0 (parent v) k z=some z' ∧ Inv z' := by
  obtain ⟨n,p,R,he⟩ := h
  obtain ⟨k,z',hk,hr,hz⟩ := live_source _ (step v n p R) (z_symm he)
  exact ⟨k,z',hk,hr,count n p,next p,tail p R,hz⟩

theorem never (v : Bool) (m : Machine) (hm : compatible (parent v) m) : NeverHalts m :=
  BB6.Agent10F02Correlated.never_of_section (parent v) Inv (entryCost v) _ (entry v)
    ⟨1,0,[],z_refl _⟩ (progress v) m hm

theorem cover (v : Bool) (B : Nat) : Cover (WeightedBound B) (parent v) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never v m hm)

#print axioms step
#print axioms cover
end BB6.Agent10F15FourPhase
