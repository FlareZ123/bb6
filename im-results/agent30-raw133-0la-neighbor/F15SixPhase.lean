import F09CounterCore

namespace BB6.Agent10F15SixPhase
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
open BB6.Agent10F09Counter (A cfg)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def parent : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩,some ⟨false,false,5⟩,some ⟨true,true,2⟩,none,some ⟨false,true,3⟩,some ⟨false,true,4⟩,some ⟨true,false,4⟩,some ⟨false,false,3⟩,some ⟨false,false,0⟩,some ⟨false,true,0⟩,some ⟨false,true,5⟩,some ⟨true,false,3⟩])
def B := cfg 1
def D := cfg 3
def P : List Bool := [false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,false,true,false,false,true,true,false,false,true]
def W : List Bool := [false,false,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false]
def K : List Bool := [true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false]
def M : List Bool := [false,true,true,false,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,false,true,true,false,false,true,true]
def Z : List Bool := [false,false,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true]
def H0 : List Bool := [false,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true,true,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,false,true,true,false,false,true]
def H1 : List Bool := [false,false,true,true,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,false,true,false,false,true,true,false,false,true]
def H2 : List Bool := [false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,false,true,false,false,true,true,false,false,true]
def T0 : List Bool := [false,false,true,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,false,true]
def T1 : List Bool := [false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true,true,false,false,true]

def T (p : Bool) : List Bool := if p then T1 else T0
def H (i : Fin 3) : List Bool := if i=0 then H0 else if i=1 then H1 else H2
def rawA (R : List Bool) : Z0 := ⟨0,[],R.tail⟩
def outer (n : Nat) (p : Bool) (i : Fin 3) : Z0 :=
  rawA (H i++rep P n++T p)

theorem short0 (R : List Bool) :
    run0 parent 99 (rawA (H0++R)) = some (rawA (H1++R)) := by rfl
theorem short1 (R : List Bool) :
    run0 parent 23 (rawA (H1++R)) = some (rawA (H2++R)) := by rfl
theorem start (R : List Bool) :
    run0 parent 115 (rawA (H2++false::R)) = some (B (K++Z) (false::R)) := by rfl
theorem forward (L R : List Bool) :
    run0 parent 53 (B (K++L) (P++false::R)) =
      some (B (K++W++L) (false::R)) := by rfl
theorem turn0 (L : List Bool) :
    run0 parent 266 (B (K++L) T0) = some (D (M++L) (false::T1)) := by rfl
theorem turn1 (L : List Bool) :
    run0 parent 336 (B (K++L) T1) = some (D (M++L) (false::(P++T0))) := by rfl
theorem backward (L R : List Bool) :
    run0 parent 129 (D (M++W++L) (false::R)) =
      some (D (M++L) (false::(P++R))) := by rfl
theorem finish (R : List Bool) :
    run0 parent 50 (D (M++Z) (false::R)) = some (rawA (H0++R)) := by rfl
theorem repHead (n : Nat) (R : List Bool) :
    false::(rep P n++false::R).tail = rep P n++false::R := by cases n <;> rfl

theorem forwardRep (n : Nat) (L R : List Bool) :
    run0 parent (53*n) (B (K++L) (rep P n++false::R)) =
      some (B (K++rep W n++L) (false::R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := forward L ((rep P n++false::R).tail)
    have h2 := ih (W++L)
    rw [repHead] at h1
    simp only [List.append_assoc] at h1 h2
    have hh := join0 h1 h2
    rw [show 53+53*n=53*(n+1) by omega] at hh
    simpa only [rep,List.append_assoc,← List.append_assoc (rep W n) W L,rep_snoc W n] using hh

theorem backwardRep (n : Nat) (L R : List Bool) :
    run0 parent (129*n) (D (M++rep W n++L) (false::R)) =
      some (D (M++L) (false::(rep P n++R))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := backward (rep W n++L) R
    have h2 := ih (P++R)
    have hh := join0 h1 h2
    rw [show 129+129*n=129*(n+1) by omega] at hh
    simpa only [rep,List.append_assoc,← List.append_assoc (rep P n) P R,rep_snoc P n] using hh

theorem long0 (n : Nat) : Live parent (outer n false 2) (outer n true 0) := by
  have h1 := start ((rep P n++T0).tail)
  have he : false::(rep P n++T0).tail = rep P n++T0 := by cases n <;> rfl
  rw [he] at h1
  have h2 := forwardRep n Z T0.tail
  have h3 := turn0 (rep W n++Z)
  have h4 := backwardRep n Z T1
  have h5 := finish (rep P n++T1)
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  exact live_exact _ (by omega) (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5)
theorem long1 (n : Nat) : Live parent (outer n true 2) (outer (n+1) false 0) := by
  have h1 := start ((rep P n++T1).tail)
  have he1 : false::(rep P n++T1).tail = rep P n++T1 := by cases n <;> rfl
  rw [he1] at h1
  have h2 := forwardRep n Z T1.tail
  have h3 := turn1 (rep W n++Z)
  have h4 := backwardRep n Z (P++T0)
  have h5 := finish (rep P n++P++T0)
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  have hh := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  have he : rep P n++(P++T0) = rep P (n+1)++T0 := by
    rw [← List.append_assoc (rep P n) P T0, rep_snoc]
    rfl
  rw [he] at hh
  exact live_exact _ (by omega) hh

def Inv (z : Z0) : Prop := ∃ n p i, ZEq z (outer n p i)
theorem entry : run0 parent 1307 ⟨0,[],[]⟩ = some (outer 0 false 0) := by rfl

theorem progress (z : Z0) (h : Inv z) :
    ∃ k z', 0<k ∧ run0 parent k z=some z' ∧ Inv z' := by
  obtain ⟨n,p,i,he⟩ := h
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi with rfl|rfl|rfl
  · have hs : Live parent (outer n p 0) (outer n p 1) :=
      live_exact _ (by decide : 0<99) (short0 (rep P n++T p))
    obtain ⟨k,z',hk,hr,hz⟩ := live_source _ hs (z_symm he)
    exact ⟨k,z',hk,hr,n,p,1,hz⟩
  · have hs : Live parent (outer n p 1) (outer n p 2) :=
      live_exact _ (by decide : 0<23) (short1 (rep P n++T p))
    obtain ⟨k,z',hk,hr,hz⟩ := live_source _ hs (z_symm he)
    exact ⟨k,z',hk,hr,n,p,2,hz⟩
  · cases p
    · obtain ⟨k,z',hk,hr,hz⟩ := live_source _ (long0 n) (z_symm he)
      exact ⟨k,z',hk,hr,n,true,0,hz⟩
    · obtain ⟨k,z',hk,hr,hz⟩ := live_source _ (long1 n) (z_symm he)
      exact ⟨k,z',hk,hr,n+1,false,0,hz⟩

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=
  BB6.Agent10F02Correlated.never_of_section parent Inv 1307 _ entry
    ⟨0,false,0,z_refl _⟩ progress m hm

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms long0
#print axioms long1
#print axioms cover
end BB6.Agent10F15SixPhase
