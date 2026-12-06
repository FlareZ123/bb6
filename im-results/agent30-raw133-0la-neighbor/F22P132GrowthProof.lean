import BinaryGrowthCore
import F02CorrelatedProof
namespace BB6.Agent10F22P132
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def parent : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, some ⟨true,true,0⟩, some ⟨false,false,0⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨true,true,4⟩])

def cfg (L R : List Bool) : Z0 := ⟨0,R.headD false::L,R.tail⟩
def P : List Bool := [false,false,false,true,true,true]
def Q : List Bool := [true,false,true,true,false,true]
def A : List Bool := [true,false,true]
def S : List Bool := [false,true,true]
def U : List Bool := [false,false,false,true,true]
def V : List Bool := [false,false,false,true,true,false,true]

theorem start (R : List Bool) : run0 parent 9 (cfg [] (A++R)) =
    some (cfg (A++S) R) := by rfl

theorem push (L R : List Bool) : run0 parent 16 (cfg L (P++R)) =
    some (cfg (Q++L) R) := by rfl

theorem pop (L R : List Bool) : run0 parent 32 (cfg (Q++L) (A++R)) =
    some (cfg L (A++P++R)) := by rfl

theorem turnU (L : List Bool) : run0 parent 17 (cfg (A++L) U) =
    some (cfg (Q++L) A) := by rfl

theorem turnV (L : List Bool) : run0 parent 17 (cfg (A++L) V) =
    some (cfg (Q++L) (A++[true])) := by rfl

theorem restart (R : List Bool) : run0 parent 9 (cfg S (A++R)) =
    some (cfg Q R) := by rfl

theorem endU (L : List Bool) : run0 parent 40 (cfg (Q++L) []) =
    some (cfg L (A++V)) := by rfl

theorem endV (L : List Bool) : run0 parent 32 (cfg (Q++L) [true]) =
    some (cfg L (A++U)) := by rfl

theorem pushAll (n : Nat) (L R : List Bool) :
    run0 parent (16*n) (cfg L (rep P n++R)) =
      some (cfg (rep Q n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (push L (rep P n++R)) (ih (Q++L))
    rw [show 16+16*n=16*(n+1) by omega] at h
    simpa only [rep,List.append_assoc,← List.append_assoc (rep Q n) Q L,rep_snoc Q n] using h

theorem popAll (n : Nat) (L R : List Bool) :
    run0 parent (32*n) (cfg (rep Q n++L) (A++R)) =
      some (cfg L (A++rep P n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (pop (rep Q n++L) R) (ih (P++R))
    rw [show 32+32*n=32*(n+1) by omega] at h
    simpa only [rep,List.append_assoc,← List.append_assoc (rep P n) P R,rep_snoc P n] using h

theorem alignInput (n : Nat) : rep Q n++(A++S) = A++(rep Q n++S) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc,ih]
    rfl

theorem turnAllU (n : Nat) :
    run0 parent 17 (cfg (rep Q n++(A++S)) U) =
      some (cfg (rep Q (n+1)++S) A) := by
  rw [alignInput]
  have h := turnU (rep Q n++S)
  simpa only [rep,List.append_assoc] using h

theorem turnAllV (n : Nat) :
    run0 parent 17 (cfg (rep Q n++(A++S)) V) =
      some (cfg (rep Q (n+1)++S) (A++[true])) := by
  rw [alignInput]
  have h := turnV (rep Q n++S)
  simpa only [rep,List.append_assoc] using h

theorem advanceU_run (n : Nat) :
    run0 parent (96*n+155) (cfg [] (A++rep P n++U)) =
      some (cfg [] (A++rep P (n+1)++V)) := by
  have h1 := start (rep P n++U)
  have h2 := pushAll n (A++S) U
  have h3 := turnAllU n
  have h4 := popAll (n+1) S []
  have h5 := restart (rep P (n+1))
  have h6 := pushAll (n+1) Q []
  have h7 := endU (rep Q (n+1))
  have h8 := popAll (n+1) [] V
  simp only [List.append_nil] at h4 h6 h8
  have he : rep Q (n+1)++Q = Q++rep Q (n+1) := rep_snoc Q (n+1)
  rw [he] at h6
  have hh := join0 (join0 (join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6) h7) h8
  rw [show 9+16*n+17+32*(n+1)+9+16*(n+1)+40+32*(n+1) = 96*n+155 by omega] at hh
  simpa only [List.append_assoc] using hh

theorem advanceU (n : Nat) :
    Live parent (cfg [] (A++rep P n++U)) (cfg [] (A++rep P (n+1)++V)) :=
  live_exact _ (by omega) (advanceU_run n)

theorem advanceV_run (n : Nat) :
    run0 parent (96*n+147) (cfg [] (A++rep P n++V)) =
      some (cfg [] (A++rep P (n+1)++U)) := by
  have h1 := start (rep P n++V)
  have h2 := pushAll n (A++S) V
  have h3 := turnAllV n
  have h4 := popAll (n+1) S [true]
  have h5 := restart (rep P (n+1)++[true])
  have h6 := pushAll (n+1) Q [true]
  have h7 := endV (rep Q (n+1))
  have h8 := popAll (n+1) [] U
  simp only [List.append_nil] at h8
  have he : rep Q (n+1)++Q = Q++rep Q (n+1) := rep_snoc Q (n+1)
  rw [he] at h6
  have hh := join0 (join0 (join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6) h7) h8
  rw [show 9+16*n+17+32*(n+1)+9+16*(n+1)+32+32*(n+1) = 96*n+147 by omega] at hh
  simpa only [List.append_assoc] using hh

theorem advanceV (n : Nat) :
    Live parent (cfg [] (A++rep P n++V)) (cfg [] (A++rep P (n+1)++U)) :=
  live_exact _ (by omega) (advanceV_run n)

theorem entry : run0 parent 59 ⟨0,[],[]⟩ = some (cfg [] (A++U)) := by rfl

def Inv (z : Z0) : Prop :=
  ∃ n : Nat, ZEq z (cfg [] (A++rep P n++U)) ∨ ZEq z (cfg [] (A++rep P n++V))

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section parent Inv 59 (cfg [] (A++U)) entry _ _ m hm
  · exact ⟨0,Or.inl (z_refl _)⟩
  · intro z hz
    obtain ⟨n,h|h⟩ := hz
    · obtain ⟨t,z',ht,hr,hz'⟩ := live_source parent (advanceU n) (z_symm h)
      exact ⟨t,z',ht,hr,n+1,Or.inr hz'⟩
    · obtain ⟨t,z',ht,hr,hz'⟩ := live_source parent (advanceV n) (z_symm h)
      exact ⟨t,z',ht,hr,n+1,Or.inl hz'⟩
#print axioms advanceU_run
#print axioms advanceV_run
#print axioms cover

end BB6.Agent10F22P132
