import F09CounterCore

namespace BB6.Agent10F15DoubleSweep
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
open BB6.Agent10F09Counter (A cfg)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def parent : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩,some ⟨false,false,5⟩,some ⟨true,true,2⟩,some ⟨true,false,5⟩,some ⟨false,true,3⟩,some ⟨false,true,1⟩,some ⟨true,false,4⟩,some ⟨true,false,1⟩,some ⟨false,false,0⟩,none,some ⟨false,false,2⟩,some ⟨true,false,3⟩])
def B := cfg 1
def P : List Bool := [true,true,false,false,true,false,false,true]
def W : List Bool := [false,true,false,false,true,false,true,true]
def Q : List Bool := [false,false,true,true]
def V : List Bool := [false,true,false,true]
def H : List Bool := [true,false,true]
def K : List Bool := [false,true,true,false,true,true]
def M : List Bool := [false,false,true,false,false,true,false,true,true]
def J : List Bool := [false,true]
def T0 : List Bool := [true,false,false,true,true,true,false,false,true,true,false,false,true,true,true]
def T1 : List Bool := [true,true,false,false,true,true,false,false,true,false,false,true,true,false,false,true,true,true,true]
def v0 : List Bool := [false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true,true]
def v1 : List Bool := [false,false,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,false,false,true,false,true,true]
def u0 : List Bool := [true,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true,true]
def u1 : List Bool := [true,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,false,false,true,false,true,true]

def T (p : Bool) : List Bool := if p then T1 else T0
def v (p : Bool) : List Bool := if p then v1 else v0
def u (p : Bool) : List Bool := if p then u1 else u0
def bridgeCost (p : Bool) : Nat := if p then 55 else 45

def outer (n m : Nat) (p : Bool) : Z0 :=
  A [] (H++rep P (n+1)++T p++rep Q m)

theorem start (R : List Bool) :
    run0 parent 13 (A [] (H++R)) = some (B K R) := by rfl

theorem pScan (L R : List Bool) :
    run0 parent 20 (B (K++L) (P++R)) = some (B (K++W++L) R) := by rfl

theorem bridge (p : Bool) (L R : List Bool) :
    run0 parent (bridgeCost p) (B (K++L) (T p++R)) =
      some (B (J++v p++L) R) := by cases p <;> rfl

theorem qScan (L R : List Bool) :
    run0 parent 10 (B (J++L) (Q++R)) =
      some (B (J++V++L) R) := by rfl

theorem turn (L : List Bool) :
    run0 parent 4 (B L []) = some (A L H) := by rfl

theorem qPop (L R : List Bool) :
    run0 parent 12 (A (V++L) (H++R)) =
      some (A L (H++Q++R)) := by rfl

theorem mid (p : Bool) (L R : List Bool) :
    run0 parent 15 (A (J++v p++L) (H++R)) =
      some (B (J++u p++L) (Q++R)) := by cases p <;> rfl

theorem ret0 (L R : List Bool) :
    run0 parent 69 (A (J++u false++W++L) (H++R)) =
      some (A (M++L) (H++T1++R)) := by rfl

theorem ret1 (L R : List Bool) :
    run0 parent 57 (A (J++u true++L) (H++R)) =
      some (A (M++L) (H++T0++R)) := by rfl

theorem pPop (L R : List Bool) :
    run0 parent 24 (A (M++W++L) (H++R)) =
      some (A (M++L) (H++P++R)) := by rfl

theorem finishRun (R : List Bool) :
    run0 parent 24 (A M (H++R)) =
      some (A [false] (H++P++R)) := by rfl

theorem pScanRep (n : Nat) (L R : List Bool) :
    run0 parent (20*n) (B (K++L) (rep P n++R)) =
      some (B (K++rep W n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := pScan L (rep P n++R)
    have h2 := ih (W++L)
    have hh := join0 h1 h2
    rw [show 20+20*n=20*(n+1) by omega] at hh
    simpa only [rep,List.append_assoc,← List.append_assoc (rep W n) W L,rep_snoc W n] using hh

theorem qScanRep (n : Nat) (L R : List Bool) :
    run0 parent (10*n) (B (J++L) (rep Q n++R)) =
      some (B (J++rep V n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := qScan L (rep Q n++R)
    have h2 := ih (V++L)
    have hh := join0 h1 h2
    rw [show 10+10*n=10*(n+1) by omega] at hh
    simpa only [rep,List.append_assoc,← List.append_assoc (rep V n) V L,rep_snoc V n] using hh

theorem commuteJ (n : Nat) (L : List Bool) :
    J++rep V n++L = rep V n++J++L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : J++V = V++J := rfl
    simp only [rep,List.append_assoc] at *
    calc
      J++(V++(rep V n++L)) = V++(J++(rep V n++L)) := by
        rw [← List.append_assoc J V, h, List.append_assoc]
      _ = V++(rep V n++(J++L)) := by rw [ih]

theorem qPopRep (n : Nat) (L R : List Bool) :
    run0 parent (12*n) (A (rep V n++L) (H++R)) =
      some (A L (H++rep Q n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := qPop (rep V n++L) R
    have h2 := ih (Q++R)
    have hh := join0 h1 h2
    rw [show 12+12*n=12*(n+1) by omega] at hh
    simpa only [rep,List.append_assoc,← List.append_assoc (rep Q n) Q R,rep_snoc Q n] using hh

theorem pPopRep (n : Nat) (L R : List Bool) :
    run0 parent (24*n) (A (M++rep W n++L) (H++R)) =
      some (A (M++L) (H++rep P n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := pPop (rep W n++L) R
    have h2 := ih (P++R)
    have hh := join0 h1 h2
    rw [show 24+24*n=24*(n+1) by omega] at hh
    simpa only [rep,List.append_assoc,← List.append_assoc (rep P n) P R,rep_snoc P n] using hh

theorem qPass (m : Nat) (L : List Bool) :
    run0 parent (10*m+4+12*m) (B (J++L) (rep Q m)) =
      some (A (J++L) (H++rep Q m)) := by
  have h1 := qScanRep m L []
  rw [commuteJ] at h1
  have h2 := turn (rep V m++(J++L))
  have h3 := qPopRep m (J++L) []
  simp only [List.append_assoc,List.append_nil] at h1 h2 h3
  exact join0 (join0 h1 h2) h3

theorem doublePass (p : Bool) (m : Nat) (L : List Bool) :
    Live parent (B (K++L) (T p++rep Q m))
      (A (J++u p++L) (H++rep Q (m+1))) := by
  have h1 := bridge p L (rep Q m)
  have h2 := qPass m (v p++L)
  have h3 := mid p L (rep Q m)
  have h4 := qPass (m+1) (u p++L)
  simp only [List.append_assoc] at h1 h2 h3 h4
  exact live_exact _ (by omega) (join0 (join0 (join0 h1 h2) h3) h4)

theorem finish (R : List Bool) :
    Live parent (A M (H++R)) (A [] (H++P++R)) := by
  exact ⟨24,_,by omega,finishRun R,⟨rfl,stack_symm (stack_pad [true] 1),stack_refl _⟩⟩

theorem setup (n m : Nat) (p : Bool) :
    Live parent (outer n m p) (A (J++u p++rep W (n+1)) (H++rep Q (m+1))) := by
  have h1 := start (rep P (n+1)++T p++rep Q m)
  have h2 := pScanRep (n+1) [] (T p++rep Q m)
  have h3 := doublePass p m (rep W (n+1))
  simp only [outer,List.append_nil,List.append_assoc] at h1 h2 h3 ⊢
  exact live_prefix _ (join0 h1 h2) h3

theorem step0 (n m : Nat) :
    Live parent (outer n m false) (outer n (m+1) true) := by
  have h1 := setup n m false
  have h2 := ret0 (rep W n) (rep Q (m+1))
  have h3 := pPopRep n [] (T1++rep Q (m+1))
  have h4 := finish (rep P n++T1++rep Q (m+1))
  simp only [rep,List.append_assoc,List.append_nil] at h1 h2 h3 h4
  have h4' : Live parent (A M (H++rep P n++T1++rep Q (m+1))) (outer n (m+1) true) := by
    simpa only [outer,T,if_true,rep,List.append_assoc] using h4
  simp only [rep,List.append_assoc] at h4'
  exact live_trans _ h1 (live_prefix _ (join0 h2 h3) h4')

theorem step1 (n m : Nat) :
    Live parent (outer n m true) (outer (n+1) (m+1) false) := by
  have h1 := setup n m true
  have h2 := ret1 (rep W (n+1)) (rep Q (m+1))
  have h3 := pPopRep (n+1) [] (T0++rep Q (m+1))
  have h4 := finish (rep P (n+1)++T0++rep Q (m+1))
  simp only [List.append_assoc,List.append_nil] at h1 h2 h3 h4
  have h4' : Live parent (A M (H++rep P (n+1)++T0++rep Q (m+1))) (outer (n+1) (m+1) false) := by
    simpa only [outer,T,Bool.false_eq_true,if_false,rep,List.append_assoc] using h4
  simp only [rep,List.append_assoc] at h4'
  exact live_trans _ h1 (live_prefix _ (join0 h2 h3) h4')

def Inv (z : Z0) : Prop := ∃ n m p, ZEq z (outer n m p)

-- authentic blank entry (947 primitive transitions)
def entryZ : Z0 := ⟨0,[true,false],(H++rep P 1++T0++rep Q 4).tail⟩
theorem entry : run0 parent 947 ⟨0,[],[]⟩ = some entryZ := by rfl

theorem entryInv : Inv entryZ :=
  ⟨0,4,false,⟨rfl,stack_symm (stack_pad [true] 1),stack_refl _⟩⟩

theorem progress (z : Z0) (h : Inv z) :
    ∃ k z', 0<k ∧ run0 parent k z=some z' ∧ Inv z' := by
  obtain ⟨n,m,p,he⟩ := h
  cases p
  · obtain ⟨k,z',hk,hr,hz⟩ := live_source _ (step0 n m) (z_symm he)
    exact ⟨k,z',hk,hr,n,m+1,true,hz⟩
  · obtain ⟨k,z',hk,hr,hz⟩ := live_source _ (step1 n m) (z_symm he)
    exact ⟨k,z',hk,hr,n+1,m+1,false,hz⟩

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=
  BB6.Agent10F02Correlated.never_of_section parent Inv 947 _ entry entryInv progress m hm

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms step0
#print axioms step1
#print axioms cover
end BB6.Agent10F15DoubleSweep
