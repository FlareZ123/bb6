import F09CounterCore
namespace BB6.Agent10F15PhaseGrowth
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
open BB6.Agent10F09Counter (A cfg)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def parent : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, some ⟨false,false,5⟩, some ⟨false,true,0⟩, some ⟨true,false,3⟩])

def H : List Bool := [false,false,true,true,false]
def I : List Bool := [true,true,false,false,true]
def J : List Bool := [false,false,true,false,false,true,true,true,false,false,true,false,false,true,false,false,true,true,true,false]
def P : List Bool := [true,true,false,false,true,false,false,true,false,false,true,true,true,false,false,true,false,false,true,false,false,true,true,true,false]
def U : List Bool := [false,false]
def X : List Bool := [true,false,false,true,true,true,false,false,true,false,false,true,false,false,true,true,true,false,true,true,false,false,true,false,false]
def G : List Bool := [true,true,true,true,false,true,true,false,true,true]
def K : List Bool := [true,true,true,true,false]
def Gt : List Bool := [true,true,false,true,true]
def Q : List Bool := [true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true]
def Qt : List Bool := [true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false]
def V : List Bool := [false,false,false,false]
def Y : List Bool := [true,false,false,true,false,false,true,false,false,true,true,true,false,true,true,false,false,true,false,false,true,false,false,true,true]
def a : List Bool := [true,true,false,false,true,false,false,true,false,false,true,true]
def b : List Bool := [true,false,false,true,false,false,true,false,false,true,true,true,false]

inductive Phase where
  | p0 | p1 | p2 | p3 | p4
def tail : Phase → List Bool
  | .p0 => [false,true]
  | .p1 => [false,true,false,false,true,false,false,true,true]
  | .p2 => [false,true,false,false,true,false,false,true,true,false,false,true,false,false,true]
  | .p3 => [true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true]
  | .p4 => [true,true,false,false,true,false,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true]
def next : Phase → Phase
  | .p0 => .p1
  | .p1 => .p2
  | .p2 => .p3
  | .p3 => .p4
  | .p4 => .p0
def delta : Phase → Nat
  | .p4 => 1
  | _ => 0
def mid : Phase → List Bool
  | .p4 => P++tail .p0
  | p => tail (next p)
def cost : Phase → Nat
  | .p0 => 168
  | .p1 => 186
  | .p2 => 174
  | .p3 => 208
  | .p4 => 278
def outer (n : Nat) (p : Phase) : Z0 := A [] (H++rep P (n+1)++tail p)

theorem start (R : List Bool) :
    run0 parent 32 (A [] (H++I++U++R)) = some (A G (U++R)) := by rfl

theorem forward (L R : List Bool) :
    run0 parent 75 (A L (U++X++R)) = some (A (Q++L) (U++R)) := by rfl

theorem backward (L R : List Bool) :
    run0 parent 101 (A (K++Qt++L) (V++R)) = some (A (K++L) (V++Y++R)) := by rfl

theorem bridgeRun (p : Phase) (L : List Bool) :
    run0 parent (cost p) (A (K++L) (J++tail p)) =
      some (A (K++L) (V++b++mid p)) := by cases p <;> rfl


def Jt : List Bool := [true,false,false,true,true,true,false,false,true,false,false,true,false,false,true,true,true,false]
def Qbody : List Bool := [true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true]

theorem finishRun (R : List Bool) :
    run0 parent 37 (A G (V++R)) =
      some ⟨0,[],(H++a).tail++R⟩ := by rfl

theorem finish (R : List Bool) :
    Live parent (A G (V++R)) (A [] (H++a++R)) := by
  exact ⟨37,_,by omega,finishRun R,⟨rfl,stack_blank 1,stack_refl _⟩⟩

theorem entry : run0 parent 488 ⟨0,[],[]⟩ =
    some ⟨0,[],(H++P++tail .p0).tail⟩ := by rfl

theorem rotateKeep (a b : List Bool) (n : Nat) (R : List Bool) :
    rep (a++b) n++a++R = a++rep (b++a) n++R := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,List.append_assoc] at *; rw [ih]

theorem forwardRep (n : Nat) (L R : List Bool) :
    run0 parent (75*n) (A L (U++rep X n++R)) =
      some (A (rep Q n++L) (U++R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := forward L (rep X n++R)
    have h2 := ih (Q++L)
    have hh := join0 h1 h2
    rw [show 75+75*n=75*(n+1) by omega] at hh
    simpa only [rep,List.append_assoc,← List.append_assoc (rep Q n) Q L,rep_snoc Q n] using hh

theorem backwardRep (n : Nat) (L R : List Bool) :
    run0 parent (101*n) (A (K++rep Qt n++L) (V++R)) =
      some (A (K++L) (V++rep Y n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := backward (rep Qt n++L) R
    have h2 := ih (Y++R)
    have hh := join0 h1 h2
    rw [show 101+101*n=101*(n+1) by omega] at hh
    simpa only [rep,List.append_assoc,← List.append_assoc (rep Y n) Y R,rep_snoc Y n] using hh

theorem rightForm (n : Nat) (p : Phase) :
    H++rep P (n+1)++tail p = H++I++U++rep X n++Jt++tail p := by
  have h1 := rotateBlocks I J n (tail p)
  change I++rep (J++I) n++J++tail p = rep P (n+1)++tail p at h1
  have h2 := rotateKeep U (Jt++I) n (Jt++tail p)
  change rep (J++I) n++U++(Jt++tail p) =
    U++rep X n++(Jt++tail p) at h2
  have h3 : J = U++Jt := rfl
  calc
    _ = H++(rep P (n+1)++tail p) := by simp only [List.append_assoc]
    _ = H++(I++rep (J++I) n++J++tail p) := by rw [h1]
    _ = H++I++(rep (J++I) n++U++(Jt++tail p)) := by
      simp only [h3,List.append_assoc]
    _ = _ := by rw [h2]; simp only [List.append_assoc]

theorem leftForm (n : Nat) : rep Q n++G = K++rep Qt n++Gt := by
  have h := rotateKeep K Qbody n Gt
  change rep Q n++K++Gt = K++rep Qt n++Gt at h
  simpa only [List.append_assoc,show K++Gt=G from rfl] using h


theorem outputForm (n : Nat) (p : Phase) :
    H++a++rep Y n++b++mid p = H++rep P (n+delta p+1)++tail (next p) := by
  have h := rotateBlocks a b n (mid p)
  change a++rep Y n++b++mid p = rep P (n+1)++mid p at h
  calc
    _ = H++(a++rep Y n++b++mid p) := by simp only [List.append_assoc]
    _ = H++(rep P (n+1)++mid p) := by rw [h]
    _ = _ := by
      cases p <;> try rfl
      simp only [mid,next,delta]
      rw [← List.append_assoc (rep P (n+1)) P (tail .p0), rep_snoc P (n+1)]
      simp only [List.append_assoc]
      rfl

theorem step (n : Nat) (p : Phase) : Live parent (outer n p) (outer (n+delta p) (next p)) := by
  have h1 := start (rep X n++Jt++tail p)
  have h1' : run0 parent 32 (outer n p) = some (A G (U++rep X n++(Jt++tail p))) := by
    unfold outer
    rw [rightForm]
    simpa only [List.append_assoc] using h1
  have h2 := forwardRep n G (Jt++tail p)
  rw [leftForm] at h2
  have h3 := bridgeRun p (rep Qt n++Gt)
  have h4 := backwardRep n Gt (b++mid p)
  have h5 := finish (rep Y n++b++mid p)
  have h5' : Live parent (A (K++Gt) (V++rep Y n++(b++mid p))) (outer (n+delta p) (next p)) := by
    unfold outer
    rw [← outputForm]
    simpa only [List.append_assoc,show K++Gt=G from rfl] using h5
  simp only [List.append_assoc,show J=U++Jt from rfl] at h1' h2 h3 h4 h5'
  exact live_prefix _ (join0 (join0 (join0 h1' h2) h3) h4) h5'

def Inv (z : Z0) : Prop := ∃ n p, ZEq z (outer n p)
theorem entryInv : Inv ⟨0,[],(H++P++tail .p0).tail⟩ := by
  exact ⟨0,.p0,⟨rfl,stack_blank 1,stack_refl _⟩⟩
theorem progress (z : Z0) (h : Inv z) : ∃ k z', 0<k ∧ run0 parent k z=some z' ∧ Inv z' := by
  obtain ⟨n,p,he⟩ := h
  obtain ⟨k,z',hk,hr,hz⟩ := live_source _ (step n p) (z_symm he)
  exact ⟨k,z',hk,hr,n+delta p,next p,hz⟩
theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=
  BB6.Agent10F02Correlated.never_of_section parent Inv 488 _ entry entryInv progress m hm
theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)
#print axioms step
#print axioms cover
end BB6.Agent10F15PhaseGrowth
