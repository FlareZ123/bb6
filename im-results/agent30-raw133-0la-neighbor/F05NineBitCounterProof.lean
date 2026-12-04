import F05TernaryGrowthProof
namespace BB6.Agent10F05NineBit
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth BB6.TernaryGrowth
set_option maxHeartbeats 0

def p14 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,0⟩, some ⟨false,true,3⟩, some ⟨false,true,5⟩, some ⟨true,false,4⟩, some ⟨false,true,4⟩, some ⟨false,false,0⟩, none, some ⟨true,false,0⟩, some ⟨false,false,5⟩])

/-- Exact right scan and return, leaving an arbitrary unvisited left tail. -/
def Scan (R S : List Bool) : Prop :=
  ∀ L, Live p14 ⟨0,false::L,R⟩ ⟨5,L,false::S⟩

theorem s000 (R : List Bool) : Scan ([false,false,false]++R) ([false,false,true]++R) := by
  intro L
  have h : run0 p14 7 ⟨0,false::L,[false,false,false]++R⟩ =
      some ⟨5,L,false::([false,false,true]++R)⟩ := rfl
  exact live_exact p14 (by omega) h

theorem s0101 (R : List Bool) : Scan ([false,true,false,true]++R) ([false,false,true,false]++R) := by
  intro L
  have h : run0 p14 11 ⟨0,false::L,[false,true,false,true]++R⟩ =
      some ⟨5,L,false::([false,false,true,false]++R)⟩ := rfl
  exact live_exact p14 (by omega) h

theorem s011 (R : List Bool) : Scan ([false,true,true]++R) ([false,true,false]++R) := by
  intro L
  have h : run0 p14 7 ⟨0,false::L,[false,true,true]++R⟩ =
      some ⟨5,L,false::([false,true,false]++R)⟩ := rfl
  exact live_exact p14 (by omega) h

theorem s11 (R : List Bool) : Scan ([true,true]++R) ([true,false]++R) := by
  intro L
  have h : run0 p14 5 ⟨0,false::L,[true,true]++R⟩ =
      some ⟨5,L,false::([true,false]++R)⟩ := rfl
  exact live_exact p14 (by omega) h

theorem c001 (R S : List Bool) (h : Scan (false::R) S) :
    Scan ([false,false,true,false]++R) ([false,true,false]++S) := by
  intro L
  have f : run0 p14 5 ⟨0,false::L,[false,false,true,false]++R⟩ =
      some ⟨0,false::false::true::true::L,false::R⟩ := rfl
  have g : run0 p14 3 ⟨5,false::true::true::L,false::S⟩ =
      some ⟨5,L,false::([false,true,false]++S)⟩ := rfl
  exact live_prefix p14 f (live_trans p14 (h _) (live_exact p14 (by omega) g))

theorem c0100 (R S : List Bool) (h : Scan R S) :
    Scan ([false,true,false,false]++R) ([false,false,true,false]++S) := by
  intro L
  have f : run0 p14 6 ⟨0,false::L,[false,true,false,false]++R⟩ =
      some ⟨0,false::false::true::true::true::L,R⟩ := rfl
  have g : run0 p14 4 ⟨5,false::true::true::true::L,false::S⟩ =
      some ⟨5,L,false::([false,false,true,false]++S)⟩ := rfl
  exact live_prefix p14 f (live_trans p14 (h _) (live_exact p14 (by omega) g))

theorem c10 (R S : List Bool) (h : Scan R S) :
    Scan ([true,false]++R) ([true,false]++S) := by
  intro L
  have f : run0 p14 2 ⟨0,false::L,[true,false]++R⟩ =
      some ⟨0,false::false::true::L,R⟩ := rfl
  have g : run0 p14 2 ⟨5,false::true::L,false::S⟩ =
      some ⟨5,L,false::([true,false]++S)⟩ := rfl
  exact live_prefix p14 f (live_trans p14 (h _) (live_exact p14 (by omega) g))

def a : List Bool := [false,false,true,false,false,false,true,false,false,false,true]
def b : List Bool := [false,true,false,false,false,true,true,false,false,false,true]
def c : List Bool := [false,false,true,false,false,true,false,false,false,false,true]
def d : List Bool := [false,true,false,false,true,false,false,false,true,false,true]
def p : List Bool := [false,false,true,false,true,false,false,true,false]
def q : List Bool := [false,true,false,false,false,true,false,true,false]
def w0 : List Bool := [false,false,false,true,false,true,false,false,true]
def w1 : List Bool := [false,false,false,true,true,false,false,false,true]
def w2 : List Bool := [false,false,true,false,false,false,true,false,true]
def tag : List Bool := [false,true]

theorem a_b (R : List Bool) : Scan (a++R) (b++R) :=
  (c001 ([false,false,true,false,false,false,true] ++ R) ([false,false,true,true,false,false,false,true] ++ R) (s000 ([true,false,false,false,true] ++ R)))

theorem b_c (R : List Bool) : Scan (b++R) (c++R) :=
  (c0100 ([false,true,true,false,false,false,true] ++ R) ([false,true,false,false,false,false,true] ++ R) (s011 ([false,false,false,true] ++ R)))

theorem c_d (R : List Bool) : Scan (c++R) (d++R) :=
  (c001 ([false,true,false,false,false,false,true] ++ R) ([false,true,false,false,false,true,false,true] ++ R) (c001 ([false,false,false,true] ++ R) ([false,false,true,false,true] ++ R) (s000 ([false,true] ++ R))))

theorem d_p (R S : List Bool) (h : Scan (tag++R) S) : Scan (d++R) (p++S) :=
  (c0100 ([true,false,false,false,true,false,true] ++ R) ([true,false,false,true,false] ++ S) (c10 ([false,false,true,false,true] ++ R) ([false,true,false] ++ S) (c001 ([true] ++ R) S h)))

theorem p_q (R S : List Bool) (h : Scan R S) : Scan (p++R) (q++S) :=
  (c001 ([true,false,false,true,false] ++ R) ([false,false,true,false,true,false] ++ S) (c0100 ([true,false] ++ R) ([true,false] ++ S) (c10 R S h)))

theorem q_a (R : List Bool) : Scan (q++(tag++R)) (a++R) :=
  (c0100 ([false,true,false,true,false,false,true] ++ R) ([false,false,true,false,false,false,true] ++ R) (s0101 ([false,false,true] ++ R)))

inductive End where
  | blank | e1 | e2 | e3
  deriving DecidableEq, Repr

def endWord : End → List Bool
  | .blank => []
  | .e1 => [false,false,false,true,true]
  | .e2 => [false,false,true,false,false,false,true]
  | .e3 => [false,false,false,true]

def digitWord : Digit → List Bool
  | .d0 => w0
  | .d1 => w1
  | .d2 => w2

def tailWord : List Digit → End → List Bool
  | [], e => endWord e
  | x::xs, e => digitWord x ++ tailWord xs e

theorem base_blank : ∃ ds' e' V, Scan (tag++tailWord [] .blank) V ∧ Scan V (tag++tailWord ds' e') := by
  refine ⟨[],.e1,[false,false,true,false,false,false,true],?_,?_⟩
  · intro L
    have h : run0 p14 17 ⟨0,false::L,[false,true]⟩ =
      some ⟨5,L,false::[false,false,true,false,false,false,true]⟩ := rfl
    exact live_exact p14 (by omega) h
  · intro L
    have h : run0 p14 15 ⟨0,false::L,[false,false,true,false,false,false,true]⟩ =
      some ⟨5,L,false::[false,true,false,false,false,true,true]⟩ := rfl
    exact live_exact p14 (by omega) h

theorem base_e1 : ∃ ds' e' V, Scan (tag++tailWord [] .e1) V ∧ Scan V (tag++tailWord ds' e') := by
  refine ⟨[],.e2,[false,false,true,false,false,true,false],?_,?_⟩
  · intro L
    have h : run0 p14 17 ⟨0,false::L,[false,true,false,false,false,true,true]⟩ =
      some ⟨5,L,false::[false,false,true,false,false,true,false]⟩ := rfl
    exact live_exact p14 (by omega) h
  · intro L
    have h : run0 p14 23 ⟨0,false::L,[false,false,true,false,false,true,false]⟩ =
      some ⟨5,L,false::[false,true,false,false,true,false,false,false,true]⟩ := rfl
    exact live_exact p14 (by omega) h

theorem base_e2 : ∃ ds' e' V, Scan (tag++tailWord [] .e2) V ∧ Scan V (tag++tailWord ds' e') := by
  refine ⟨[.d0],.e3,[false,false,true,false,true,false,false,true,false,false,false,true],?_,?_⟩
  · intro L
    have h : run0 p14 29 ⟨0,false::L,[false,true,false,false,true,false,false,false,true]⟩ =
      some ⟨5,L,false::[false,false,true,false,true,false,false,true,false,false,false,true]⟩ := rfl
    exact live_exact p14 (by omega) h
  · intro L
    have h : run0 p14 37 ⟨0,false::L,[false,false,true,false,true,false,false,true,false,false,false,true]⟩ =
      some ⟨5,L,false::[false,true,false,false,false,true,false,true,false,false,true,false,false,false,true]⟩ := rfl
    exact live_exact p14 (by omega) h

theorem base_e3 : ∃ ds' e' V, Scan (tag++tailWord [] .e3) V ∧ Scan V (tag++tailWord ds' e') := by
  refine ⟨[.d1],.blank,[false,false,true,false,false,false,true,false,false,false,true],?_,?_⟩
  · intro L
    have h : run0 p14 27 ⟨0,false::L,[false,true,false,false,false,true]⟩ =
      some ⟨5,L,false::[false,false,true,false,false,false,true,false,false,false,true]⟩ := rfl
    exact live_exact p14 (by omega) h
  · intro L
    have h : run0 p14 15 ⟨0,false::L,[false,false,true,false,false,false,true,false,false,false,true]⟩ =
      some ⟨5,L,false::[false,true,false,false,false,true,true,false,false,false,true]⟩ := rfl
    exact live_exact p14 (by omega) h

/-- Two scans implement a ternary carry on nine-bit digits, with
four explicit blank-end phases.  No finite bound on the number of digits. -/
theorem twoPass (ds : List Digit) (e : End) :
    ∃ ds' e' V, Scan (tag++tailWord ds e) V ∧ Scan V (tag++tailWord ds' e') := by
  induction ds with
  | nil =>
    cases e
    · exact base_blank
    · exact base_e1
    · exact base_e2
    · exact base_e3
  | cons x xs ih =>
    cases x with
    | d0 =>
      exact ⟨.d1::xs,e,a++tailWord xs e,q_a (tailWord xs e),a_b (tailWord xs e)⟩
    | d1 =>
      exact ⟨.d2::xs,e,c++tailWord xs e,b_c (tailWord xs e),c_d (tailWord xs e)⟩
    | d2 =>
      obtain ⟨ys,e',V,h,g⟩ := ih
      exact ⟨.d0::ys,e',p++V,d_p (tailWord xs e) V h,p_q V (tag++tailWord ys e') g⟩

theorem advance (n : Nat) (R S : List Bool) (h : Scan R S) :
    Live p14 ⟨0,false::rep P2 n,R⟩ ⟨0,false::rep P2 (n+1),S⟩ :=
  live_trans p14 (h _)
    (returnWord p14 P2 [true] 2 1 2 (by omega) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) n S)

theorem six (n : Nat) (ds : List Digit) (e : End) :
    ∃ ys e', Live p14 ⟨0,false::rep P2 n,a++tailWord ds e⟩
      ⟨0,false::rep P2 (n+6),a++tailWord ys e'⟩ := by
  obtain ⟨ys,e',V,h,g⟩ := twoPass ds e
  let R := tailWord ds e
  let S := tailWord ys e'
  have h1 := advance n _ _ (a_b R)
  have h2 := advance (n+1) _ _ (b_c R)
  have h3 := advance (n+2) _ _ (c_d R)
  have h4 := advance (n+3) _ _ (d_p R V h)
  have h5 := advance (n+4) _ _ (p_q V (tag++S) g)
  have h6 := advance (n+5) _ _ (q_a S)
  exact ⟨ys,e',live_trans p14 h1 (live_trans p14 h2 (live_trans p14 h3
    (live_trans p14 h4 (live_trans p14 h5 h6))))⟩

def Inv (z : Z0) : Prop :=
  ∃ (n : Nat) (ds : List Digit) (e : End),
    ZEq z ⟨0,false::rep P2 n,a++tailWord ds e⟩

theorem entry : run0 p14 70 ⟨0,[],[]⟩ =
    some ⟨0,false::rep P2 3,a⟩ := by decide +kernel

theorem p14_cover (B : Nat) : Cover (WeightedBound B) p14 := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section p14 Inv 70 _ entry _ _ m hm
  · exact ⟨3,[],.blank,z_refl _⟩
  · intro z hz
    obtain ⟨n,ds,e,he⟩ := hz
    obtain ⟨ys,e',h⟩ := six n ds e
    obtain ⟨t,z',ht,hr,hz'⟩ := live_source p14 h (z_symm he)
    exact ⟨t,z',ht,hr,n+6,ys,e',hz'⟩

#print axioms twoPass
#print axioms six
#print axioms p14_cover
end BB6.Agent10F05NineBit
