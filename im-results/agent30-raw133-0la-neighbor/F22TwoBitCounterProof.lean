import BinaryGrowthCore
import F02CorrelatedProof

namespace BB6.Agent10F22TwoBit
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def p26 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,1⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, some ⟨false,true,0⟩, some ⟨true,true,4⟩])
def p27 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,5⟩, some ⟨false,true,0⟩, some ⟨true,true,4⟩])
def p29 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,1⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,5⟩, some ⟨false,true,0⟩, some ⟨true,true,4⟩])

/-- Little-endian ternary digits, with one shared leading zero outside the encoding. -/
def encode : List Digit → List Bool
  | [] => [false,false]
  | .d0::ds => false::false::encode ds
  | .d1::ds => false::true::encode ds
  | .d2::ds => true::false::encode ds

/-- B carries to the right while A/F/E undo the work stack to the left.
The phase is essential: a carry need not visit A at its rightward boundary. -/
structure Laws (p : PartialMachine) where
  enter : ∀ R, run0 p 1 ⟨0,[false,false],false::R⟩ = some ⟨1,[false,true,false],R⟩
  zero : ∀ L R, run0 p 7 ⟨1,false::true::L,false::false::R⟩ =
    some ⟨0,true::L,false::false::true::R⟩
  oneCost : Nat
  onePositive : 0 < oneCost
  one : ∀ L R, run0 p oneCost ⟨1,false::true::L,false::true::R⟩ =
    some ⟨0,true::L,false::true::false::R⟩
  pushCost : Nat
  push : ∀ L R, run0 p pushCost ⟨1,false::true::L,true::false::R⟩ =
    some ⟨1,false::true::true::true::L,R⟩
  pop : ∀ L R, run0 p 6 ⟨0,true::true::true::L,false::R⟩ =
    some ⟨0,true::L,false::false::false::R⟩
  exit : ∀ R, run0 p 2 ⟨0,[true,false],R⟩ = some ⟨0,[false,false],R⟩

def laws26 : Laws p26 := ⟨by intros; rfl,by intros; rfl,5,by decide,by intros; rfl,2,by intros; rfl,by intros; rfl,by intros; rfl⟩
def laws27 : Laws p27 := ⟨by intros; rfl,by intros; rfl,7,by decide,by intros; rfl,4,by intros; rfl,by intros; rfl,by intros; rfl⟩
def laws29 : Laws p29 := ⟨by intros; rfl,by intros; rfl,7,by decide,by intros; rfl,2,by intros; rfl,by intros; rfl,by intros; rfl⟩

theorem carry (p : PartialMachine) (h : Laws p) (ds : List Digit) (L : List Bool) :
    Live p ⟨1,false::true::L,encode ds⟩ ⟨0,true::L,false::encode (inc ds)⟩ := by
  induction ds generalizing L with
  | nil =>
    apply live_target p (live_exact p (by omega) (h.zero L []))
    exact ⟨rfl,stack_refl _,stack_pad [false,false,true] 2⟩
  | cons d ds ih =>
    cases d with
    | d0 => exact live_exact p (by omega) (h.zero L (encode ds))
    | d1 => exact live_exact p h.onePositive (h.one L (encode ds))
    | d2 =>
      exact live_prefix p (h.push L (encode ds))
        (live_trans p (ih (true::true::L))
          (live_exact p (by omega) (h.pop L (encode (inc ds)))))

def Inv (z : Z0) : Prop :=
  ∃ ds : List Digit, ZEq z ⟨0,[false,false],false::encode ds⟩

theorem advance (p : PartialMachine) (h : Laws p) (ds : List Digit) :
    Live p ⟨0,[false,false],false::encode ds⟩ ⟨0,[false,false],false::encode (inc ds)⟩ :=
  live_prefix p (h.enter (encode ds))
    (live_trans p (carry p h ds [false])
      (live_exact p (by omega) (h.exit (false::encode (inc ds)))))

theorem cover_of_laws (p : PartialMachine) (h : Laws p) (B : Nat) :
    Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section p Inv 0 ⟨0,[],[]⟩ rfl _ _ m hm
  · exact ⟨[],rfl,stack_blank 2,stack_blank 3⟩
  · intro z hz
    obtain ⟨ds,he⟩ := hz
    obtain ⟨t,z',ht,hr,hz'⟩ := live_source p (advance p h ds) (z_symm he)
    exact ⟨t,z',ht,hr,inc ds,hz'⟩

theorem p26_cover (B : Nat) : Cover (WeightedBound B) p26 := cover_of_laws p26 laws26 B
#print axioms p26_cover
theorem p27_cover (B : Nat) : Cover (WeightedBound B) p27 := cover_of_laws p27 laws27 B
#print axioms p27_cover
theorem p29_cover (B : Nat) : Cover (WeightedBound B) p29 := cover_of_laws p29 laws29 B
#print axioms p29_cover
end BB6.Agent10F22TwoBit
