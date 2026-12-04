import BinaryGrowthCore
import F02CorrelatedProof

namespace BB6.Agent10F11Ternary
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def p0 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,5⟩, some ⟨false,false,0⟩, some ⟨false,true,5⟩])
def p1 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,false,3⟩, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, none, some ⟨false,false,0⟩, some ⟨false,true,5⟩])

def encode : List Digit → List Bool
  | [] => [false,false]
  | .d0::ds => false::false::encode ds
  | .d1::ds => false::true::encode ds
  | .d2::ds => true::false::encode ds

/-- B scans right over ternary 2 digits, leaving 01 work pairs;
F and A return left, clearing each work pair to 00. -/
structure Laws (p : PartialMachine) where
  enter : ∀ R, run0 p 1 ⟨0,[false],false::R⟩ = some ⟨1,[false,true],R⟩
  zero : ∀ L R, run0 p 5 ⟨1,false::L,false::false::R⟩ = some ⟨5,L,false::false::true::R⟩
  oneCost : Nat
  onePositive : 0 < oneCost
  one : ∀ L R, run0 p oneCost ⟨1,false::L,false::true::R⟩ = some ⟨5,L,false::true::false::R⟩
  push : ∀ L R, run0 p 2 ⟨1,false::L,true::false::R⟩ = some ⟨1,false::false::true::L,R⟩
  pop : ∀ L R, run0 p 2 ⟨5,false::true::L,false::R⟩ = some ⟨5,L,false::false::false::R⟩
  exit : ∀ R, run0 p 2 ⟨5,[true],false::R⟩ = some ⟨0,[false],false::R⟩

def laws0 : Laws p0 := ⟨by intros; rfl,by intros; rfl,5,by decide,by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl⟩
def laws1 : Laws p1 := ⟨by intros; rfl,by intros; rfl,7,by decide,by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl⟩

theorem carry (p : PartialMachine) (h : Laws p) (ds : List Digit) (L : List Bool) :
    Live p ⟨1,false::L,encode ds⟩ ⟨5,L,false::encode (inc ds)⟩ := by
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
        (live_trans p (ih (false::true::L))
          (live_exact p (by omega) (h.pop L (encode (inc ds)))))

def Inv (z : Z0) : Prop :=
  ∃ ds : List Digit, ZEq z ⟨0,[false],false::encode ds⟩

theorem advance (p : PartialMachine) (h : Laws p) (ds : List Digit) :
    Live p ⟨0,[false],false::encode ds⟩ ⟨0,[false],false::encode (inc ds)⟩ :=
  live_prefix p (h.enter (encode ds))
    (live_trans p (carry p h ds [true])
      (live_exact p (by omega) (h.exit (encode (inc ds)))))

theorem cover_of_laws (p : PartialMachine) (h : Laws p) (B : Nat) :
    Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section p Inv 0 ⟨0,[],[]⟩ rfl _ _ m hm
  · exact ⟨[],rfl,stack_blank 1,stack_blank 3⟩
  · intro z hz
    obtain ⟨ds,he⟩ := hz
    obtain ⟨t,z',ht,hr,hz'⟩ := live_source p (advance p h ds) (z_symm he)
    exact ⟨t,z',ht,hr,inc ds,hz'⟩

theorem p0_cover (B : Nat) : Cover (WeightedBound B) p0 := cover_of_laws p0 laws0 B
theorem p1_cover (B : Nat) : Cover (WeightedBound B) p1 := cover_of_laws p1 laws1 B
#print axioms p0_cover
#print axioms p1_cover
end BB6.Agent10F11Ternary
