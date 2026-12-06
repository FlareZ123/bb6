import BinaryGrowthCore
import F02CorrelatedProof
namespace BB6.Agent10F22Ternary
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def p25 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, some ⟨false,true,0⟩, some ⟨true,true,4⟩])
def p28 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,5⟩, some ⟨false,true,0⟩, some ⟨true,true,4⟩])
def p30 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨true,false,2⟩, some ⟨false,true,0⟩, some ⟨true,true,4⟩])

def encode : List Digit → List Bool
  | [] => [false,false,false]
  | .d0::ds => false::false::false::encode ds
  | .d1::ds => false::false::true::encode ds
  | .d2::ds => false::true::false::encode ds

structure Laws (p : PartialMachine) where
  zero : ∀ L R, run0 p 8 ⟨0,false::L,false::false::false::R⟩ = some ⟨0,true::L,false::false::true::R⟩
  oneCost : Nat
  onePositive : 0 < oneCost
  one : ∀ L R, run0 p oneCost ⟨0,false::L,false::false::true::R⟩ = some ⟨0,true::L,false::true::false::R⟩
  push : ∀ L R, run0 p 3 ⟨0,false::L,false::true::false::R⟩ = some ⟨0,false::true::true::true::L,R⟩
  pop : ∀ L R, run0 p 9 ⟨0,true::true::true::true::L,R⟩ = some ⟨0,true::L,false::false::false::R⟩
  exit : ∀ R, run0 p 2 ⟨0,[true,false],R⟩ = some ⟨0,[false,false],R⟩

def laws25 : Laws p25 := ⟨by intros; rfl,6,by decide,by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl⟩
def laws28 : Laws p28 := ⟨by intros; rfl,8,by decide,by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl⟩
def laws30 : Laws p30 := ⟨by intros; rfl,10,by decide,by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl⟩

theorem carry (p : PartialMachine) (h : Laws p) (ds : List Digit) (L : List Bool) :
    Live p ⟨0,false::L,encode ds⟩ ⟨0,true::L,encode (inc ds)⟩ := by
  induction ds generalizing L with
  | nil =>
    apply live_target p (live_exact p (by omega) (h.zero L []))
    exact ⟨rfl,stack_refl _,stack_pad [false,false,true] 3⟩
  | cons d ds ih =>
    cases d with
    | d0 => exact live_exact p (by omega) (h.zero L (encode ds))
    | d1 => exact live_exact p h.onePositive (h.one L (encode ds))
    | d2 =>
      exact live_prefix p (h.push L (encode ds))
        (live_trans p (ih (true::true::true::L))
          (live_exact p (by omega) (h.pop L (encode (inc ds)))))

def Inv (z : Z0) : Prop :=
  ∃ ds : List Digit, ZEq z ⟨0,[false,false],encode ds⟩

theorem advance (p : PartialMachine) (h : Laws p) (ds : List Digit) :
    Live p ⟨0,[false,false],encode ds⟩ ⟨0,[false,false],encode (inc ds)⟩ :=
  live_trans p (carry p h ds [false])
    (live_exact p (by omega) (h.exit (encode (inc ds))))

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

theorem p25_cover (B : Nat) : Cover (WeightedBound B) p25 := cover_of_laws p25 laws25 B
#print axioms p25_cover
theorem p28_cover (B : Nat) : Cover (WeightedBound B) p28 := cover_of_laws p28 laws28 B
#print axioms p28_cover
theorem p30_cover (B : Nat) : Cover (WeightedBound B) p30 := cover_of_laws p30 laws30 B
#print axioms p30_cover
end BB6.Agent10F22Ternary
