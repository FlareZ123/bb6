import BinaryGrowthCore
import F02CorrelatedProof

namespace BB6.Agent10F22FiveBit
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def p31 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,false,5⟩, some ⟨true,false,4⟩, some ⟨false,true,3⟩, some ⟨false,false,0⟩, some ⟨true,true,0⟩, some ⟨false,true,0⟩, some ⟨true,true,4⟩])
def p32 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨false,true,3⟩, some ⟨false,false,0⟩, none, some ⟨false,true,0⟩, some ⟨true,true,4⟩])
def p35 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨true,true,3⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, some ⟨false,true,0⟩, some ⟨true,true,4⟩])

/-- Little-endian binary digits with a zero-padded five-cell block per digit. -/
def encode : List Bool → List Bool
  | [] => [false,false,false,false,false]
  | b::bs => false::false::b::false::false::encode bs

def next : List Bool → List Bool
  | [] => [true]
  | false::bs => true::bs
  | true::bs => false::next bs

/-- All four local laws hold for arbitrary unvisited tails, not merely
for the blank orbit. A forward carry temporarily leaves five ones. -/
structure Laws (p : PartialMachine) where
  zero : ∀ L R, run0 p 8 ⟨0,false::L,false::false::false::false::false::R⟩ =
    some ⟨0,true::L,false::false::true::false::false::R⟩
  pushCost : Nat
  pushPositive : 0 < pushCost
  push : ∀ L R, run0 p pushCost ⟨0,false::L,false::false::true::false::false::R⟩ =
    some ⟨0,false::true::true::true::true::true::L,R⟩
  pop : ∀ L R, run0 p 15 ⟨0,true::true::true::true::true::true::L,R⟩ =
    some ⟨0,true::L,false::false::false::false::false::R⟩
  exit : ∀ R, run0 p 2 ⟨0,[true,false],R⟩ = some ⟨0,[false,false],R⟩

def laws31 : Laws p31 := ⟨by intros; rfl,11,by decide,by intros; rfl,by intros; rfl,by intros; rfl⟩
def laws32 : Laws p32 := ⟨by intros; rfl,9,by decide,by intros; rfl,by intros; rfl,by intros; rfl⟩
def laws35 : Laws p35 := ⟨by intros; rfl,9,by decide,by intros; rfl,by intros; rfl,by intros; rfl⟩

theorem carry (p : PartialMachine) (h : Laws p) (ds : List Bool) (L : List Bool) :
    Live p ⟨0,false::L,encode ds⟩ ⟨0,true::L,encode (next ds)⟩ := by
  induction ds generalizing L with
  | nil =>
    apply live_target p (live_exact p (by omega) (h.zero L []))
    exact ⟨rfl,stack_refl _,stack_pad [false,false,true,false,false] 5⟩
  | cons d ds ih =>
    cases d with
    | false => exact live_exact p (by omega) (h.zero L (encode ds))
    | true =>
      exact live_prefix p (h.push L (encode ds))
        (live_trans p (ih (true::true::true::true::true::L))
          (live_exact p (by omega) (h.pop L (encode (next ds)))))

def Inv (z : Z0) : Prop :=
  ∃ ds : List Bool, ZEq z ⟨0,[false,false],encode ds⟩

theorem advance (p : PartialMachine) (h : Laws p) (ds : List Bool) :
    Live p ⟨0,[false,false],encode ds⟩ ⟨0,[false,false],encode (next ds)⟩ :=
  live_trans p (carry p h ds [false])
    (live_exact p (by omega) (h.exit (encode (next ds))))

theorem cover_of_laws (p : PartialMachine) (h : Laws p) (B : Nat) :
    Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section p Inv 0 ⟨0,[],[]⟩ rfl _ _ m hm
  · exact ⟨[],rfl,stack_blank 2,stack_blank 5⟩
  · intro z hz
    obtain ⟨ds,he⟩ := hz
    obtain ⟨t,z',ht,hr,hz'⟩ := live_source p (advance p h ds) (z_symm he)
    exact ⟨t,z',ht,hr,next ds,hz'⟩

theorem p31_cover (B : Nat) : Cover (WeightedBound B) p31 := cover_of_laws p31 laws31 B
#print axioms p31_cover
theorem p32_cover (B : Nat) : Cover (WeightedBound B) p32 := cover_of_laws p32 laws32 B
#print axioms p32_cover
theorem p35_cover (B : Nat) : Cover (WeightedBound B) p35 := cover_of_laws p35 laws35 B
#print axioms p35_cover
end BB6.Agent10F22FiveBit
