import F22TwoBitCounterProof
namespace BB6.Agent10F22Shifted
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
open BB6.Agent10F22TwoBit (encode)
set_option maxHeartbeats 0
def p33 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,false,3⟩, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, none, some ⟨false,true,0⟩, some ⟨true,true,4⟩])
def p36 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,1⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,5⟩, some ⟨false,true,1⟩, some ⟨true,true,4⟩])
def p46 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,false,3⟩, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, none, some ⟨false,true,1⟩, some ⟨true,true,4⟩])
def laws33 : BB6.Agent10F22TwoBit.Laws p33 := ⟨by intros; rfl,by intros; rfl,9,by decide,by intros; rfl,4,by intros; rfl,by intros; rfl,by intros; rfl⟩
theorem p33_cover (B : Nat) : Cover (WeightedBound B) p33 :=
  BB6.Agent10F22TwoBit.cover_of_laws p33 laws33 B
structure Laws (p : PartialMachine) where
  entry : run0 p 10 ⟨0,[],[]⟩ = some ⟨1,[false,false],[false,false,true]⟩
  zero : ∀ L R, run0 p 5 ⟨1,false::L,false::false::R⟩ = some ⟨5,L,false::false::true::R⟩
  oneCost : Nat
  onePositive : 0 < oneCost
  one : ∀ L R, run0 p oneCost ⟨1,false::L,false::true::R⟩ = some ⟨5,L,false::true::false::R⟩
  pushCost : Nat
  push : ∀ L R, run0 p pushCost ⟨1,false::L,true::false::R⟩ = some ⟨1,false::true::true::L,R⟩
  pop : ∀ L R, run0 p 6 ⟨5,true::true::L,false::R⟩ = some ⟨5,L,false::false::false::R⟩
  exit : ∀ R, run0 p 1 ⟨5,[false],false::R⟩ = some ⟨1,[false,false],R⟩
def laws36 : Laws p36 := ⟨rfl,by intros; rfl,5,by decide,by intros; rfl,2,by intros; rfl,by intros; rfl,by intros; rfl⟩
def laws46 : Laws p46 := ⟨rfl,by intros; rfl,7,by decide,by intros; rfl,4,by intros; rfl,by intros; rfl,by intros; rfl⟩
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
        (live_trans p (ih (true::true::L))
          (live_exact p (by omega) (h.pop L (encode (inc ds)))))
def Inv (z : Z0) : Prop :=
  ∃ ds : List Digit, ZEq z ⟨1,[false,false],encode ds⟩
theorem advance (p : PartialMachine) (h : Laws p) (ds : List Digit) :
    Live p ⟨1,[false,false],encode ds⟩ ⟨1,[false,false],encode (inc ds)⟩ :=
  live_trans p (carry p h ds [false]) (live_exact p (by omega) (h.exit (encode (inc ds))))
theorem cover_of_laws (p : PartialMachine) (h : Laws p) (B : Nat) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section p Inv 10 ⟨1,[false,false],[false,false,true]⟩ h.entry _ _ m hm
  · exact ⟨[.d0,.d2],rfl,stack_refl _,stack_pad [false,false,true] 3⟩
  · intro z hz
    obtain ⟨ds,he⟩ := hz
    obtain ⟨t,z',ht,hr,hz'⟩ := live_source p (advance p h ds) (z_symm he)
    exact ⟨t,z',ht,hr,inc ds,hz'⟩
theorem p36_cover (B : Nat) : Cover (WeightedBound B) p36 := cover_of_laws p36 laws36 B
theorem p46_cover (B : Nat) : Cover (WeightedBound B) p46 := cover_of_laws p46 laws46 B
#print axioms p33_cover
#print axioms p36_cover
#print axioms p46_cover
end BB6.Agent10F22Shifted
