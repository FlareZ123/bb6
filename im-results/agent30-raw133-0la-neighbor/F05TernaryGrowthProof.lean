import TernaryGrowthCore
import F05BinaryGrowthProof
namespace BB6.Agent10F05TG
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth BB6.TernaryGrowth
set_option maxHeartbeats 0

def Inv (wide : Bool) (z : Z0) : Prop :=
  ∃ (n : Nat) (ds : List Digit), ZEq z ⟨0,false::rep P2 n,code wide ds⟩

theorem cover_of_advance (p : PartialMachine) (wide : Bool)
    (h : ∀ n ds, Live p ⟨0,false::rep P2 n,code wide ds⟩
      ⟨0,false::rep P2 (n+1),code wide (inc ds)⟩)
    (B : Nat) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section p (Inv wide) 0 ⟨0,[],[]⟩ rfl _ _ m hm
  · exact ⟨0,[],rfl,stack_blank 1,stack_blank 3⟩
  · intro z hz
    obtain ⟨n,ds,he⟩ := hz
    obtain ⟨t,z',ht,hr,hz'⟩ := live_source p (h n ds) (z_symm he)
    exact ⟨t,z',ht,hr,n+1,inc ds,hz'⟩

def p13 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,0⟩, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨false,false,5⟩, some ⟨false,false,0⟩, none, some ⟨true,false,0⟩, some ⟨false,false,5⟩])

theorem laws13 : LawsT p13 false := by
  constructor
  · intro k L R
    have h : run0 p13 6 (tsrc k L (false::false::false::R)) =
      some ⟨5,true::(ones k++L),false::false::true::R⟩ := rfl
    exact live_exact p13 (by omega) (join0 h (clearPrefix p13 rfl k L (false::false::true::R)))
  · intro k L R
    have h : run0 p13 6 (tsrc k L (pack false .d1 (false::R))) =
      some ⟨5,true::(ones k++L),pack false .d2 (false::R)⟩ := rfl
    exact live_exact p13 (by omega) (join0 h (clearPrefix p13 rfl k L (pack false .d2 (false::R))))
  · intro k L R z g
    have h : run0 p13 4 (tsrc k L (pack false .d2 (false::R))) =
      some (tsrc (k+width false) L (false::R)) := rfl
    exact live_prefix p13 h g

theorem advance13 (n : Nat) (ds : List Digit) :
    Live p13 ⟨0,false::rep P2 n,code false ds⟩
      ⟨0,false::rep P2 (n+1),code false (inc ds)⟩ := by
  exact live_trans p13 (incrementT p13 false laws13 ds 0 (rep P2 n))
    (returnWord p13 P2 [true] 2 1 2 (by omega) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) n (code false (inc ds)))

theorem p13_cover (B : Nat) : Cover (WeightedBound B) p13 := cover_of_advance p13 false advance13 B
#print axioms p13_cover

def p17 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,0⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨true,true,4⟩, some ⟨false,false,0⟩, none, some ⟨true,false,0⟩, some ⟨false,false,5⟩])

theorem laws17 : LawsT p17 true := by
  constructor
  · intro k L R
    have h : run0 p17 6 (tsrc k L (false::false::false::R)) =
      some ⟨5,true::(ones k++L),false::false::true::R⟩ := rfl
    exact live_exact p17 (by omega) (join0 h (clearPrefix p17 rfl k L (false::false::true::R)))
  · intro k L R
    have h : run0 p17 8 (tsrc k L (pack true .d1 (false::R))) =
      some ⟨5,true::(ones k++L),pack true .d2 (false::R)⟩ := rfl
    exact live_exact p17 (by omega) (join0 h (clearPrefix p17 rfl k L (pack true .d2 (false::R))))
  · intro k L R z g
    have h : run0 p17 3 (tsrc k L (pack true .d2 (false::R))) =
      some (tsrc (k+width true) L (false::R)) := rfl
    exact live_prefix p17 h g

theorem advance17 (n : Nat) (ds : List Digit) :
    Live p17 ⟨0,false::rep P2 n,code true ds⟩
      ⟨0,false::rep P2 (n+1),code true (inc ds)⟩ := by
  exact live_trans p17 (incrementT p17 true laws17 ds 0 (rep P2 n))
    (returnWord p17 P2 [true] 2 1 2 (by omega) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) n (code true (inc ds)))

theorem p17_cover (B : Nat) : Cover (WeightedBound B) p17 := cover_of_advance p17 true advance17 B
#print axioms p17_cover

theorem p11_cover (B : Nat) : Cover (WeightedBound B) BB6.Agent10F05Binary.p11 := BB6.Agent10F05Binary.p11_cover B
#print axioms p11_cover

theorem p12_cover (B : Nat) : Cover (WeightedBound B) BB6.Agent10F05Binary.p12 := BB6.Agent10F05Binary.p12_cover B
#print axioms p12_cover

theorem p16_cover (B : Nat) : Cover (WeightedBound B) BB6.Agent10F05Binary.p16 := BB6.Agent10F05Binary.p16_cover B
#print axioms p16_cover

theorem p19_cover (B : Nat) : Cover (WeightedBound B) BB6.Agent10F05Binary.p19 := BB6.Agent10F05Binary.p19_cover B
#print axioms p19_cover

theorem p20_cover (B : Nat) : Cover (WeightedBound B) BB6.Agent10F05Binary.p20 := BB6.Agent10F05Binary.p20_cover B
#print axioms p20_cover

end BB6.Agent10F05TG
