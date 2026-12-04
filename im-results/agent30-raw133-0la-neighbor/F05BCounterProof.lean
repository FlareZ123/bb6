import TernaryBCounterCore
import F05TernaryProof
namespace BB6.Agent10F05B
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.TernaryBCounter
set_option maxHeartbeats 0

def p09 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,1⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,5⟩, some ⟨false,true,1⟩, some ⟨false,false,5⟩])
def p10 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,false,3⟩, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, none, some ⟨false,true,1⟩, some ⟨false,false,5⟩])

theorem laws09 : LawsB p09 := by
  constructor
  · intro k R
    have h : run0 p09 4 (srcB k (false::false::R)) =
      some ⟨0,true::ones k,false::true::R⟩ := rfl
    exact live_prefix p09 h (clearB p09 rfl rfl rfl k (false::true::R))
  · intro k R
    have h : run0 p09 5 (srcB k (false::true::R)) =
      some ⟨5,ones k,false::true::false::R⟩ := rfl
    exact live_prefix p09 h (finishB p09 rfl rfl k (true::false::R))
  · intro k R z g
    have h : run0 p09 2 (srcB k (true::false::R)) =
      some (srcB (k+2) R) := rfl
    exact live_prefix p09 h g

theorem laws10 : LawsB p10 := by
  constructor
  · intro k R
    have h : run0 p10 4 (srcB k (false::false::R)) =
      some ⟨0,true::ones k,false::true::R⟩ := rfl
    exact live_prefix p10 h (clearB p10 rfl rfl rfl k (false::true::R))
  · intro k R
    have h : run0 p10 6 (srcB k (false::true::R)) =
      some ⟨0,true::ones k,true::false::R⟩ := rfl
    exact live_prefix p10 h (clearB p10 rfl rfl rfl k (true::false::R))
  · intro k R z g
    have h : run0 p10 4 (srcB k (true::false::R)) =
      some (srcB (k+2) R) := rfl
    exact live_prefix p10 h g

theorem entry09 : run0 p09 8 ⟨0,[],[]⟩ = some ⟨1,[false,false],[false,false,true]⟩ := by rfl
theorem entry10 : run0 p10 8 ⟨0,[],[]⟩ = some ⟨1,[false,false],[false,false,true]⟩ := by rfl

def InvB (z : Z0) : Prop := ∃ ds, ZEq z (srcB 0 (codeB ds))

theorem entry_inv : InvB ⟨1,[false,false],[false,false,true]⟩ := by
  refine ⟨[.d0,.d2],rfl,stack_symm (stack_pad [false] 1),?_⟩
  change StackEq [false,false,true] [false,false,true,false,false,false]
  exact stack_pad [false,false,true] 3

theorem never_of_laws (p : PartialMachine) (h : LawsB p)
    (hentry : run0 p 8 ⟨0,[],[]⟩ = some ⟨1,[false,false],[false,false,true]⟩)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply BB6.Agent10F02Correlated.never_of_section p InvB 8 _ hentry entry_inv _ m hm
  intro z hz
  obtain ⟨ds,he⟩ := hz
  obtain ⟨k,w,hk,hw,ht⟩ := incrementB p h ds 0
  obtain ⟨w',hw',hww'⟩ := run_congr p k (z_symm he) hw
  exact ⟨k,w',hk,hw',inc ds,z_trans (z_symm hww') ht⟩

theorem p09_cover (B : Nat) : Cover (WeightedBound B) p09 := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never_of_laws p09 laws09 entry09 m hm)

theorem p10_cover (B : Nat) : Cover (WeightedBound B) p10 := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never_of_laws p10 laws10 entry10 m hm)

theorem p02_cover (B : Nat) : Cover (WeightedBound B) BB6.Agent10F05Ternary.p02 := BB6.Agent10F05Ternary.c02 B
#print axioms p02_cover

theorem p03_cover (B : Nat) : Cover (WeightedBound B) BB6.Agent10F05Ternary.p03 := BB6.Agent10F05Ternary.c03 B
#print axioms p03_cover

theorem p04_cover (B : Nat) : Cover (WeightedBound B) BB6.Agent10F05Ternary.p04 := BB6.Agent10F05Ternary.c04 B
#print axioms p04_cover

theorem p05_cover (B : Nat) : Cover (WeightedBound B) BB6.Agent10F05Ternary.p05 := BB6.Agent10F05Ternary.c05 B
#print axioms p05_cover

theorem p06_cover (B : Nat) : Cover (WeightedBound B) BB6.Agent10F05Ternary.p06 := BB6.Agent10F05Ternary.c06 B
#print axioms p06_cover

theorem p07_cover (B : Nat) : Cover (WeightedBound B) BB6.Agent10F05Ternary.p07 := BB6.Agent10F05Ternary.c07 B
#print axioms p07_cover

theorem p08_cover (B : Nat) : Cover (WeightedBound B) BB6.Agent10F05Ternary.p08 := BB6.Agent10F05Ternary.c08 B
#print axioms p08_cover
#print axioms p09_cover
#print axioms p10_cover
end BB6.Agent10F05B
