import TernaryCounterCore
import F02CorrelatedProof
namespace BB6.Agent10F05Ternary
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter
set_option maxHeartbeats 0

theorem dst_succ (k : Nat) (R : List Bool) : dst (k+1) R = dst k (false::R) := by
  change (⟨0,[false],false::(zeros k++R)⟩ : Z0) = ⟨0,[false],zeros k++false::R⟩
  rw [zeros_snoc]

def Inv (wide : Bool) (z : Z0) : Prop :=
  ∃ ds, ZEq z (src 0 (code wide ds))

theorem never_of_laws (p : PartialMachine) (wide : Bool) (h : Laws p wide)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply BB6.Agent10F02Correlated.never_of_section p (Inv wide) 0 ⟨0,[],[]⟩ rfl _ _ m hm
  · exact ⟨[],rfl,stack_blank 1,stack_blank 3⟩
  · intro z hz
    obtain ⟨ds,he⟩ := hz
    obtain ⟨k,w,hk,hw,ht⟩ := increment p wide h ds 0
    obtain ⟨w',hw',hww'⟩ := run_congr p k (z_symm he) hw
    exact ⟨k,w',hk,hw',inc ds,z_trans (z_symm hww') ht⟩

theorem cover_of_laws (p : PartialMachine) (wide : Bool) (h : Laws p wide)
    (B : Nat) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never_of_laws p wide h m hm)

def p02 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, some ⟨false,true,0⟩, some ⟨false,false,5⟩])

theorem laws02 : Laws p02 true := by
  constructor
  · intro k R
    have h : run0 p02 5 (src k (false::false::false::R)) =
      some ⟨0,true::true::ones k,false::true::R⟩ := rfl
    have g := clearA p02 rfl rfl rfl (k+1) (false::true::R)
    rw [dst_succ] at g
    exact live_prefix p02 h g
  · intro k R
    have h : run0 p02 6 (src k (false::false::true::R)) =
      some ⟨0,true::ones k,false::true::false::R⟩ := rfl
    exact live_prefix p02 h (clearA p02 rfl rfl rfl k (false::true::false::R))
  · intro k R z g
    have h : run0 p02 3 (src k (pack true .d2 (false::R))) =
      some (src (k+3) (false::R)) := rfl
    exact live_prefix p02 h g

theorem c02 (B : Nat) : Cover (WeightedBound B) p02 := cover_of_laws p02 true laws02 B
#print axioms c02

def p03 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,1⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, some ⟨false,true,0⟩, some ⟨false,false,5⟩])

theorem laws03 : Laws p03 false := by
  constructor
  · intro k R
    have h : run0 p03 5 (src k (false::false::false::R)) =
      some ⟨0,true::true::ones k,false::true::R⟩ := rfl
    have g := clearA p03 rfl rfl rfl (k+1) (false::true::R)
    rw [dst_succ] at g
    exact live_prefix p03 h g
  · intro k R
    have h : run0 p03 6 (src k (false::false::true::R)) =
      some ⟨0,true::ones k,false::true::false::R⟩ := rfl
    exact live_prefix p03 h (clearA p03 rfl rfl rfl k (false::true::false::R))
  · intro k R z g
    have h : run0 p03 3 (src k (pack false .d2 (false::R))) =
      run0 p03 1 (src (k+2) (false::R)) := rfl
    exact live_splice p03 (n:=2) h g

theorem c03 (B : Nat) : Cover (WeightedBound B) p03 := cover_of_laws p03 false laws03 B
#print axioms c03

def p04 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,5⟩, some ⟨false,true,0⟩, some ⟨false,false,5⟩])

theorem laws04 : Laws p04 false := by
  constructor
  · intro k R
    have h : run0 p04 5 (src k (false::false::false::R)) =
      some ⟨0,true::true::ones k,false::true::R⟩ := rfl
    have g := clearA p04 rfl rfl rfl (k+1) (false::true::R)
    rw [dst_succ] at g
    exact live_prefix p04 h g
  · intro k R
    have h : run0 p04 6 (src k (false::false::true::R)) =
      some ⟨5,true::ones k,false::true::false::R⟩ := rfl
    have g := finishF p04 rfl rfl (k+1) (true::false::R)
    rw [dst_succ] at g
    exact live_prefix p04 h g
  · intro k R z g
    have h : run0 p04 4 (src k (pack false .d2 (false::R))) =
      some (src (k+2) (false::R)) := rfl
    exact live_prefix p04 h g

theorem c04 (B : Nat) : Cover (WeightedBound B) p04 := cover_of_laws p04 false laws04 B
#print axioms c04

def p05 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,5⟩, some ⟨false,true,0⟩, some ⟨false,false,5⟩])

theorem laws05 : Laws p05 true := by
  constructor
  · intro k R
    have h : run0 p05 5 (src k (false::false::false::R)) =
      some ⟨0,true::true::ones k,false::true::R⟩ := rfl
    have g := clearA p05 rfl rfl rfl (k+1) (false::true::R)
    rw [dst_succ] at g
    exact live_prefix p05 h g
  · intro k R
    have h : run0 p05 6 (src k (false::false::true::R)) =
      some ⟨5,true::ones k,false::true::false::R⟩ := rfl
    have g := finishF p05 rfl rfl (k+1) (true::false::R)
    rw [dst_succ] at g
    exact live_prefix p05 h g
  · intro k R z g
    have h : run0 p05 3 (src k (pack true .d2 (false::R))) =
      some (src (k+3) (false::R)) := rfl
    exact live_prefix p05 h g

theorem c05 (B : Nat) : Cover (WeightedBound B) p05 := cover_of_laws p05 true laws05 B
#print axioms c05

def p06 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,1⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,5⟩, some ⟨false,true,0⟩, some ⟨false,false,5⟩])

theorem laws06 : Laws p06 false := by
  constructor
  · intro k R
    have h : run0 p06 5 (src k (false::false::false::R)) =
      some ⟨0,true::true::ones k,false::true::R⟩ := rfl
    have g := clearA p06 rfl rfl rfl (k+1) (false::true::R)
    rw [dst_succ] at g
    exact live_prefix p06 h g
  · intro k R
    have h : run0 p06 6 (src k (false::false::true::R)) =
      some ⟨5,true::ones k,false::true::false::R⟩ := rfl
    have g := finishF p06 rfl rfl (k+1) (true::false::R)
    rw [dst_succ] at g
    exact live_prefix p06 h g
  · intro k R z g
    have h : run0 p06 3 (src k (pack false .d2 (false::R))) =
      run0 p06 1 (src (k+2) (false::R)) := rfl
    exact live_splice p06 (n:=2) h g

theorem c06 (B : Nat) : Cover (WeightedBound B) p06 := cover_of_laws p06 false laws06 B
#print axioms c06

def p07 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨true,false,2⟩, some ⟨false,true,0⟩, some ⟨false,false,5⟩])

theorem laws07 : Laws p07 true := by
  constructor
  · intro k R
    have h : run0 p07 5 (src k (false::false::false::R)) =
      some ⟨0,true::true::ones k,false::true::R⟩ := rfl
    have g := clearA p07 rfl rfl rfl (k+1) (false::true::R)
    rw [dst_succ] at g
    exact live_prefix p07 h g
  · intro k R
    have h : run0 p07 7 (src k (false::false::true::R)) =
      some ⟨0,true::true::ones k,true::false::R⟩ := rfl
    have g := clearA p07 rfl rfl rfl (k+1) (true::false::R)
    rw [dst_succ] at g
    exact live_prefix p07 h g
  · intro k R z g
    have h : run0 p07 3 (src k (pack true .d2 (false::R))) =
      some (src (k+3) (false::R)) := rfl
    exact live_prefix p07 h g

theorem c07 (B : Nat) : Cover (WeightedBound B) p07 := cover_of_laws p07 true laws07 B
#print axioms c07

def p08 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,false,3⟩, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, none, some ⟨false,true,0⟩, some ⟨false,false,5⟩])

theorem laws08 : Laws p08 false := by
  constructor
  · intro k R
    have h : run0 p08 5 (src k (false::false::false::R)) =
      some ⟨0,true::true::ones k,false::true::R⟩ := rfl
    have g := clearA p08 rfl rfl rfl (k+1) (false::true::R)
    rw [dst_succ] at g
    exact live_prefix p08 h g
  · intro k R
    have h : run0 p08 7 (src k (false::false::true::R)) =
      some ⟨0,true::true::ones k,true::false::R⟩ := rfl
    have g := clearA p08 rfl rfl rfl (k+1) (true::false::R)
    rw [dst_succ] at g
    exact live_prefix p08 h g
  · intro k R z g
    have h : run0 p08 4 (src k (pack false .d2 (false::R))) =
      some (src (k+2) (false::R)) := rfl
    exact live_prefix p08 h g

theorem c08 (B : Nat) : Cover (WeightedBound B) p08 := cover_of_laws p08 false laws08 B
#print axioms c08

end BB6.Agent10F05Ternary
