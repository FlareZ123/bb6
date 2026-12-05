import BinaryGrowthCore
import F02CorrelatedProof

namespace BB6.Agent10F21Tokens
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def p : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,false,4⟩, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, none, some ⟨false,false,0⟩, some ⟨false,true,2⟩, some ⟨true,false,0⟩, some ⟨true,true,3⟩])

/-- Variable-length code: X=10, Y=01, Z=000. No numerical counter
interpretation is needed. A second scan uses a different bottom marker. -/
inductive Token | x | y | z
  deriving DecidableEq

def enc : List Token → List Bool
  | [] => []
  | .x::ds => true::false::enc ds
  | .y::ds => false::true::enc ds
  | .z::ds => false::false::false::enc ds

def work (first : Bool) : Nat → List Bool
  | 0 => if first then [true] else [false,false]
  | k+1 => false::true::work first k

inductive Phase
  | root (ds : List Token)
  | scan (first : Bool) (k : Nat) (ds : List Token)
  | pop (first : Bool) (k : Nat) (ds : List Token)

def cfg : Phase → Z0
  | .root ds => ⟨0,[false],enc ds⟩
  | .scan f k ds => ⟨1,(enc ds).headD false::work f k,(enc ds).tail⟩
  | .pop f k ds => ⟨0,true::work f k,enc ds⟩

/-- All 11 branches have positive exact primitive runs. The empty token
word is an infinite blank tail; in the scan phase it emits Y. -/
theorem advance (c : Phase) : ∃ d : Phase, Live p (cfg c) (cfg d) := by
  cases c with
  | root ds =>
    exact ⟨.scan true 0 ds, live_exact p (by decide : 0 < 1) rfl⟩
  | scan f k ds =>
    cases ds with
    | nil =>
      exact ⟨.pop f k [.y], live_exact p (by decide : 0 < 4) rfl⟩
    | cons a ds =>
      cases a with
      | y =>
        exact ⟨.scan f (k+1) ds, live_exact p (by decide : 0 < 2) rfl⟩
      | z =>
        exact ⟨.pop f k (.y::ds), live_exact p (by decide : 0 < 4) rfl⟩
      | x =>
        cases k with
        | zero =>
          cases f with
          | false =>
            exact ⟨.root (.z::ds), live_exact p (by decide : 0 < 2) rfl⟩
          | true =>
            exact ⟨.root (.y::ds), live_exact p (by decide : 0 < 5) rfl⟩
        | succ k =>
          exact ⟨.pop f k (.z::ds), live_exact p (by decide : 0 < 2) rfl⟩
  | pop f k ds =>
    cases k with
    | zero =>
      cases f with
      | false =>
        exact ⟨.root (.x::ds), live_exact p (by decide : 0 < 2) rfl⟩
      | true =>
        exact ⟨.scan false 0 ds, live_exact p (by decide : 0 < 5) rfl⟩
    | succ k =>
      exact ⟨.pop f k (.x::ds), live_exact p (by decide : 0 < 2) rfl⟩

def Inv (z : Z0) : Prop := ∃ c : Phase, ZEq z (cfg c)

theorem cover (B : Nat) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section p Inv 0 ⟨0,[],[]⟩ rfl _ _ m hm
  · exact ⟨.root [],rfl,stack_blank 1,stack_refl _⟩
  · intro z hz
    obtain ⟨c,he⟩ := hz
    obtain ⟨d,h⟩ := advance c
    obtain ⟨t,z',ht,hr,hz'⟩ := live_source p h (z_symm he)
    exact ⟨t,z',ht,hr,d,hz'⟩

#print axioms advance
#print axioms cover
end BB6.Agent10F21Tokens
