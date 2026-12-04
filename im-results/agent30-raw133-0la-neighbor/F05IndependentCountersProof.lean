import F05TernaryGrowthProof
namespace BB6.Agent10F05IndependentCounters
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth BB6.TernaryGrowth
set_option maxHeartbeats 0

def p18 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,0⟩, some ⟨false,true,3⟩, some ⟨true,true,1⟩, some ⟨true,false,4⟩, some ⟨true,false,1⟩, some ⟨false,false,0⟩, none, some ⟨true,false,3⟩, some ⟨false,false,5⟩])

def rcode : List Bool → List Bool
  | [] => [false,false,false]
  | b::bs => false::false::b::rcode bs

def rinc : List Bool → List Bool
  | [] => [true]
  | false::bs => true::bs
  | true::bs => false::rinc bs

/-- The right carry propagates through a virtual A0 configuration.
The return erases exactly one three-cell working block per carry. -/
theorem scan (bs : List Bool) (L : List Bool) :
    Live p18 ⟨0,false::L,rcode bs⟩ ⟨5,L,false::rcode (rinc bs)⟩ := by
  induction bs generalizing L with
  | nil =>
    have h : run0 p18 7 ⟨0,false::L,[false,false,false]⟩ =
        some ⟨5,L,[false,false,false,true]⟩ := rfl
    apply live_target p18 (live_exact p18 (by omega) h)
    exact ⟨rfl,stack_refl _,stack_pad [false,false,false,true] 3⟩
  | cons b bs ih =>
    cases b
    · have h : run0 p18 7 ⟨0,false::L,rcode (false::bs)⟩ =
          some ⟨5,L,false::rcode (true::bs)⟩ := rfl
      exact live_exact p18 (by omega) h
    · have h : run0 p18 6 ⟨0,false::L,rcode (true::bs)⟩ =
          run0 p18 1 ⟨0,false::true::true::true::L,rcode bs⟩ := rfl
      have g : run0 p18 3 ⟨5,true::true::true::L,false::rcode (rinc bs)⟩ =
          some ⟨5,L,false::rcode (false::rinc bs)⟩ := rfl
      exact live_trans p18 (live_splice p18 (n:=5) h (ih (true::true::true::L)))
        (live_exact p18 (by omega) g)

def lcode : List Bool → Bool → List Bool
  | [], t => if t then [true] else []
  | b::bs,t => b::true::lcode bs t

/-- The independent left carry increments a mixed two-cell word.
Both finite end phases are covered: empty, and a single final one. -/
theorem restore (bs : List Bool) (t : Bool) (R : List Bool) :
    ∃ cs u, Live p18 ⟨5,P2++lcode bs t,false::R⟩
      ⟨0,false::(P2++lcode cs u),R⟩ := by
  induction bs generalizing R with
  | nil =>
    cases t
    · have h : run0 p18 5 ⟨5,P2,false::R⟩ =
          some ⟨0,false::(P2++lcode [] true),R⟩ := rfl
      exact ⟨[],true,live_exact p18 (by omega) h⟩
    · have h : run0 p18 13 ⟨5,P2++[true],false::R⟩ =
          some ⟨0,false::(P2++lcode [false,true] false),R⟩ := rfl
      exact ⟨[false,true],false,live_exact p18 (by omega) h⟩
  | cons b bs ih =>
    cases b
    · have h : run0 p18 5 ⟨5,P2++lcode (false::bs) t,false::R⟩ =
          some ⟨0,false::(P2++lcode (true::bs) t),R⟩ := rfl
      exact ⟨true::bs,t,live_exact p18 (by omega) h⟩
    · have h : run0 p18 4 ⟨5,P2++lcode (true::bs) t,false::R⟩ =
          some ⟨5,P2++lcode bs t,false::true::false::R⟩ := rfl
      obtain ⟨cs,u,g⟩ := ih (true::false::R)
      have j : run0 p18 2 ⟨0,false::(P2++lcode cs u),true::false::R⟩ =
          some ⟨0,false::(P2++lcode (false::cs) u),R⟩ := rfl
      exact ⟨false::cs,u,live_prefix p18 h (live_trans p18 g (live_exact p18 (by omega) j))⟩

def Inv (z : Z0) : Prop :=
  ∃ (bs rs : List Bool) (t : Bool), ZEq z ⟨0,false::(P2++lcode bs t),rcode rs⟩

theorem entry : run0 p18 14 ⟨0,[],[]⟩ =
    some ⟨0,false::(P2++lcode [true] false),[false,false,true]⟩ := by decide +kernel

theorem p18_cover (B : Nat) : Cover (WeightedBound B) p18 := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section p18 Inv 14 _ entry _ _ m hm
  · exact ⟨[true],[true],false,rfl,stack_refl _,stack_pad [false,false,true] 3⟩
  · intro z hz
    obtain ⟨bs,rs,t,he⟩ := hz
    obtain ⟨cs,u,g⟩ := restore bs t (rcode (rinc rs))
    have h := live_trans p18 (scan rs (P2++lcode bs t)) g
    obtain ⟨k,z',hk,hr,hz'⟩ := live_source p18 h (z_symm he)
    exact ⟨k,z',hk,hr,cs,rinc rs,u,hz'⟩

#print axioms scan
#print axioms restore
#print axioms p18_cover
end BB6.Agent10F05IndependentCounters
