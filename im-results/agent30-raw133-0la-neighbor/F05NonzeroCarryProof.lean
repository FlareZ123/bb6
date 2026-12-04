import F05TernaryGrowthProof
namespace BB6.Agent10F05NonzeroCarry
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth BB6.TernaryGrowth
set_option maxHeartbeats 0

def p15 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,0⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨false,true,4⟩, some ⟨false,false,0⟩, none, some ⟨true,false,0⟩, some ⟨false,false,5⟩])

/-- Unlike a ternary increment, BOTH nonzero digits propagate the carry.
The return pass rewrites 110 to 010, and 111 to 000, in scan order. -/
def bump : List Digit → List Digit
  | [] => [.d1]
  | .d0::ds => .d1::ds
  | .d1::ds => .d2::bump ds
  | .d2::ds => .d0::bump ds

theorem scan (ds : List Digit) (L : List Bool) :
    Live p15 ⟨0,false::L,code true ds⟩
      ⟨5,L,false::code true (bump ds)⟩ := by
  induction ds generalizing L with
  | nil =>
    have h : run0 p15 7 ⟨0,false::L,[false,false,false]⟩ =
        some ⟨5,L,[false,false,false,true]⟩ := rfl
    apply live_target p15 (live_exact p15 (by omega) h)
    exact ⟨rfl,stack_refl _,stack_pad [false,false,false,true] 3⟩
  | cons d ds ih =>
    cases d with
    | d0 =>
      have h : run0 p15 7 ⟨0,false::L,code true (.d0::ds)⟩ =
          some ⟨5,L,false::code true (.d1::ds)⟩ := rfl
      exact live_exact p15 (by omega) h
    | d1 =>
      obtain ⟨R,hR⟩ := code_zero_head true ds
      have h : run0 p15 5 ⟨0,false::L,code true (.d1::ds)⟩ =
          some ⟨0,false::false::true::true::L,code true ds⟩ := by
        change run0 p15 5 ⟨0,false::L,false::false::true::code true ds⟩ = _
        rw [hR]
        rfl
      have g : run0 p15 3 ⟨5,false::true::true::L,false::code true (bump ds)⟩ =
          some ⟨5,L,false::code true (.d2::bump ds)⟩ := rfl
      exact live_prefix p15 h (live_trans p15 (ih (false::true::true::L))
        (live_exact p15 (by omega) g))
    | d2 =>
      have h : run0 p15 3 ⟨0,false::L,code true (.d2::ds)⟩ =
          some ⟨0,false::true::true::true::L,code true ds⟩ := rfl
      have g : run0 p15 3 ⟨5,true::true::true::L,false::code true (bump ds)⟩ =
          some ⟨5,L,false::code true (.d0::bump ds)⟩ := rfl
      exact live_prefix p15 h (live_trans p15 (ih (true::true::true::L))
        (live_exact p15 (by omega) g))

theorem advance (n : Nat) (ds : List Digit) :
    Live p15 ⟨0,false::rep P2 n,code true ds⟩
      ⟨0,false::rep P2 (n+1),code true (bump ds)⟩ :=
  live_trans p15 (scan ds (rep P2 n))
    (returnWord p15 P2 [true] 2 1 2 (by omega) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) n (code true (bump ds)))

theorem p15_cover (B : Nat) : Cover (WeightedBound B) p15 := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section p15 (BB6.Agent10F05TG.Inv true) 0 ⟨0,[],[]⟩ rfl _ _ m hm
  · exact ⟨0,[],rfl,stack_blank 1,stack_blank 3⟩
  · intro z hz
    obtain ⟨n,ds,he⟩ := hz
    obtain ⟨t,z',ht,hr,hz'⟩ := live_source p15 (advance n ds) (z_symm he)
    exact ⟨t,z',ht,hr,n+1,bump ds,hz'⟩

#print axioms scan
#print axioms p15_cover
end BB6.Agent10F05NonzeroCarry
