import BinaryGrowthCore
import F05BCounterProof
namespace BB6.Agent10F05Binary
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def Inv (P : List Bool) (z : Z0) : Prop :=
  ∃ (n : Nat) (bs : List Bool), ZEq z ⟨0,false::rep P n,false::false::bs⟩

theorem never_of_growth (p : PartialMachine) (P : List Bool) (h : GrowthLaws p P)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply BB6.Agent10F02Correlated.never_of_section p (Inv P) 0 ⟨0,[],[]⟩ rfl _ _ m hm
  · exact ⟨0,[],rfl,stack_blank 1,stack_blank 2⟩
  · intro z hz
    obtain ⟨n,bs,he⟩ := hz
    obtain ⟨k,R,hbs⟩ := firstZero bs
    have eq : ZEq ⟨0,false::rep P n,false::false::bs⟩
                  ⟨0,false::rep P n,false::false::(ones k++false::R)⟩ :=
      ⟨rfl,stack_refl _,stack_cons false (stack_cons false hbs)⟩
    obtain ⟨t,z',ht,hr,hz'⟩ := live_source p (h n k R) (z_symm (z_trans he eq))
    exact ⟨t,z',ht,hr,n+1,zeros k++true::R,hz'⟩

theorem cover_of_growth (p : PartialMachine) (P : List Bool) (h : GrowthLaws p P)
    (B : Nat) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never_of_growth p P h m hm)

def p11 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,false,4⟩, some ⟨true,false,4⟩, some ⟨false,false,1⟩, some ⟨false,false,0⟩, some ⟨false,true,0⟩, some ⟨false,true,3⟩, some ⟨false,false,5⟩])

theorem laws11 : GrowthLaws p11 P2 := by
  intro n k R
  have h := rightC p11 (by intros; rfl) (by intros; rfl) (by intros; rfl) rfl (rep P2 n) R k
  exact live_trans p11 h (returnLook p11 (by intros; rfl) (by intros; rfl) (by intros; rfl) n k R)

theorem p11_cover (B : Nat) : Cover (WeightedBound B) p11 := cover_of_growth p11 P2 laws11 B
#print axioms p11_cover

def p12 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,0⟩, some ⟨false,true,3⟩, none, some ⟨true,false,4⟩, some ⟨false,false,1⟩, some ⟨false,false,0⟩, none, some ⟨true,false,0⟩, some ⟨false,false,5⟩])

theorem laws12 : GrowthLaws p12 P2 := by
  intro n k R
  have h := rightC p12 (by intros; rfl) (by intros; rfl) (by intros; rfl) rfl (rep P2 n) R k
  exact live_trans p12 h (returnRotate p12 P2 [true] 2 1 2 (by omega)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) n k R)

theorem p12_cover (B : Nat) : Cover (WeightedBound B) p12 := cover_of_growth p12 P2 laws12 B
#print axioms p12_cover

def p16 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,0⟩, some ⟨false,true,3⟩, none, some ⟨true,false,4⟩, some ⟨true,true,3⟩, some ⟨false,false,0⟩, some ⟨false,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,5⟩])

theorem laws16 : GrowthLaws p16 P2 := by
  intro n k R
  have h := rightD p16 (by intros; rfl) rfl rfl rfl rfl (by intros; rfl) (rep P2 n) R k
  exact live_trans p16 h (returnRotate p16 P2 [true] 2 1 2 (by omega)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) n k R)

theorem p16_cover (B : Nat) : Cover (WeightedBound B) p16 := cover_of_growth p16 P2 laws16 B
#print axioms p16_cover

def p19 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,0⟩, some ⟨true,false,4⟩, some ⟨false,false,1⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, some ⟨true,false,4⟩, some ⟨false,false,5⟩])

theorem laws19 : GrowthLaws p19 P3 := by
  intro n k R
  have h := rightC p19 (by intros; rfl) (by intros; rfl) (by intros; rfl) rfl (rep P3 n) R k
  exact live_trans p19 h (returnRotate p19 P3 [false,true] 3 2 3 (by omega)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) n k R)

theorem p19_cover (B : Nat) : Cover (WeightedBound B) p19 := cover_of_growth p19 P3 laws19 B
#print axioms p19_cover

def p20 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,0⟩, some ⟨true,false,4⟩, some ⟨false,false,1⟩, some ⟨false,false,0⟩, some ⟨false,false,5⟩, some ⟨true,false,4⟩, some ⟨false,false,5⟩])

theorem laws20 : GrowthLaws p20 P3 := by
  intro n k R
  have h := rightC p20 (by intros; rfl) (by intros; rfl) (by intros; rfl) rfl (rep P3 n) R k
  exact live_trans p20 h (returnRotate p20 P3 [false,true] 3 2 3 (by omega)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) n k R)

theorem p20_cover (B : Nat) : Cover (WeightedBound B) p20 := cover_of_growth p20 P3 laws20 B
#print axioms p20_cover

end BB6.Agent10F05Binary
