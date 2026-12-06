import BinaryGrowthCore
import F02CorrelatedProof
namespace BB6.Agent10F22P97
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def parent : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,0⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨true,true,4⟩, some ⟨false,false,0⟩, none, some ⟨true,false,0⟩, some ⟨true,true,4⟩])

def Q : List Bool := [true,false]

theorem zero (L R : List Bool) :
    run0 parent 8 ⟨0,false::L,false::false::false::R⟩ =
      some ⟨0,true::L,false::false::true::R⟩ := by rfl

theorem one (L R : List Bool) :
    run0 parent 10 ⟨0,false::L,false::false::true::false::R⟩ =
      some ⟨0,true::L,false::true::false::false::R⟩ := by rfl

theorem push (L R : List Bool) :
    run0 parent 3 ⟨0,false::L,false::true::false::R⟩ =
      some ⟨0,false::true::true::true::L,R⟩ := by rfl

theorem pop (L R : List Bool) :
    run0 parent 9 ⟨0,true::true::true::true::L,R⟩ =
      some ⟨0,true::L,false::false::false::R⟩ := by rfl

theorem carry (ds : List Digit) (L : List Bool) :
    Live parent ⟨0,false::L,code true ds⟩ ⟨0,true::L,code true (inc ds)⟩ := by
  induction ds generalizing L with
  | nil =>
    apply live_target parent (live_exact parent (by omega) (zero L []))
    exact ⟨rfl,stack_refl _,stack_pad [false,false,true] 3⟩
  | cons d ds ih =>
    obtain ⟨R,hR⟩ := code_zero_head true ds
    cases d with
    | d0 => simpa [code,inc,pack] using live_exact parent (by omega) (zero L (code true ds))
    | d1 => simpa [code,inc,pack,hR] using live_exact parent (by omega) (one L R)
    | d2 =>
      have h := ih (true::true::true::L)
      simpa [code,inc,pack] using
        live_prefix parent (push L (code true ds))
          (live_trans parent h (live_exact parent (by omega) (pop L (code true (inc ds)))))

theorem toRight (L R : List Bool) :
    run0 parent 2 ⟨0,false::L,Q++R⟩ =
      some ⟨0,false::(P2++L),R⟩ := by rfl

theorem toLeft (L R : List Bool) :
    run0 parent 2 ⟨0,true::(P2++L),R⟩ =
      some ⟨0,true::L,Q++R⟩ := by rfl

theorem sweepLeft (n : Nat) (L R : List Bool) :
    run0 parent (2*n) ⟨0,true::(rep P2 n++L),R⟩ =
      some ⟨0,true::L,rep Q n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := toLeft (rep P2 n++L) R
    have hh := join0 h1 (ih (Q++R))
    rw [show 2+2*n=2*(n+1) by omega] at hh
    simpa only [rep,List.append_assoc,← List.append_assoc (rep Q n) Q R,rep_snoc Q n] using hh

theorem grow (R : List Bool) :
    run0 parent 2 ⟨0,[true,false,false],R⟩ =
      some ⟨0,[false],Q++R⟩ := by rfl

def sec (n : Nat) (ds : List Digit) : Z0 :=
  ⟨0,[false,false,false],rep Q n++code true ds⟩

theorem advance (n : Nat) (ds : List Digit) :
    Live parent (sec n ds) (sec (n+1) (inc ds)) := by
  have h1 := transferR parent P2 Q 2 n toRight [false,false] (code true ds)
  have h2 := carry ds (rep P2 n++[false,false])
  have h3 := sweepLeft n [false,false] (code true (inc ds))
  have h4 := grow (rep Q n++code true (inc ds))
  have h := live_prefix parent h1 (live_trans parent h2
      (live_prefix parent h3 (live_exact parent (by omega) h4)))
  apply live_target parent h
  exact ⟨rfl,stack_pad [false] 2,by simp [sec,rep,Q,stack_refl]⟩

def Inv (z : Z0) : Prop := ∃ n ds, ZEq z (sec n ds)

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section parent Inv 0 ⟨0,[],[]⟩ rfl _ _ m hm
  · exact ⟨0,[],rfl,stack_blank 3,stack_blank 3⟩
  · intro z hz
    obtain ⟨n,ds,he⟩ := hz
    obtain ⟨t,z',ht,hr,hz'⟩ := live_source parent (advance n ds) (z_symm he)
    exact ⟨t,z',ht,hr,n+1,inc ds,hz'⟩
#print axioms advance
#print axioms cover
end BB6.Agent10F22P97
