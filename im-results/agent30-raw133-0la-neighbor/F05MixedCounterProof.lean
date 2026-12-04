import F05BinaryGrowthProof
namespace BB6.Agent10F05Mixed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def p21 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,0⟩, some ⟨true,false,4⟩, some ⟨false,false,1⟩, some ⟨false,false,0⟩, some ⟨false,true,2⟩, some ⟨true,false,4⟩, some ⟨false,false,5⟩])

def X : List Bool := [false,true,false]
def encodeL : List Bool → List Bool
  | [] => []
  | b::bs => (if b then P3 else Q3) ++ encodeL bs

theorem enc_rep (n : Nat) (bs : List Bool) :
    encodeL (ones n ++ bs) = rep P3 n ++ encodeL bs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change P3 ++ encodeL (ones n ++ bs) = P3 ++ rep P3 n ++ encodeL bs
    rw [ih,List.append_assoc]

theorem rotateQ (n : Nat) (R : List Bool) :
    rep Q3 n ++ false::false::false::R =
    false::(rep X n ++ false::false::R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc]
    rw [ih]
    rfl

theorem restore (n : Nat) (L R : List Bool) :
    run0 p21 (3*n) ⟨0,false::L,rep X n++R⟩ =
      some ⟨0,false::(rep P3 n++L),R⟩ :=
  transferR p21 P3 X 3 n (by intros; rfl) L R

/-- The left mixed-block scan transforms its leading zero-coded blocks
into one-coded blocks, then resets the next one-coded block, or grows
the left stack by one block at its blank boundary. -/
theorem retMixed (bs : List Bool) (n : Nat) (R : List Bool) :
    ∃ cs, Live p21 ⟨5,encodeL bs,rep Q3 n++false::false::false::R⟩
      ⟨0,false::encodeL cs,false::false::R⟩ := by
  induction bs generalizing n with
  | nil =>
    have h : run0 p21 2 ⟨5,[],rep Q3 n++false::false::false::R⟩ =
      some ⟨0,[],false::true::(rep Q3 n++false::false::false::R)⟩ := rfl
    have h' : run0 p21 2 ⟨5,[],rep Q3 n++false::false::false::R⟩ =
      some ⟨0,[],rep X (n+1)++false::false::R⟩ := by
      rw [show false::true::(rep Q3 n++false::false::false::R) = rep X (n+1)++false::false::R by rw [rotateQ]; rfl] at h
      exact h
    have e : ZEq ⟨0,[false],rep X (n+1)++false::false::R⟩
                   ⟨0,[],rep X (n+1)++false::false::R⟩ :=
      ⟨rfl,stack_symm (stack_blank 1),stack_refl _⟩
    have h2 := restore (n+1) [] (false::false::R)
    obtain ⟨z,hz,hz'⟩ := run_congr p21 _ e h2
    refine ⟨ones (n+1),_,z,by omega,join0 h' hz,?_⟩
    rw [show encodeL (ones (n+1)) = rep P3 (n+1) by simpa [encodeL] using enc_rep (n+1) []]
    simpa using z_symm hz'
  | cons b bs ih =>
    cases b
    · have h : run0 p21 3 ⟨5,encodeL (false::bs),rep Q3 n++false::false::false::R⟩ =
          some ⟨5,encodeL bs,rep Q3 (n+1)++false::false::false::R⟩ := rfl
      obtain ⟨cs,g⟩ := ih (n+1)
      exact ⟨cs,live_prefix p21 h g⟩
    · have h : run0 p21 3 ⟨5,encodeL (true::bs),false::(rep X n++false::false::R)⟩ =
          some ⟨0,false::encodeL (false::bs),rep X n++false::false::R⟩ := rfl
      have h' : run0 p21 3 ⟨5,encodeL (true::bs),rep Q3 n++false::false::false::R⟩ =
          some ⟨0,false::encodeL (false::bs),rep X n++false::false::R⟩ := by rw [rotateQ]; exact h
      have h2 := restore n (encodeL (false::bs)) (false::false::R)
      have hh := join0 h' h2
      refine ⟨ones n++false::bs,live_exact p21 (n:=3+3*n) (by omega) ?_⟩
      rw [enc_rep]
      exact hh

def Inv (z : Z0) : Prop :=
  ∃ (bs rs : List Bool), ZEq z ⟨0,false::encodeL bs,false::false::rs⟩

theorem advance (bs : List Bool) (k : Nat) (R : List Bool) :
    ∃ cs, Live p21 ⟨0,false::encodeL bs,false::false::(ones k++false::R)⟩
      ⟨0,false::encodeL cs,false::false::(zeros k++true::R)⟩ := by
  have h := rightC p21 (by intros; rfl) (by intros; rfl) (by intros; rfl) rfl (encodeL bs) R k
  have h' : Live p21 ⟨0,false::encodeL bs,false::false::(ones k++false::R)⟩
      ⟨5,encodeL bs,false::false::false::(zeros k++true::R)⟩ := by
    have eq : zeros (k+3)++true::R = false::false::false::(zeros k++true::R) := rfl
    rw [eq] at h
    exact h
  obtain ⟨cs,g⟩ := retMixed bs 0 (zeros k++true::R)
  exact ⟨cs,live_trans p21 h' g⟩

theorem never21 (m : Machine) (hm : compatible p21 m) : NeverHalts m := by
  apply BB6.Agent10F02Correlated.never_of_section p21 Inv 0 ⟨0,[],[]⟩ rfl _ _ m hm
  · exact ⟨[],[],rfl,stack_blank 1,stack_blank 2⟩
  · intro z hz
    obtain ⟨bs,rs,he⟩ := hz
    obtain ⟨k,R,hr⟩ := firstZero rs
    have e : ZEq z ⟨0,false::encodeL bs,false::false::(ones k++false::R)⟩ :=
      z_trans he ⟨rfl,stack_refl _,stack_cons false (stack_cons false hr)⟩
    obtain ⟨cs,h⟩ := advance bs k R
    obtain ⟨t,z',ht,hs,hz'⟩ := live_source p21 h (z_symm e)
    exact ⟨t,z',ht,hs,cs,zeros k++true::R,hz'⟩

theorem p21_cover (B : Nat) : Cover (WeightedBound B) p21 := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never21 m hm)
#print axioms p21_cover
end BB6.Agent10F05Mixed
