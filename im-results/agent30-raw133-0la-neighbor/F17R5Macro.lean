import BinaryGrowthCore
import F02CorrelatedProof
namespace BB6.Agent10F17R5Macro
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def parent : PartialMachine := forgetHaltRows (literal [
  some ⟨true,true,1⟩, some ⟨false,false,5⟩,
  some ⟨true,true,2⟩, none,
  some ⟨false,true,3⟩, some ⟨true,false,3⟩,
  some ⟨true,false,4⟩, some ⟨false,true,4⟩,
  some ⟨false,false,0⟩, some ⟨false,true,0⟩,
  some ⟨true,false,4⟩, some ⟨true,false,5⟩])

theorem rightReturn (L R : List Bool) (h : R.headD false = false) :
    ∃ z, run0 parent 5 ⟨0,false::L,R⟩ = some z ∧ z.q=0 := by
  cases R with
  | nil => exact ⟨_,rfl,rfl⟩
  | cons a R =>
    cases a
    · cases R with
      | nil => exact ⟨_,rfl,rfl⟩
      | cons b R =>
        cases b <;> cases R with
        | nil => exact ⟨_,rfl,rfl⟩
        | cons c R =>
          cases c <;> cases R with
          | nil => exact ⟨_,rfl,rfl⟩
          | cons d R =>
            cases d <;> cases R with
            | nil => exact ⟨_,rfl,rfl⟩
            | cons e R => cases e <;> exact ⟨_,rfl,rfl⟩
    · simp at h

theorem fStep (L R : List Bool) :
    run0 parent 1 ⟨5,true::L,R⟩ = some ⟨5,L,true::R⟩ := by rfl

theorem fSweep (k : Nat) (L R : List Bool) :
    run0 parent k ⟨5,ones k++L,R⟩ =
      some ⟨5,L,ones k++R⟩ := by
  simpa only [ones,List.nil_append,Nat.one_mul] using
    sweepL parent 5 [] [] [true] [true] 1 fStep k L R

theorem fExit (L R : List Bool) :
    ∃ z, run0 parent 2 ⟨5,false::L,R⟩ = some z ∧ z.q=0 := by
  cases L with
  | nil => exact ⟨_,rfl,rfl⟩
  | cons b L => cases b <;> exact ⟨_,rfl,rfl⟩

theorem leftReturn (L R : List Bool) :
    ∃ k z, 0<k ∧ run0 parent k ⟨0,true::L,R⟩ = some z ∧ z.q=0 := by
  obtain ⟨n,S,hS⟩ := firstZero L
  have h1 : run0 parent 1 ⟨0,true::(ones n++false::S),R⟩ =
      some ⟨5,ones n++false::S,false::R⟩ := by rfl
  have h2 := fSweep n (false::S) (false::R)
  obtain ⟨z,h3,hq⟩ := fExit S (ones n++false::R)
  have hh := join0 (join0 h1 h2) h3
  have he : ZEq ⟨0,true::(ones n++false::S),R⟩ ⟨0,true::L,R⟩ :=
    ⟨rfl,stack_cons true (stack_symm hS),stack_refl _⟩
  obtain ⟨w,hw,heq⟩ := run_congr parent _ he hh
  exact ⟨_,w,by omega,hw,heq.1.symm.trans hq⟩

def good (z : Z0) : Prop := z.l.headD false = true ∨ z.r.headD false = false

theorem returnA (z : Z0) (hq : z.q=0) (hg : good z) :
    ∃ k w, 0<k ∧ run0 parent k z=some w ∧ w.q=0 := by
  rcases z with ⟨q,L,R⟩
  simp only at hq
  subst q
  cases L with
  | nil =>
    have hR : R.headD false = false := by simpa [good] using hg
    obtain ⟨w,hw,hq⟩ := rightReturn [] R hR
    have he : ZEq ⟨0,[false],R⟩ ⟨0,[],R⟩ := ⟨rfl,stack_symm (stack_blank 1),stack_refl _⟩
    obtain ⟨w',hw',heq⟩ := run_congr parent 5 he hw
    exact ⟨5,w',by decide,hw',heq.1.symm.trans hq⟩
  | cons b L =>
    cases b
    · have hR : R.headD false = false := by simpa [good] using hg
      obtain ⟨w,hw,hq⟩ := rightReturn L R hR
      exact ⟨5,w,by decide,hw,hq⟩
    · exact leftReturn L R

theorem a1Zero (n : Nat) (L R : List Bool) :
    run0 parent (1+n+2) ⟨0,true::(ones n++false::false::L),R⟩ =
      some ⟨0,L,false::true::(ones n++false::R)⟩ := by
  have h1 : run0 parent 1 ⟨0,true::(ones n++false::false::L),R⟩ =
      some ⟨5,ones n++false::false::L,false::R⟩ := by rfl
  have h2 := fSweep n (false::false::L) (false::R)
  have h3 : run0 parent 2 ⟨5,false::false::L,ones n++false::R⟩ =
      some ⟨0,L,false::true::(ones n++false::R)⟩ := by rfl
  exact join0 (join0 h1 h2) h3

theorem a1One (n : Nat) (L R : List Bool) :
    run0 parent (1+n+2) ⟨0,true::(ones n++false::true::L),R⟩ =
      some ⟨0,true::false::L,ones n++false::R⟩ := by
  have h1 : run0 parent 1 ⟨0,true::(ones n++false::true::L),R⟩ =
      some ⟨5,ones n++false::true::L,false::R⟩ := by rfl
  have h2 := fSweep n (false::true::L) (false::R)
  have h3 : run0 parent 2 ⟨5,false::true::L,ones n++false::R⟩ =
      some ⟨0,true::false::L,ones n++false::R⟩ := by rfl
  exact join0 (join0 h1 h2) h3

theorem a0_000 (L R : List Bool) :
    run0 parent 5 ⟨0,false::L,[false,false,false]++R⟩ =
      some ⟨0,true::true::L,[false,true]++R⟩ := by rfl
theorem a0_0010 (L R : List Bool) :
    run0 parent 5 ⟨0,false::L,[false,false,true,false]++R⟩ =
      some ⟨0,[false,false,true,true]++L,false::R⟩ := by rfl
theorem a0_00110 (L R : List Bool) :
    run0 parent 5 ⟨0,false::L,[false,false,true,true,false]++R⟩ =
      some ⟨0,[false,false,false,false,true,true]++L,R⟩ := by rfl
theorem a0_00111 (L R : List Bool) :
    run0 parent 5 ⟨0,false::L,[false,false,true,true,true]++R⟩ =
      some ⟨0,[true,false,false,false,true,true]++L,R⟩ := by rfl
theorem a0_010 (L R : List Bool) :
    run0 parent 5 ⟨0,false::L,[false,true,false]++R⟩ =
      some ⟨0,[false,false,false,true]++L,R⟩ := by rfl
theorem a0_011 (L R : List Bool) :
    run0 parent 5 ⟨0,false::L,[false,true,true]++R⟩ =
      some ⟨0,[true,false,false,true]++L,R⟩ := by rfl
theorem forbidden (L R : List Bool) :
    run0 parent 2 ⟨0,false::L,true::R⟩ = none := by rfl

theorem never_of_good_reachable
    (h : ∀ t z, run0 parent t ⟨0,[],[]⟩ = some z → z.q=0 → good z)
    (m : Machine) (hm : compatible parent m) : NeverHalts m := by
  let I : Z0 → Prop := fun z => z.q=0 ∧ ∃ t, run0 parent t ⟨0,[],[]⟩ = some z
  apply BB6.Agent10F02Correlated.never_of_section parent I 0 ⟨0,[],[]⟩ rfl
      ⟨rfl,0,rfl⟩ _ m hm
  intro z hz
  obtain ⟨hq,t,ht⟩ := hz
  obtain ⟨k,w,hk,hw,hwq⟩ := returnA z hq (h t z ht hq)
  exact ⟨k,w,hk,hw,hwq,t+k,join0 ht hw⟩

#print axioms a1Zero
#print axioms a1One
#print axioms never_of_good_reachable
#print axioms returnA
end BB6.Agent10F17R5Macro
