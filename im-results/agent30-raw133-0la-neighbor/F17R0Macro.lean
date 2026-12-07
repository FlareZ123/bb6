import BinaryGrowthCore
import F02CorrelatedProof
namespace BB6.Agent10F17R0Macro
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def parent : PartialMachine := forgetHaltRows (literal [
  some ⟨true,true,1⟩, some ⟨false,false,5⟩,
  some ⟨true,true,2⟩, none,
  some ⟨false,true,3⟩, some ⟨true,true,4⟩,
  some ⟨true,false,4⟩, some ⟨false,true,2⟩,
  some ⟨false,false,0⟩, some ⟨false,true,0⟩,
  some ⟨false,false,0⟩, some ⟨true,false,5⟩])

theorem cLoop (L R : List Bool) :
    run0 parent 2 ⟨2,false::L,true::false::R⟩ =
      some ⟨2,false::false::false::L,R⟩ := by rfl

theorem cReturn (L R : List Bool) :
    ∃ k z, 0<k ∧ run0 parent k ⟨2,false::L,R⟩ = some z ∧ z.q=0 := by
  cases R with
  | nil => exact ⟨3,_,by decide,rfl,rfl⟩
  | cons a R =>
    cases a
    · exact ⟨3,_,by decide,rfl,rfl⟩
    · cases R with
      | nil => exact ⟨5,_,by decide,rfl,rfl⟩
      | cons b R =>
        cases b
        · obtain ⟨k,z,hk,hz,hq⟩ := cReturn (false::false::L) R
          exact ⟨2+k,z,by omega,join0 (cLoop L R) hz,hq⟩
        · cases R with
          | nil => exact ⟨4,_,by decide,rfl,rfl⟩
          | cons c R => cases c <;> exact ⟨4,_,by decide,rfl,rfl⟩
termination_by R.length

theorem rightReturn (L R : List Bool) (h : R.headD false = false) :
    ∃ k z, 0<k ∧ run0 parent k ⟨0,false::L,R⟩ = some z ∧ z.q=0 := by
  cases R with
  | nil => exact ⟨5,_,by decide,rfl,rfl⟩
  | cons a R =>
    cases a
    · cases R with
      | nil => exact ⟨5,_,by decide,rfl,rfl⟩
      | cons b R =>
        cases b
        · have h1 : run0 parent 2 ⟨0,false::L,false::false::R⟩ =
              some ⟨2,false::true::true::L,R⟩ := by rfl
          obtain ⟨k,z,hk,hz,hq⟩ := cReturn (true::true::L) R
          exact ⟨2+k,z,by omega,join0 h1 hz,hq⟩
        · cases R with
          | nil => exact ⟨4,_,by decide,rfl,rfl⟩
          | cons c R => cases c <;> exact ⟨4,_,by decide,rfl,rfl⟩
    · simp at h

theorem fStep (L R : List Bool) :
    run0 parent 1 ⟨5,true::L,R⟩ = some ⟨5,L,true::R⟩ := by rfl
theorem fSweep (k : Nat) (L R : List Bool) :
    run0 parent k ⟨5,ones k++L,R⟩ =
      some ⟨5,L,ones k++R⟩ := by
  simpa only [ones,List.nil_append,Nat.one_mul] using
    sweepL parent 5 [] [] [true] [true] 1 fStep k L R

theorem a1Sweep (n : Nat) (L R : List Bool) :
    run0 parent (1+n+1) ⟨0,true::(ones n++false::L),R⟩ =
      some ⟨0,L,false::(ones n++false::R)⟩ := by
  have h1 : run0 parent 1 ⟨0,true::(ones n++false::L),R⟩ =
      some ⟨5,ones n++false::L,false::R⟩ := by rfl
  have h2 := fSweep n (false::L) (false::R)
  have h3 : run0 parent 1 ⟨5,false::L,ones n++false::R⟩ =
      some ⟨0,L,false::(ones n++false::R)⟩ := by rfl
  exact join0 (join0 h1 h2) h3

theorem leftReturn (L R : List Bool) :
    ∃ k z, 0<k ∧ run0 parent k ⟨0,true::L,R⟩ = some z ∧ z.q=0 := by
  obtain ⟨n,S,hS⟩ := firstZero L
  have hh := a1Sweep n S R
  have he : ZEq ⟨0,true::(ones n++false::S),R⟩ ⟨0,true::L,R⟩ :=
    ⟨rfl,stack_cons true (stack_symm hS),stack_refl _⟩
  obtain ⟨w,hw,heq⟩ := run_congr parent _ he hh
  exact ⟨_,w,by omega,hw,heq.1.symm⟩

def good (z : Z0) : Prop := z.l.headD false = true ∨ z.r.headD false = false

theorem returnA (z : Z0) (hq : z.q=0) (hg : good z) :
    ∃ k w, 0<k ∧ run0 parent k z=some w ∧ w.q=0 := by
  rcases z with ⟨q,L,R⟩
  simp only at hq
  subst q
  cases L with
  | nil =>
    have hR : R.headD false = false := by simpa [good] using hg
    obtain ⟨k,w,hk,hw,hq⟩ := rightReturn [] R hR
    have he : ZEq ⟨0,[false],R⟩ ⟨0,[],R⟩ := ⟨rfl,stack_symm (stack_blank 1),stack_refl _⟩
    obtain ⟨w',hw',heq⟩ := run_congr parent k he hw
    exact ⟨k,w',hk,hw',heq.1.symm.trans hq⟩
  | cons b L =>
    cases b
    · have hR : R.headD false = false := by simpa [good] using hg
      exact rightReturn L R hR
    · exact leftReturn L R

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

theorem cSweep (k : Nat) (L R : List Bool) :
    run0 parent (2*k) ⟨2,false::L,rep [true,false] k++R⟩ =
      some ⟨2,false::(rep [false,false] k++L),R⟩ := by
  simpa only [List.nil_append,List.cons_append] using
    sweepR parent 2 [false] [] [true,false] [false,false] 2 cLoop k L R

theorem a0Scan (k : Nat) (L R : List Bool) :
    run0 parent (2+2*k) ⟨0,false::L,[false,false]++rep [true,false] k++R⟩ =
      some ⟨2,false::(rep [false,false] k++true::true::L),R⟩ := by
  have h1 : run0 parent 2 ⟨0,false::L,[false,false]++rep [true,false] k++R⟩ =
      some ⟨2,false::true::true::L,rep [true,false] k++R⟩ := by rfl
  exact join0 h1 (cSweep k (true::true::L) R)

theorem c0 (L R : List Bool) :
    run0 parent 3 ⟨2,false::L,false::R⟩ =
      some ⟨0,L,false::true::R⟩ := by rfl
theorem c110 (L R : List Bool) :
    run0 parent 4 ⟨2,false::L,true::true::false::R⟩ =
      some ⟨0,true::false::false::L,false::R⟩ := by rfl
theorem c1110 (L R : List Bool) :
    run0 parent 4 ⟨2,false::L,true::true::true::false::R⟩ =
      some ⟨0,[false,false,true,false,false]++L,R⟩ := by rfl
theorem c1111 (L R : List Bool) :
    run0 parent 4 ⟨2,false::L,true::true::true::true::R⟩ =
      some ⟨0,[true,false,true,false,false]++L,R⟩ := by rfl
theorem a0_010 (L R : List Bool) :
    run0 parent 4 ⟨0,false::L,[false,true,false]++R⟩ =
      some ⟨0,[true,true,true]++L,false::R⟩ := by rfl
theorem a0_0110 (L R : List Bool) :
    run0 parent 4 ⟨0,false::L,[false,true,true,false]++R⟩ =
      some ⟨0,[false,false,true,true,true]++L,R⟩ := by rfl
theorem a0_0111 (L R : List Bool) :
    run0 parent 4 ⟨0,false::L,[false,true,true,true]++R⟩ =
      some ⟨0,[true,false,true,true,true]++L,R⟩ := by rfl

#print axioms a0Scan
#print axioms cReturn
#print axioms a1Sweep
#print axioms returnA
#print axioms never_of_good_reachable
end BB6.Agent10F17R0Macro
