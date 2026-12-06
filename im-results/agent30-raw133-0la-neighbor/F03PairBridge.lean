import HardRootChecks
import SweepPumping
import Lean.Elab.Tactic.Omega

/-! X07 first two residuals differ only at B1. At every B1 query
with an explicit zero immediately left of the head, the second machine
takes three steps to precisely the first machine's one-step result.
This is a conditional reduction, not a proof of the guard along the orbit. -/
namespace BB6.Agent30F03Pair
open BB6Coverage BB6.Agent19HardRoot BB6Coverage.Agent31Pump BB6.Agent47WeightedHalt
def p0 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,1⟩, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, some ⟨false,true,1⟩, some ⟨false,false,0⟩, none, some ⟨false,false,2⟩, some ⟨false,false,3⟩])
def p1 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,false,2⟩, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, some ⟨false,true,1⟩, some ⟨false,false,0⟩, none, some ⟨false,false,2⟩, some ⟨false,false,3⟩])

def Safe (z : Z0) : Prop :=
  (z.q≠1 ∨ z.l.headD false=false) ∨ ∃ L, z.l=true::false::L

theorem bridge (L R : List Bool) :
    run0 p1 3 ⟨1,true::false::L,R⟩ = run0 p0 1 ⟨1,true::false::L,R⟩ := by
  rfl

theorem same (q : Fin 6) (b : Bool) (hs : q≠1 ∨ b=false) :
    p0 (q,b)=p1 (q,b) := by
  have H : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases b
  all_goals first | rfl | simp at hs

theorem pairedStep (z z' : Z0) (hs : Safe z) (hr : run0 p0 1 z=some z') :
    ∃ k, 0<k ∧ run0 p1 k z=some z' := by
  rcases hs with hs|⟨L,hL⟩
  · refine ⟨1,by decide,?_⟩
    simpa only [run0,step0,← same z.q (z.l.headD false) hs] using hr
  · rcases z with ⟨q,l,r⟩
    simp only at hL
    subst l
    by_cases hq : q=1
    · subst q
      exact ⟨3,by decide,(bridge L r).trans hr⟩
    · refine ⟨1,by decide,?_⟩
      have hh := same q true (Or.inl hq)
      simpa only [run0,step0,List.headD_cons,← hh] using hr

def SafePath : Nat → Z0 → Z0 → Prop
  | 0,z,z' => z=z'
  | n+1,z,z' => ∃ t, Safe z ∧ run0 p0 1 z=some t ∧ SafePath n t z'

theorem liftPath (n : Nat) (z z' : Z0) (hs : SafePath n z z') :
    ∃ k, n≤k ∧ run0 p1 k z=some z' := by
  induction n generalizing z z' with
  | zero =>
    have H : z=z' := hs
    subst z'
    exact ⟨0,by decide,rfl⟩
  | succ n ih =>
    obtain ⟨t,hS,hR,hT⟩ := hs
    obtain ⟨k,hk,h1⟩ := pairedStep z t hS hR
    obtain ⟨j,hj,h2⟩ := ih t z' hT
    exact ⟨k+j,by omega,join0 h1 h2⟩

#print axioms bridge
#print axioms liftPath
end BB6.Agent30F03Pair
