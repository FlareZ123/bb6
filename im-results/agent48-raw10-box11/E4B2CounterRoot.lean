import E4B2CounterBound
import E4B2Index8Cover

namespace BB6.Agent48E4B2Counter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box6
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def bits0 : List Bool := List.replicate 5 false
def bits1 : List Bool := List.replicate 15 false ++ [true] ++ List.replicate 4 false

theorem rootSeed : run0 table 952 ⟨0,[],[]⟩=some (conf 11 bits0 S) := by exact seed
theorem rootFill0 : run0 table 4158 (conf 11 bits0 S)=some (a 42 (rep U 5++S)) := by
  exact fillExact 31 11 bits0 S 4158 (by decide +kernel) (by decide +kernel)
theorem rootOverflow0 : run0 table 485 (a 42 (rep U 5++S))=some (big 42 (rep ZB 5++S)) :=
  firstOverflow 42 4
theorem rootSecond0 : run0 table 370 (big 42 (rep ZB 5++S))=some (conf 1 bits1 S) :=
  second0 14 4
theorem rootFill1 : run0 table 2063764291094 (conf 1 bits1 S)=some (a 1015808 (rep U 20++S)) := by
  exact fillExact 1015807 1 bits1 S 2063764291094 (by decide +kernel) (by decide +kernel)
theorem rootOverflow1 : run0 table 8126973 (a 1015808 (rep U 20++S))=
    some (big 1015808 (rep ZB 20++S)) := firstOverflow 1015808 19
theorem rootSecond2 : run0 table 8126501 (big 1015808 (rep ZB 20++S))=
    some (a 0 (U++(rep ZB (338602+1)++(M++(rep ZB (18+1)++S))))) :=
  second2 338602 19

theorem rootMarkedStart : run0 table 2063780550533 ⟨0,[],[]⟩=
    some (a 0 (U++(rep ZB (338602+1)++(M++(rep ZB (18+1)++S))))) := by
  -- Elaborate each join without the enormous numeral-indexed expected type.
  -- Then normalize only the scalar clock, not the symbolic tape or run0.
  have h0 := join0 rootSeed rootFill0
  have h1 := join0 h0 rootOverflow0
  have h2 := join0 h1 rootSecond0
  have h3 := join0 h2 rootFill1
  have h4 := join0 h3 rootOverflow1
  have h5 := join0 h4 rootSecond2
  rw [show 952+4158+485+370+2063764291094+8126973+8126501=2063780550533 by decide +kernel] at h5
  exact h5

/-- All remaining marked phases are finite; the prefix has at most the
    indicated primitive length. The huge word and huge clock remain symbolic. -/
theorem rootBound : ∃ t z, run0 table t ⟨0,[],[]⟩=some z ∧
    (z.q,z.l.headD false)=(4,true) ∧ t+6≤2^677300 := by
  let N := 338623
  let C := 2^N
  let J := 21*(C+1)
  have hc : ∀ k≤N, 2^k≤C := by
    intro k hk
    exact Nat.pow_le_pow_right (by decide) hk
  have hj : 0+(18+2)*(C+1)≤J := by
    change 0+20*(C+1)≤21*(C+1)
    omega
  obtain ⟨t,z,hr,hread,hcap⟩ := finishMarkedOne C J N 18 (338602+1) 0 (by decide) hc hj
  refine ⟨2063780550533+t,z,join0 rootMarkedStart hr,hread,?_⟩
  have hroot := capRootBound N (by decide)
  change 2063780550533+20*phaseCap C J N+6≤2^(2*N+16) at hroot
  have hpow : 2^(2*N+16)≤2^677300 := Nat.pow_le_pow_right (by decide) (by decide)
  change t≤20*phaseCap C J N at hcap
  omega

theorem table_eq : table=fromCodes #[8,6,11,2,17,13,11,21,4,25,2,2] := by
  funext s
  rcases s with ⟨q,b⟩
  have h : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl

theorem onlyMissing (s : Slot) (hs : s≠(4,true)) :
    ∃ mv, table s=some (some mv) := by
  rcases s with ⟨q,b⟩
  have h : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;>
    first | exact ⟨_,rfl⟩ | exact False.elim (hs rfl)

theorem weighted (B : Nat) (hB : 2^677300≤B) (m : Machine)
    (hm : compatible (fromCodes #[8,6,11,2,17,13,11,21,4,25,2,2]) m) : WeightedBound B m := by
  rw [←table_eq] at hm
  obtain ⟨t,z,hr,hread,hcap⟩ := rootBound
  have h1 : t+1+5≤B := by omega
  apply ordinary_weighted B (t+1) h1 m
  exact BB6.Agent48LastHole.decided table (4,true) t (t+1) (by omega) onlyMissing
    (BB6.Agent48LastHole.prefixRead table t z (4,true) hr hread) m hm

#print axioms rootMarkedStart
#print axioms rootBound
#print axioms weighted
end BB6.Agent48E4B2Counter
