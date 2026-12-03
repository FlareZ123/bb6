import H081CarrierSingleEmit
import H081AffineCover

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- Stable contractions preserve exactly one emitted mark. Its position
may move arbitrarily far right, but the absorbed suffix indices q,r
do not change. At the odd exit the remaining triple is explicitly
reducible if its first run is odd or middle run is one mod four. -/
theorem stable_single_emit_normalizes (C : Nat) (F : List Bool) (p q r : Nat)
    (hx : StableAbsorbExit C) (hf : SingleEmit F p q r) (hC : 4≤C)
    (hmass : 100≤4*C+12+2*F.length) :
    ∃ t A B D, 0<t ∧ LiveAt t (carrierState C .stable F) (sect [] 1 [A,B,D]) ∧
      ((A%2=1 ∨ B%4=1) →
        ∃ u a b, 0<u ∧ BalancedPair a b ∧ LiveAt u (sect [] 1 [A,B,D]) (sect [] 1 [a,b])) := by
  induction hx generalizing F p with
  | done C hc => exact stable_single_emit_exit C F p q r hf hc hC hmass
  | step C h6 hc hx ih =>
    let s := C/2
    let G := List.replicate (s-2) false ++ true::F
    have hs : 2≤s := by omega
    have hs' : s%2=1 := by omega
    have hc' : C=2*s := by omega
    have he : (3*s+CarrierKind.stable.d/2)%2=0 := by simp [CarrierKind.d]; omega
    obtain ⟨t,ht,h1⟩ := carrier_contract s .stable F hs he
    have hh : (3*s+CarrierKind.stable.d/2)/2=(3*C+6)/4 := by simp [CarrierKind.d]; omega
    rw [← hc',hh] at h1
    have hG : SingleEmit G (p+(s-1)/2) q r := single_emit_insert_stable s F p q r hs hs' hf
    have hmass' : 100≤4*((3*C+6)/4)+12+2*G.length := by
      simp only [G,List.length_append,List.length_replicate,List.length_cons]
      omega
    obtain ⟨u,A,B,D,hu,h2,hret⟩ := ih G (p+(s-1)/2) hG (by omega) hmass'
    exact ⟨t+u,A,B,D,by omega,live_join h1 h2,hret⟩

/-- Exclude all four newly proved modular families from the remaining
rooted obligation. -/
def ResidualBalancedClosureEvenSix : Prop :=
  ∀ n m, BalancedPair n m → n%2=0 → m%4≠0 →
    (m%4≠1 ∨ ((m-1)/4+n/4)%2≠1) → m%16≠14 →
    (m%16≠6 ∨ (n/4)%2≠1) →
    (n%4≠0 ∨ m%4≠1 ∨ ((m-1)/4+n/4)%4≠0) →
    (m%16≠6 ∨ (13*(m/16)+6+3*(n/4+n%4/2))%4≠1) →
    Affine.PairReturn n m

theorem residual_triple_of_even_six (hc : ResidualBalancedClosureEvenSix) : ResidualBalancedClosureTriple := by
  intro n m hb hn hm ha h14 h6 htr
  by_cases hm6 : m%16=6
  · by_cases hB : (13*(m/16)+6+3*(n/4+n%4/2))%4=1
    · have hv : (n/4)%2=0 := by rcases h6 with h|h <;> omega
      exact balanced_bottom_six_even_one n m hb hn hm6 hv hB
    · exact hc n m hb hn hm ha h14 h6 htr (Or.inr hB)
  · exact hc n m hb hn hm ha h14 h6 htr (Or.inl hm6)

theorem never_of_residual_even_six (hc : ResidualBalancedClosureEvenSix)
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_residual_triple (residual_triple_of_even_six hc) m hm

/-- An affine partial partition and all direct modular families may be
combined without repeating the source machine proof. -/
theorem never_of_modular_affine_uncovered (t : Affine.CoverTree)
    (ht : t.check Affine.rootCell=true)
    (hc : ∀ n m, BalancedPair n m → n%2=0 → m%4≠0 →
      (m%4≠1 ∨ ((m-1)/4+n/4)%2≠1) → m%16≠14 →
      (m%16≠6 ∨ (n/4)%2≠1) →
      (n%4≠0 ∨ m%4≠1 ∨ ((m-1)/4+n/4)%4≠0) →
      (m%16≠6 ∨ (13*(m/16)+6+3*(n/4+n%4/2))%4≠1) →
      t.covered (n-23) ((m-21)/3)=false → Affine.PairReturn n m)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_residual_even_six _ m hm
  intro n m hb hn hm4 ha h14 h6 htr hB
  cases he : t.covered (n-23) ((m-21)/3)
  · exact hc n m hb hn hm4 ha h14 h6 htr hB he
  · exact Affine.root_covered_return t ht n m hb he

#print axioms stable_single_emit_normalizes
#print axioms never_of_modular_affine_uncovered
end BB6Coverage.Agent47H081
