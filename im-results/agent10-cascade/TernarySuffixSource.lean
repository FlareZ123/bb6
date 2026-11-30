import OddStreakSource
import TernarySuffixBudget

namespace CascadeFastReturn
open CascadeBitSweep

private theorem nat_le_pow_two (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem pow_three_le_four (n : Nat) : 3^n≤4^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.pow_succ]; omega

/-- The exact outgoing odd valuation, odd factor and full strict source band. -/
theorem source_odd_factor_band (h u : Nat)
    (ho : bitOutcome h=some u)
    (hodd : (h+firstFailIndex h)%2=1) :
    let k := firstFailIndex h
    let t := oddExitValuation h
    ∃ d : Nat, d%2=1 ∧ 6*2^k+1≤2^t*d ∧ 2^t*d≤8*2^k-1 ∧
      2*u+5=3^(t+1)*d := by
  let k := firstFailIndex h
  let P := 4*2^k+(h+k)/2+3
  let t := (stripTwos P).1
  let d := (stripTwos P).2
  have ht : oddExitValuation h=t := rfl
  have hlow : 4*2^k≤h+k+4 := firstFailIndex_low h
  have hhigh : h+k+5<8*2^k := (firstFailIndex_spec h).2
  have hp : 1≤2^k := Nat.one_le_pow k 2 (by decide)
  have hpos : 0<P := by dsimp [P]; omega
  have hfactor : P=2^t*d := (stripTwos_spec P hpos).1
  have hdodd : d%2=1 := (stripTwos_spec P hpos).2
  change (h+k)%2=1 at hodd
  have hPlo : 6*2^k+1≤P := by dsimp [P]; omega
  have hPhi : P≤8*2^k-1 := by dsimp [P]; omega
  have hP7 : 7≤2^t*d := by omega
  have hnot : h+k+4≠4*2^k := by
    intro hf
    have hn : bitOutcome h=none := by simp [bitOutcome, show firstFailIndex h=k from rfl,hf]
    rw [hn] at ho
    cases ho
  have hpar : (h+k)%2≠0 := by omega
  have hu : u=(3^(t+1)*d-5)/2 := by
    simp [bitOutcome, show firstFailIndex h=k from rfl,hnot,hpar] at ho
    exact ho.symm
  have hxeq : 2*u+5=3^(t+1)*d := by
    rw [hu]
    exact CascadeResetInverse.odd_output_equation t d hdodd hP7
  change ∃ d, d%2=1 ∧ 6*2^k+1≤2^(oddExitValuation h)*d ∧
    2^(oddExitValuation h)*d≤8*2^k-1 ∧ 2*u+5=3^(oddExitValuation h+1)*d
  rw [ht]
  exact ⟨d,hdodd,by omega,by omega,hxeq⟩

/-- All genuine odd exits raise the address by at most t+2. -/
theorem source_odd_address_cap (h u : Nat)
    (ho : bitOutcome h=some u)
    (hodd : (h+firstFailIndex h)%2=1) :
    firstFailIndex u≤firstFailIndex h+oddExitValuation h+2 := by
  let k := firstFailIndex h
  let t := oddExitValuation h
  obtain ⟨d,hdodd,hlo,hhi,heq⟩ := source_odd_factor_band h u ho hodd
  change 2^t*d≤8*2^k-1 at hhi
  change 2*u+5=3^(t+1)*d at heq
  have hp : 0<2^k := Nat.pow_pos (by decide)
  have hq : 0<2^t := Nat.pow_pos (by decide)
  have h4 : 4^t=2^t*2^t := by rw [show (4:Nat)=2*2 by decide,Nat.mul_pow]
  have h3 : 3^(t+1)≤3*(2^t*2^t) := by
    rw [Nat.pow_succ,←h4,Nat.mul_comm 3 (4^t)]
    exact Nat.mul_le_mul_right 3 (pow_three_le_four t)
  have hxs : 2*u+5≤3*(2^t*2^t)*d := by
    rw [heq]
    exact Nat.mul_le_mul_right d h3
  have hstrict : 2^t*d<8*2^k := by omega
  have hprod := Nat.mul_lt_mul_of_pos_left hstrict (show 0<3*2^t by exact Nat.mul_pos (by decide) hq)
  have hbig : 2*u+5<24*2^(k+t) := by
    calc
      _ ≤ 3*(2^t*2^t)*d := hxs
      _ = (3*2^t)*(2^t*d) := by ac_rfl
      _ < (3*2^t)*(8*2^k) := hprod
      _ = 24*2^(k+t) := by rw [Nat.pow_add,show (24:Nat)=3*8 by decide]; ac_rfl
  change firstFailIndex u≤k+t+2
  by_cases hb : k+t+2<firstFailIndex u
  · have hprior := (firstFailIndex_spec u).1 (k+t+2) hb
    have hpow : 8*2^(k+t+2)=32*2^(k+t) := by
      rw [Nat.pow_add,show (2:Nat)^2=4 by decide]; omega
    rw [hpow] at hprior
    have hlin := nat_le_pow_two (k+t)
    omega
  · omega

/-- The genuine odd factor is strictly between six and eight times the dyadic
    scale, so its two-adic valuation cannot exceed the old address. -/
theorem source_odd_valuation_cap (h u : Nat)
    (ho : bitOutcome h=some u)
    (hodd : (h+firstFailIndex h)%2=1) :
    oddExitValuation h≤firstFailIndex h := by
  let k := firstFailIndex h
  let t := oddExitValuation h
  obtain ⟨d,hdodd,hlo,hhi,_⟩ := source_odd_factor_band h u ho hodd
  change 6*2^k+1≤2^t*d at hlo
  change 2^t*d≤8*2^k-1 at hhi
  change t≤k
  by_cases hb : k<t
  · have ht : t=k+1+(t-(k+1)) := by omega
    have he : 2^t*d=(2^k)*(2*(2^(t-(k+1))*d)) := by
      calc
        2^t*d = 2^(k+1+(t-(k+1)))*d := congrArg (fun a : Nat => 2^a*d) ht
        _ = _ := by rw [Nat.pow_add,Nat.pow_succ]; ac_rfl
    rw [he] at hlo hhi
    let q := 2^(t-(k+1))*d
    change 6*2^k+1≤2^k*(2*q) at hlo
    change 2^k*(2*q)≤8*2^k-1 at hhi
    by_cases hq : q≤3
    · have hh := Nat.mul_le_mul_left (2^k) (show 2*q≤6 by omega)
      omega
    · have hh := Nat.mul_le_mul_left (2^k) (show 8≤2*q by omega)
      omega
  · omega

/-- Source-exact scaling across an even level exit and its entire preceding
    same-level path, without estimating the path length. -/
theorem source_even_exit_scaled_eq (entry h u m : Nat)
    (hp : SameLevelPath (firstFailIndex entry) entry h m)
    (ho : bitOutcome h=some u)
    (heven : (h+firstFailIndex h)%2=0) :
    let k := firstFailIndex entry
    2^(m+1)*(2*u+5) = (2*entry+5)+(2^(m+1)-1)*CascadeTernaryBudget.Q k := by
  let k := firstFailIndex entry
  have hk := same_level_path_last k entry h m hp
  have hpath := same_level_path_exact_deficit k entry h m hp
  have heven' : (h+k)%2=0 := by simpa only [hk] using heven
  have hlast := bitOutcome_even_deficit_halves h k u hk heven' ho
  have hehigh : entry+k+5<8*2^k := (firstFailIndex_spec entry).2
  have huhigh : u+3≤8*2^k := by simpa only [hk] using even_edge_below_eight h u ho heven
  let D0 := deficitAt k entry
  let Du := deficitAt k u
  have hD : D0=2^(m+1)*Du := by
    change D0=2^m*deficitAt k h at hpath
    rw [hpath,hlast,Nat.pow_succ]
    ac_rfl
  have hpow : 2^(k+4)=16*2^k := by rw [Nat.pow_add,show (2:Nat)^4=16 by decide,Nat.mul_comm]
  have hQ0 : 2*D0+(2*entry+5)=CascadeTernaryBudget.Q k := by
    dsimp [D0,deficitAt,CascadeTernaryBudget.Q,CascadeTernaryBudget.v]
    rw [hpow]; omega
  have hQu : 2*Du+(2*u+5)=CascadeTernaryBudget.Q k := by
    dsimp [Du,deficitAt,CascadeTernaryBudget.Q,CascadeTernaryBudget.v]
    rw [hpow]; omega
  have heq := congrArg (fun z : Nat => 2^(m+1)*z) hQu
  simp only [Nat.mul_add] at heq
  have hDscale : 2^(m+1)*(2*Du)=2*D0 := by rw [hD]; ac_rfl
  rw [hDscale] at heq
  have hpos : 1≤2^(m+1) := Nat.one_le_pow _ 2 (by decide)
  have hsplit : 2^(m+1)*CascadeTernaryBudget.Q k =
      (2^(m+1)-1)*CascadeTernaryBudget.Q k+CascadeTernaryBudget.Q k := by
    calc
      2^(m+1)*CascadeTernaryBudget.Q k = ((2^(m+1)-1)+1)*CascadeTernaryBudget.Q k :=
        congrArg (fun a : Nat => a*CascadeTernaryBudget.Q k) (by omega)
      _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  rw [hsplit] at heq
  change 2^(m+1)*(2*u+5)=(2*entry+5)+(2^(m+1)-1)*CascadeTernaryBudget.Q k
  rw [Nat.mul_add]
  omega

/-- Exact narrow deficit band of every genuine even level exit, not only a
    fatal even exit. The entire preceding same-level run remains unbounded. -/
theorem source_ternary_even_exit_deficit_band (entry h u m : Nat)
    (hp : SameLevelPath (firstFailIndex entry) entry h m)
    (ho : bitOutcome h=some u)
    (heven : (h+firstFailIndex h)%2=0)
    (hlevel : firstFailIndex u=firstFailIndex entry+1) :
    let k := firstFailIndex entry
    ∃ q : Nat, CascadeTernaryBudget.v k < q ∧
      q ≤ 2*CascadeTernaryBudget.v k ∧ q%2=0 ∧
      (2*entry+5)+2^(m+1)*q=CascadeTernaryBudget.Q k := by
  let k := firstFailIndex entry
  have hk := same_level_path_last k entry h m hp
  have heven' : (h+k)%2=0 := by simpa only [hk] using heven
  have hlast := bitOutcome_even_deficit_halves h k u hk heven' ho
  have hpath := same_level_path_exact_deficit k entry h m hp
  have hpre := (firstFailIndex_spec h).2
  rw [hk] at hpre
  have hentry := (firstFailIndex_spec entry).2
  change entry+k+5<8*2^k at hentry
  have hpost := even_edge_below_eight h u ho heven
  rw [hk] at hpost
  have hlow := firstFailIndex_low u
  rw [hlevel] at hlow
  change 4*2^(k+1)≤u+(k+1)+4 at hlow
  rw [Nat.pow_succ] at hlow
  let D0 := deficitAt k entry
  let D := deficitAt k u
  have hpreD : deficitAt k h+h=8*2^k+k := by
    dsimp [deficitAt]; omega
  have hpostD : D+u=8*2^k+k := by
    dsimp [D,deficitAt]; omega
  have hD : D0=2^(m+1)*D := by
    change D0=2^m*deficitAt k h at hpath
    rw [hpath,hlast,Nat.pow_succ]
    ac_rfl
  have hqlo : CascadeTernaryBudget.v k<2*D := by
    change 2*k+5<2*D
    change deficitAt k h=2*D at hlast
    omega
  have hqhi : 2*D≤2*CascadeTernaryBudget.v k := by
    change 2*D≤2*(2*k+5)
    omega
  have hpow : 2^(k+4)=16*2^k := by
    rw [Nat.pow_add,show (2:Nat)^4=16 by decide,Nat.mul_comm]
  have hD0eq : 2*D0+(2*entry+5)=CascadeTernaryBudget.Q k := by
    dsimp [D0,deficitAt,CascadeTernaryBudget.Q,CascadeTernaryBudget.v]
    rw [hpow]; omega
  have hscale : 2^(m+1)*(2*D)=2*D0 := by rw [hD]; ac_rfl
  refine ⟨2*D,hqlo,hqhi,by omega,?_⟩
  change (2*entry+5)+2^(m+1)*(2*D)=CascadeTernaryBudget.Q k
  calc
    _ = 2*D0+(2*entry+5) := by rw [hscale]; ac_rfl
    _ = _ := hD0eq

/-- Every successful even level exit has exactly the abstract exit equation. -/
theorem source_even_budget_exit (entry h u m : Nat)
    (hp : SameLevelPath (firstFailIndex entry) entry h m)
    (ho : bitOutcome h=some u)
    (heven : (h+firstFailIndex h)%2=0)
    (hlevel : firstFailIndex u=firstFailIndex entry+1) :
    CascadeTernaryBudget.Exit (firstFailIndex entry) (2*entry+5)
      (firstFailIndex u) (2*u+5) (m+1) 0 := by
  constructor
  · omega
  · omega
  · omega
  · simpa using source_even_exit_scaled_eq entry h u m hp ho heven

/-- Every successful odd level exit has exactly the abstract exit equation. -/
theorem source_odd_budget_exit (entry h u m : Nat)
    (hp : SameLevelPath (firstFailIndex entry) entry h m)
    (ho : bitOutcome h=some u)
    (hodd : (h+firstFailIndex h)%2=1) :
    CascadeTernaryBudget.Exit (firstFailIndex entry) (2*entry+5)
      (firstFailIndex u) (2*u+5) (m+1) (oddExitValuation h+1) := by
  have hk := same_level_path_last (firstFailIndex entry) entry h m hp
  have hgrow := bitOutcome_odd_address_increases h u ho hodd
  have hcap := source_odd_address_cap h u ho hodd
  constructor
  · omega
  · omega
  · omega
  · have heq := odd_level_exit_scaled_eq entry h u m hp ho hodd
    dsimp [CascadeTernaryBudget.Q,CascadeTernaryBudget.v] at heq ⊢
    rw [show m+1+(oddExitValuation h+1)=m+oddExitValuation h+2 by omega]
    exact heq

/-- Authentic source chains of completed level exits with both reset types. -/
inductive SourceTernaryChain (start : Nat) : Nat → Nat → Nat → Prop where
  | nil : SourceTernaryChain start start 0 0
  | even {entry h u m N S : Nat}
      (prev : SourceTernaryChain start entry N S)
      (hp : SameLevelPath (firstFailIndex entry) entry h m)
      (ho : bitOutcome h=some u)
      (heven : (h+firstFailIndex h)%2=0)
      (hlevel : firstFailIndex u=firstFailIndex entry+1) :
      SourceTernaryChain start u (N+(m+1)) S
  | odd {entry h u m N S : Nat}
      (prev : SourceTernaryChain start entry N S)
      (hp : SameLevelPath (firstFailIndex entry) entry h m)
      (ho : bitOutcome h=some u)
      (hodd : (h+firstFailIndex h)%2=1) :
      SourceTernaryChain start u (N+(m+1)) (S+(oddExitValuation h+1))

theorem source_ternary_chain {start endH N S : Nat}
    (hs : SourceTernaryChain start endH N S) :
    CascadeTernaryBudget.Chain (firstFailIndex start) (2*start+5)
      (firstFailIndex endH) (2*endH+5) N S := by
  induction hs with
  | nil => exact CascadeTernaryBudget.Chain.nil
  | even prev hp ho heven hlevel ih =>
    simpa using CascadeTernaryBudget.Chain.snoc ih (source_even_budget_exit _ _ _ _ hp ho heven hlevel)
  | odd prev hp ho hodd ih =>
    exact CascadeTernaryBudget.Chain.snoc ih (source_odd_budget_exit _ _ _ _ hp ho hodd)

/-- The aggregate envelope on a source chain following a genuine odd reset,
    with the odd factor, strict band, valuation cap and starting equation. -/
theorem source_odd_suffix_envelope {h start endH N S : Nat}
    (ho : bitOutcome h=some start)
    (hodd : (h+firstFailIndex h)%2=1)
    (hs : SourceTernaryChain start endH N S) :
    let J := firstFailIndex h
    let t := oddExitValuation h
    let K := firstFailIndex start
    let k := firstFailIndex endH
    ∃ d B C, d%2=1 ∧ 6*2^J+1≤2^t*d ∧ 2^t*d≤8*2^J-1 ∧ t≤J ∧ J<K ∧ K≤J+t+2 ∧
      CascadeTernaryBudget.Envelope K (t+1) d k (2*endH+5) N S B C := by
  obtain ⟨d,hdodd,hlo,hhi,heq⟩ := source_odd_factor_band h start ho hodd
  have hchain := source_ternary_chain hs
  rw [heq, Nat.mul_comm (3^(oddExitValuation h+1)) d] at hchain
  obtain ⟨B,C,henv⟩ := CascadeTernaryBudget.chain_envelope _ _ _ _ _ _ _ hchain
  exact ⟨d,B,C,hdodd,hlo,hhi,source_odd_valuation_cap h start ho hodd,
    bitOutcome_odd_address_increases h start ho hodd,source_odd_address_cap h start ho hodd,henv⟩

/-- Direct source fatality gives exactly the direct affine fatal equation. -/
theorem source_ternary_direct_fatal_eq (h : Nat) (hf : fatalAt h) :
    (2*h+5)+(2*firstFailIndex h+3)=2^(firstFailIndex h+3) := by
  let k := firstFailIndex h
  have hp : 2^(k+3)=8*2^k := by rw [Nat.pow_add,show (2:Nat)^3=8 by decide,Nat.mul_comm]
  change h+k+4=4*2^k at hf
  change (2*h+5)+(2*k+3)=2^(k+3)
  rw [hp]; omega

/-- Exact source terminal-even equation, with arbitrary final same-level depth. -/
theorem source_ternary_even_fatal_eq (entry z u r : Nat)
    (htail : SameLevelPath (firstFailIndex entry) entry z r)
    (hz : bitOutcome z=some u)
    (hu : firstFailIndex u=firstFailIndex entry+1)
    (hf : fatalAt u) :
    (2*entry+5)+2^(r+2)*CascadeTernaryBudget.v (firstFailIndex entry)=
      CascadeTernaryBudget.Q (firstFailIndex entry) := by
  let L := firstFailIndex entry
  have hd := adjacent_fatal_after_same_level_path L entry z u r htail hz hu hf
  have hbound := (firstFailIndex_spec entry).2
  change entry+L+5<8*2^L at hbound
  have hdEq : entry+2^r*(4*L+10)=8*2^L+L := by
    dsimp [deficitAt] at hd
    omega
  have hp4 : 2^(L+4)=16*2^L := by rw [Nat.pow_add,show (2:Nat)^4=16 by decide,Nat.mul_comm]
  have hscale : 2^(r+2)*(2*L+5)=2*(2^r*(4*L+10)) := by
    rw [Nat.pow_add,show (2:Nat)^2=4 by decide,show 4*L+10=2*(2*L+5) by omega]
    rw [show (4:Nat)=2*2 by decide]
    ac_rfl
  change (2*entry+5)+2^(r+2)*(2*L+5)=2^(L+4)+(2*L+5)
  rw [hscale,hp4]; omega

#print axioms source_odd_factor_band
#print axioms source_odd_address_cap
#print axioms source_odd_valuation_cap
#print axioms source_even_exit_scaled_eq
#print axioms source_ternary_even_exit_deficit_band
#print axioms source_odd_suffix_envelope
#print axioms source_ternary_direct_fatal_eq
#print axioms source_ternary_even_fatal_eq
end CascadeFastReturn
