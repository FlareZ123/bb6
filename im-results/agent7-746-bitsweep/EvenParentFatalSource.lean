import SweepNoEvenEvenFatal
import EvenParentFatalDecomposition

namespace CascadeFastReturn
open CascadeBitSweep

/-- Exact arithmetic extracted from a genuine even entry and odd reset. -/
theorem even_parent_odd_source_data_exact (j a entry h u m : Nat)
    (ha : firstFailIndex a=j) (hae : bitOutcome a=some entry)
    (heven : (a+j)%2=0) (hentry : firstFailIndex entry=j+1)
    (hpath : SameLevelPath (j+1) entry h m)
    (ho : bitOutcome h=some u) (hodd : (h+(j+1))%2=1) :
    ∃ delta D P t d : Nat,
      t=(stripTwos (4*2^(j+1)+(h+(j+1))/2+3)).1 ∧
      j+4≤delta ∧ delta≤2*(j+1)+4 ∧
      2^((j+1)+2)+delta=2^m*D ∧ D%2=1 ∧
      2*P+D=2^((j+1)+4)+2*(j+1)+5 ∧
      P=2^t*d ∧ P≤8*2^(j+1) ∧
      j+2≤firstFailIndex u ∧ 2*u+5=3^(t+1)*d := by
  let K := j+1
  have hk : firstFailIndex h=K := same_level_path_last K entry h m hpath
  obtain ⟨delta,hlo,hhi,hdef⟩ :=
    even_level_entry_deficit_band j a entry ha hae heven hentry
  have hfac := same_level_path_exact_deficit K entry h m hpath
  let D := deficitAt K h
  have hD : 2^(K+2)+delta=2^m*D := by
    change deficitAt K entry=2^m*D at hfac
    have hEq : K+2=j+3 := by rfl
    rw [hEq,←hdef]
    exact hfac
  have hbound := (firstFailIndex_spec h).2
  rw [hk] at hbound
  have hDeq : D+h=8*2^K+K := by dsimp [D,deficitAt]; omega
  have hDodd : D%2=1 := by omega
  let P := 4*2^K+(h+K)/2+3
  let t := (stripTwos P).1
  let d := (stripTwos P).2
  have hp4 : 2^(K+4)=16*2^K := by rw [Nat.pow_add]; simp [Nat.mul_comm]
  have hP : 2*P+D=2^(K+4)+2*K+5 := by
    rw [hp4]
    dsimp [P]
    omega
  have hPupper : P≤8*2^K := by dsimp [P]; omega
  have hPpos : 0<P := by dsimp [P]; omega
  have hfactor : P=2^t*d := (stripTwos_spec P hPpos).1
  have hdodd : d%2=1 := (stripTwos_spec P hPpos).2
  have hP7 : 7≤2^t*d := by
    rw [←hfactor]
    dsimp [P]
    have hp : 1≤2^K := Nat.one_le_pow K 2 (by decide)
    omega
  have hnot : h+K+4≠4*2^K := by
    intro hf
    have hn : bitOutcome h=none := by simp [bitOutcome,hk,hf]
    rw [hn] at ho
    cases ho
  have hpar : (h+K)%2≠0 := by omega
  have hu : u=(3^(t+1)*d-5)/2 := by
    simp [bitOutcome,hk,hnot,hpar,P,t,d] at ho
    exact ho.symm
  have hxeq : 2*u+5=3^(t+1)*d := by
    rw [hu]
    exact CascadeResetInverse.odd_output_equation t d hdodd hP7
  have hraise := bitOutcome_odd_address_increases h u ho (by rw [hk]; exact hodd)
  rw [hk] at hraise
  exact ⟨delta,D,P,t,d,rfl,hlo,by omega,hD,hDodd,hP,hfactor,hPupper,by omega,hxeq⟩

theorem even_parent_odd_source_data (j a entry h u m : Nat)
    (ha : firstFailIndex a=j) (hae : bitOutcome a=some entry)
    (heven : (a+j)%2=0) (hentry : firstFailIndex entry=j+1)
    (hpath : SameLevelPath (j+1) entry h m)
    (ho : bitOutcome h=some u) (hodd : (h+(j+1))%2=1) :
    ∃ delta D P t d : Nat,
      j+4≤delta ∧ delta≤2*(j+1)+4 ∧
      2^((j+1)+2)+delta=2^m*D ∧ D%2=1 ∧
      2*P+D=2^((j+1)+4)+2*(j+1)+5 ∧
      P=2^t*d ∧ P≤8*2^(j+1) ∧
      j+2≤firstFailIndex u ∧ 2*u+5=3^(t+1)*d := by
  obtain ⟨delta,D,P,t,d,_,hlo,hhi,hD,hDodd,hP,hfactor,hupper,hraise,hx⟩ :=
    even_parent_odd_source_data_exact j a entry h u m ha hae heven hentry hpath ho hodd
  exact ⟨delta,D,P,t,d,hlo,hhi,hD,hDodd,hP,hfactor,hupper,hraise,hx⟩

/-- Every same-level depth and outgoing valuation, directly on the source. -/
theorem even_parent_odd_no_direct_fatal (j a entry h u m : Nat)
    (hj : 32≤j+1)
    (ha : firstFailIndex a=j) (hae : bitOutcome a=some entry)
    (heven : (a+j)%2=0) (hentry : firstFailIndex entry=j+1)
    (hpath : SameLevelPath (j+1) entry h m)
    (ho : bitOutcome h=some u) (hodd : (h+(j+1))%2=1)
    (hf : fatalAt u) : False := by
  obtain ⟨delta,D,P,t,d,hlo,hhi,hD,hDodd,hP,hfactor,hupper,hraise,hx⟩ :=
    even_parent_odd_source_data j a entry h u m ha hae heven hentry hpath ho hodd
  let n := firstFailIndex u
  have hp : 2^(n+3)=8*2^n := by rw [Nat.pow_add]; simp [Nat.mul_comm]
  have hfEq : 3^(t+1)*d+2*n+3=2^(n+3) := by
    rw [←hx,hp]
    change u+n+4=4*2^n at hf
    omega
  exact Agent7EvenParentFatal.even_parent_no_direct (j+1) delta m D P t d n
    hj (by omega) hhi hD hDodd hP hfactor hupper (by omega) hfEq

/-- An adjacent even fatal exit after any same-level path is impossible. -/
theorem even_parent_odd_no_even_fatal (j a entry h u m z v r : Nat)
    (hj : 32≤j+1)
    (ha : firstFailIndex a=j) (hae : bitOutcome a=some entry)
    (heven : (a+j)%2=0) (hentry : firstFailIndex entry=j+1)
    (hpath : SameLevelPath (j+1) entry h m)
    (ho : bitOutcome h=some u) (hodd : (h+(j+1))%2=1)
    (htail : SameLevelPath (firstFailIndex u) u z r)
    (hz : bitOutcome z=some v)
    (hv : firstFailIndex v=firstFailIndex u+1) (hf : fatalAt v) : False := by
  obtain ⟨delta,D,P,t,d,hlo,hhi,hD,hDodd,hP,hfactor,hupper,hraise,hx⟩ :=
    even_parent_odd_source_data j a entry h u m ha hae heven hentry hpath ho hodd
  let L := firstFailIndex u
  have hd := adjacent_fatal_after_same_level_path L u z v r htail hz hv hf
  have hbound := (firstFailIndex_spec u).2
  change u+L+5<8*2^L at hbound
  have hdEq : u+2^r*(4*L+10)=8*2^L+L := by
    dsimp [deficitAt] at hd
    omega
  have hp3 : 2^(L+3)=8*2^L := by rw [Nat.pow_add]; simp [Nat.mul_comm]
  have hp4 : 2^(L+4)=16*2^L := by rw [Nat.pow_add]; simp [Nat.mul_comm]
  have hG : 2^(L+3)≤3^(t+1)*d+2*L+3 := by
    rw [←hx,hp3]
    have hl := firstFailIndex_low u
    change 4*2^L≤u+L+4 at hl
    omega
  have hscale : 2^(r+2)*(2*L+5)=2*(2^r*(4*L+10)) := by
    rw [Nat.pow_add,show (2:Nat)^2=4 by decide,show 4*L+10=2*(2*L+5) by omega]
    rw [show (4:Nat)=2*2 by decide]
    ac_rfl
  have hfEq : 3^(t+1)*d+2^(r+2)*(2*L+5)=2^(L+4)+(2*L+5) := by
    rw [←hx,hscale,hp4]
    omega
  exact Agent7EvenParentFatal.even_parent_no_even_tail (j+1) delta m D P t d L (r+2)
    hj (by omega) hhi hD hDodd hP hfactor hupper (by omega) hG hfEq

#print axioms even_parent_odd_source_data
#print axioms even_parent_odd_no_direct_fatal
#print axioms even_parent_odd_no_even_fatal
end CascadeFastReturn
