import TernarySuffixSource
import DepthFreeTerminal

namespace CascadeFastReturn
open CascadeBitSweep
open BB6.Agent10.DepthFreePrecision

/-- Exact original-source odd level exit as a signed-budget edge. -/
theorem source_depth_free_odd_exit (entry h u m : Nat)
    (hp : SameLevelPath (firstFailIndex entry) entry h m)
    (ho : bitOutcome h=some u)
    (hodd : (h+firstFailIndex h)%2=1) :
    ∃ d D : Nat, OddExit (firstFailIndex entry) (2*entry+5)
      (firstFailIndex u) (2*u+5) (m+1) (oddExitValuation h) d D := by
  let k := firstFailIndex entry
  let t := oddExitValuation h
  let D := deficitAt k h
  have hk := same_level_path_last k entry h m hp
  have hbound := (firstFailIndex_spec h).2
  rw [hk] at hbound hodd
  have hebound := (firstFailIndex_spec entry).2
  change entry+k+5<8*2^k at hebound
  have hDeq : D+h=8*2^k+k := by dsimp [D,deficitAt]; omega
  have hDodd : D%2=1 := by omega
  have hDlo : seam k+2≤D := by simp [seam]; omega
  have hfac : deficitAt k entry=2^m*D := same_level_path_exact_deficit k entry h m hp
  have hentry : deficitAt k entry+entry=8*2^k+k := by dsimp [deficitAt]; omega
  have hpow : 2^(k+4)=16*2^k := by rw [Nat.pow_add]; simp [Nat.mul_comm]
  have hdef : 2*entry+5+2^(m+1)*D=2^(k+4)+seam k := by
    rw [Nat.pow_succ,show (2^m*2)*D=2*(2^m*D) by ac_rfl,←hfac,hpow]
    simp [seam]
    omega
  have hodd' : (h+firstFailIndex h)%2=1 := by rw [hk]; exact hodd
  obtain ⟨d,hdodd,_,_,hy⟩ := source_odd_factor_band h u ho hodd'
  change 2*u+5=3^(t+1)*d at hy
  have hs := odd_level_exit_scaled_eq entry h u m hp ho hodd'
  change 2^(m+t+2)*(2*u+5)=3^(t+1)*((2*entry+5)+(2^(m+1)-1)*(2^(k+4)+seam k)) at hs
  rw [hy] at hs
  have hs' : 3^(t+1)*(2^(m+t+2)*d)=3^(t+1)*((2*entry+5)+(2^(m+1)-1)*(2^(k+4)+seam k)) := by
    rw [←hs]
    ac_rfl
  have hscaled := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hs'
  have hp2 : 2^(m+t+2)=2^(m+1)*(2*2^t) := by
    rw [show m+t+2=(m+1)+(t+1) by omega,Nat.pow_add,
      show 2^(t+1)=2*2^t by rw [Nat.pow_succ,Nat.mul_comm]]
  have hsplit : 2^(m+1)-1+1=2^(m+1) := by
    have hpos : 0<2^(m+1) := Nat.pow_pos (by decide)
    omega
  have hparam : 2*2^t*d+D=2^(k+4)+seam k := by
    apply Nat.eq_of_mul_eq_mul_left (n:=2^(m+1)) (Nat.pow_pos (by decide))
    calc
      2^(m+1)*(2*2^t*d+D)=2^(m+t+2)*d+2^(m+1)*D := by rw [hp2,Nat.mul_add]; ac_rfl
      _ = ((2*entry+5)+(2^(m+1)-1)*(2^(k+4)+seam k))+2^(m+1)*D := by rw [hscaled]
      _ = (2^(m+1)-1)*(2^(k+4)+seam k)+(2^(k+4)+seam k) := by omega
      _ = (2^(m+1)-1+1)*(2^(k+4)+seam k) := by rw [Nat.add_mul,Nat.one_mul]
      _ = _ := by rw [hsplit]
  have hraise := bitOutcome_odd_address_increases h u ho hodd'
  rw [hk] at hraise
  exact ⟨d,D,⟨hraise,by omega,hdodd,hDodd,hDlo,hdef,hparam,hy⟩⟩

/-- Genuine odd source history; weights omit all same-level depths. -/
inductive SourceDepthFreeChain (start : Nat) : Nat → Nat → Nat → Nat → Prop
  | nil : SourceDepthFreeChain start start 0 0 1
  | snoc {entry h u m r V F : Nat}
      (prev : SourceDepthFreeChain start entry r V F)
      (hp : SameLevelPath (firstFailIndex entry) entry h m)
      (ho : bitOutcome h=some u)
      (hodd : (h+firstFailIndex h)%2=1) :
      SourceDepthFreeChain start u (r+1) (V+oddExitValuation h)
        (F*weight (firstFailIndex u) (oddExitValuation h))

theorem source_depth_free_chain {start endH r V F : Nat}
    (hs : SourceDepthFreeChain start endH r V F) :
    Chain (firstFailIndex start) (2*start+5) (firstFailIndex endH) (2*endH+5) F := by
  induction hs with
  | nil => exact Chain.nil
  | snoc prev hp ho hodd ih =>
    obtain ⟨d,D,E⟩ := source_depth_free_odd_exit _ _ _ _ hp ho hodd
    exact Chain.snoc ih E

theorem source_depth_free_weight_bound {start endH r V F : Nat}
    (hs : SourceDepthFreeChain start endH r V F) :
    F≤3^(V+r)*(2*seam (firstFailIndex endH)+1)^r := by
  induction hs with
  | nil => simp
  | @snoc entry h u m r V F prev hp ho hodd ih =>
    have hk := same_level_path_last (firstFailIndex entry) entry h m hp
    have hraise := bitOutcome_odd_address_increases h u ho hodd
    have hseam : 2*seam (firstFailIndex entry)+1≤2*seam (firstFailIndex u)+1 := by
      simp [seam]; omega
    have hpow := Nat.pow_le_pow_left hseam r
    have hprev : F≤3^(V+r)*(2*seam (firstFailIndex u)+1)^r :=
      Nat.le_trans ih (Nat.mul_le_mul_left _ hpow)
    calc
      F*weight (firstFailIndex u) (oddExitValuation h)
        ≤ (3^(V+r)*(2*seam (firstFailIndex u)+1)^r)*weight (firstFailIndex u) (oddExitValuation h) :=
          Nat.mul_le_mul_right _ hprev
      _ = _ := by
        unfold weight
        rw [show V+oddExitValuation h+(r+1)=(V+r)+(oddExitValuation h+1) by omega,
          show 3^((V+r)+(oddExitValuation h+1))=3^(V+r)*3^(oddExitValuation h+1) by rw [Nat.pow_add],
          show (2*seam (firstFailIndex u)+1)^(r+1)=
            (2*seam (firstFailIndex u)+1)^r*(2*seam (firstFailIndex u)+1) by rw [Nat.pow_succ]]
        ac_rfl

private theorem pow3_odd (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

/-- First odd exit from a genuine even entry supplies the initial signed
precision and polynomial residue bounds. -/
theorem source_depth_free_initial (j a entry h u m : Nat)
    (hj : 32≤j+1)
    (ha : firstFailIndex a=j) (hae : bitOutcome a=some entry)
    (heven : (a+j)%2=0) (hentry : firstFailIndex entry=j+1)
    (hpath : SameLevelPath (j+1) entry h m)
    (ho : bitOutcome h=some u) (hodd : (h+(j+1))%2=1) :
    ∃ R : Rep (firstFailIndex u) (2*u+5),
      2^(j+1)≤(j+3)^2*R.A ∧ R.B≤4*(j+3)^2 := by
  obtain ⟨delta,D,P,t,d,hteq,hlo,hhi,hD,hDodd,hP,hfactor,hupper,hraise,hx⟩ :=
    even_parent_odd_source_data_exact j a entry h u m ha hae heven hentry hpath ho hodd
  obtain ⟨prec,b,C,f,e,hprec,hbp,hb3,hbU,hQ,ht,hQlower,hx',hprecEq,hCEq,hbEq,_,_,_,_⟩ :=
    Agent7EvenParentFatal.even_parent_exact_decomposition_with_budget (j+1) delta m D P t d hj
      (by omega) hhi hD hDodd hP hfactor
  have hk := same_level_path_last (j+1) entry h m hpath
  have hodd' : (h+firstFailIndex h)%2=1 := by rw [hk]; exact hodd
  have htval : oddExitValuation h=t := by simp [oddExitValuation,hk,hteq]
  have hL := source_odd_address_cap h u ho hodd'
  rw [hk,htval] at hL
  have htlt : t<2^t := Nat.lt_two_pow_self
  have hL2 : firstFailIndex u≤2*(j+1)+3 := by omega
  have hCodd : C%2=1 := by
    rw [hCEq,Nat.mul_mod,pow3_odd]
    have h2 : (2^(m+2)-1)%2=1 := by
      have hpow : 2^(m+2)=2^(m+1)*2 := by rw [show m+2=m+1+1 by omega,Nat.pow_succ]
      have hpos : 0<2^(m+1) := Nat.pow_pos (by decide)
      rw [hpow]
      omega
    rw [h2]
  have hCpos : 0<C := by omega
  have hC3 : 3∣C := by
    rw [hCEq,Nat.pow_succ]
    exact ⟨3^t*(2^(m+2)-1),by ac_rfl⟩
  have hb3' : (3:Int)∣(b:Int) := by exact_mod_cast hb3
  have hxeq : (2*u+5:Nat)=2^prec*C+b := hx.trans hx'
  have hxeq' : (↑(2*u+5:Nat):Int)=(2:Int)^prec*(C:Int)+(b:Int) := by exact_mod_cast hxeq
  let R : Rep (firstFailIndex u) (2*u+5) :=
    ⟨prec,C,b,by omega,hCpos,hCodd,hC3,hb3',hxeq'⟩
  refine ⟨R,?_,?_⟩
  · simpa [R,Rep.A,show j+1+2=j+3 by omega] using hQlower
  · have hp : (j+3)^2=(j+1)*(j+1)+4*(j+1)+4 := by
      rw [show j+3=j+1+2 by omega,Nat.pow_succ,Nat.pow_one,Nat.add_mul,Nat.mul_add]
      omega
    have hprod := Nat.mul_le_mul (show 3≤j+1 by omega) (show 3≤j+1 by omega)
    have hv : seam (firstFailIndex u)≤(j+3)^2 := by
      simp [seam]
      omega
    change b+seam (firstFailIndex u)≤4*(j+3)^2
    rw [show j+1+2=j+3 by omega] at hbU
    omega

private theorem combine_initial (J A B F G : Nat)
    (hA : 2^J≤(J+2)^2*A) (hB : B≤4*(J+2)^2)
    (hb : A≤(B*F)*G) :
    2^J≤4*(J+2)^4*F*G := by
  calc
    2^J≤(J+2)^2*A := hA
    _≤(J+2)^2*((B*F)*G) := Nat.mul_le_mul_left _ hb
    _≤(J+2)^2*((4*(J+2)^2*F)*G) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hB))
    _ = _ := by
      rw [show (J+2)^4=(J+2)^2*(J+2)^2 by rw [←Nat.pow_add]]
      ac_rfl

/-- Source-level arbitrary-length depth-free budget for a direct fatal gate. -/
theorem source_depth_free_direct_fatal (j a entry h u m endH r V F : Nat)
    (hj : 32≤j+1)
    (ha : firstFailIndex a=j) (hae : bitOutcome a=some entry)
    (heven : (a+j)%2=0) (hentry : firstFailIndex entry=j+1)
    (hpath : SameLevelPath (j+1) entry h m)
    (ho : bitOutcome h=some u) (hodd : (h+(j+1))%2=1)
    (hs : SourceDepthFreeChain u endH r V F) (hf : fatalAt endH) :
    2^(j+1)≤4*(j+3)^4*F*(2*firstFailIndex endH+6) := by
  obtain ⟨R,hA,hB⟩ := source_depth_free_initial j a entry h u m hj ha hae heven hentry hpath ho hodd
  have hb := chain_direct_budget (source_depth_free_chain hs) R (source_ternary_direct_fatal_eq endH hf)
  have hc := combine_initial (j+1) R.A R.B F (seam (firstFailIndex endH)+1)
    (by simpa [show j+1+2=j+3 by omega] using hA) (by simpa [show j+1+2=j+3 by omega] using hB) hb
  simpa [seam,show j+1+2=j+3 by omega,show 2*firstFailIndex endH+5+1=2*firstFailIndex endH+6 by omega] using hc

/-- Same exact budget for a fatal closing even block of any length. -/
theorem source_depth_free_even_fatal (j a entry h u m endH r V F z target n : Nat)
    (hj : 32≤j+1)
    (ha : firstFailIndex a=j) (hae : bitOutcome a=some entry)
    (heven : (a+j)%2=0) (hentry : firstFailIndex entry=j+1)
    (hpath : SameLevelPath (j+1) entry h m)
    (ho : bitOutcome h=some u) (hodd : (h+(j+1))%2=1)
    (hs : SourceDepthFreeChain u endH r V F)
    (htail : SameLevelPath (firstFailIndex endH) endH z n)
    (hz : bitOutcome z=some target)
    (ht : firstFailIndex target=firstFailIndex endH+1) (hf : fatalAt target) :
    2^(j+1)≤4*(j+3)^4*F*(2*firstFailIndex endH+6) := by
  obtain ⟨R,hA,hB⟩ := source_depth_free_initial j a entry h u m hj ha hae heven hentry hpath ho hodd
  have hEq := source_ternary_even_fatal_eq endH z target n htail hz ht hf
  change (2*endH+5)+2^(n+2)*seam (firstFailIndex endH)=2^(firstFailIndex endH+4)+seam (firstFailIndex endH) at hEq
  have hb := chain_even_fatal_budget (source_depth_free_chain hs) R hEq
  have hc := combine_initial (j+1) R.A R.B F (seam (firstFailIndex endH)+1)
    (by simpa [show j+1+2=j+3 by omega] using hA) (by simpa [show j+1+2=j+3 by omega] using hB) hb
  simpa [seam,show j+1+2=j+3 by omega,show 2*firstFailIndex endH+5+1=2*firstFailIndex endH+6 by omega] using hc

/-- Successful closing even exit: either valuation-only precision already
exhausted, or the closing depth itself must consume the residual ratio. -/
theorem source_depth_free_even_return (j a entry h u m endH r V F z target n : Nat)
    (hj : 32≤j+1)
    (ha : firstFailIndex a=j) (hae : bitOutcome a=some entry)
    (heven : (a+j)%2=0) (hentry : firstFailIndex entry=j+1)
    (hpath : SameLevelPath (j+1) entry h m)
    (ho : bitOutcome h=some u) (hodd : (h+(j+1))%2=1)
    (hs : SourceDepthFreeChain u endH r V F)
    (htail : SameLevelPath (firstFailIndex endH) endH z n)
    (hz : bitOutcome z=some target)
    (hzEven : (z+firstFailIndex z)%2=0)
    (ht : firstFailIndex target=firstFailIndex endH+1) :
    2^(j+1)≤4*(j+3)^4*F*(4*firstFailIndex endH+11) ∨
    2^(j+1)≤4*(j+3)^4*F*2^(n+1) := by
  obtain ⟨R,hA,hB⟩ := source_depth_free_initial j a entry h u m hj ha hae heven hentry hpath ho hodd
  obtain ⟨q,hq,hq2,_,heq⟩ := source_ternary_even_exit_deficit_band endH z target n htail hz hzEven ht
  change seam (firstFailIndex endH)<q at hq
  change q≤2*seam (firstFailIndex endH) at hq2
  change (2*endH+5)+2^(n+1)*q=2^(firstFailIndex endH+4)+seam (firstFailIndex endH) at heq
  rcases chain_even_return_budget (source_depth_free_chain hs) R hq hq2 heq with hb|hb
  · left
    have hc := combine_initial (j+1) R.A R.B F (2*seam (firstFailIndex endH)+1)
      (by simpa [show j+1+2=j+3 by omega] using hA) (by simpa [show j+1+2=j+3 by omega] using hB) hb
    simpa [seam,show j+1+2=j+3 by omega,show 2*(2*firstFailIndex endH+5)+1=4*firstFailIndex endH+11 by omega] using hc
  · right
    have hc := combine_initial (j+1) R.A R.B F (2^(n+1))
      (by simpa [show j+1+2=j+3 by omega] using hA) (by simpa [show j+1+2=j+3 by omega] using hB)
      (by simpa only [Nat.mul_comm (2^(n+1)) (R.B*F)] using hb)
    simpa [show j+1+2=j+3 by omega] using hc


/-- The stated all-length fatal inequality, with no same-level depths
in the upper bound. This is the exact original-source theorem. -/
theorem source_depth_free_fatal (j a entry h u m endH r V F : Nat)
    (hj : 32≤j+1)
    (ha : firstFailIndex a=j) (hae : bitOutcome a=some entry)
    (heven : (a+j)%2=0) (hentry : firstFailIndex entry=j+1)
    (hpath : SameLevelPath (j+1) entry h m)
    (ho : bitOutcome h=some u) (hodd : (h+(j+1))%2=1)
    (hs : SourceDepthFreeChain u endH r V F)
    (hf : fatalAt endH ∨ ∃ z target n : Nat,
      SameLevelPath (firstFailIndex endH) endH z n ∧
      bitOutcome z=some target ∧ firstFailIndex target=firstFailIndex endH+1 ∧ fatalAt target) :
    2^(j+1)≤4*(j+3)^4*(2*firstFailIndex endH+6)*3^(V+r)*(4*firstFailIndex endH+11)^r := by
  have hExact : 2^(j+1)≤4*(j+3)^4*F*(2*firstFailIndex endH+6) := by
    rcases hf with hf|⟨z,target,n,hp,hz,ht,hf⟩
    · exact source_depth_free_direct_fatal j a entry h u m endH r V F
        hj ha hae heven hentry hpath ho hodd hs hf
    · exact source_depth_free_even_fatal j a entry h u m endH r V F z target n
        hj ha hae heven hentry hpath ho hodd hs hp hz ht hf
  have hF := source_depth_free_weight_bound hs
  rw [show 2*seam (firstFailIndex endH)+1=4*firstFailIndex endH+11 by simp [seam]; omega] at hF
  calc
    2^(j+1)≤4*(j+3)^4*F*(2*firstFailIndex endH+6) := hExact
    _≤4*(j+3)^4*(3^(V+r)*(4*firstFailIndex endH+11)^r)*(2*firstFailIndex endH+6) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hF)
    _ = _ := by ac_rfl

#print axioms source_depth_free_fatal
#print axioms source_depth_free_odd_exit
#print axioms source_depth_free_chain
#print axioms source_depth_free_weight_bound
#print axioms source_depth_free_initial
#print axioms source_depth_free_direct_fatal
#print axioms source_depth_free_even_fatal
#print axioms source_depth_free_even_return
end CascadeFastReturn
