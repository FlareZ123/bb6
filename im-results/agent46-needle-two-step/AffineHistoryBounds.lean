import AffineNoException
import GenericHistory

namespace BB6.Agent46.AffineThreeAdic
open NeedleRotation NeedleRotation.Asymmetric

private theorem denominator_le_five (m : Nat) (hm : 0<m) : 2^m+3≤5^m := by
  obtain ⟨k,rfl⟩ : ∃ k, m=k+1 := ⟨m-1,by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ 2 (k+1),Nat.pow_succ 5 (k+1)]
    omega

/-- Coefficient growth bounded by the cumulative binary valuation, for every
    genuine finite inverse history, independently of its number of edges. -/
theorem history_height (a P b L x : Nat) (d : Int) (h : AffineNode a P b L x d) :
    L≤5^x ∧ d.natAbs≤3*x*L := by
  induction h with
  | root b hb => simp
  | @step b L x d h q w he ih =>
    obtain ⟨hL,hd⟩:=ih
    let m:=w+1
    have hm : 0<m := by dsimp [m]; omega
    have hD := denominator_le_five m hm
    have hL' : L*(2^m+3)≤5^(x+m) := by
      rw [Nat.pow_add 5 x m]
      exact Nat.mul_le_mul hL hD
    have hC : (d+(L:Int)*(5-2*(m:Int))).natAbs≤3*(x+m)*L := by
      have hs:=Int.natAbs_add_le d ((L:Int)*(5-2*(m:Int)))
      rw [Int.natAbs_mul,Int.natAbs_natCast] at hs
      have hlin : (5-2*(m:Int)).natAbs≤3*m := by omega
      have hp:=Nat.mul_le_mul_left L hlin
      have hrew : 3*(x+m)*L=3*x*L+L*(3*m) := by grind
      omega
    refine ⟨hL',?_⟩
    change ((2:Int)^m*(d+(L:Int)*(5-2*(m:Int)))).natAbs≤3*(x+m)*(L*(2^m+3))
    rw [Int.natAbs_mul,Int.natAbs_pow]
    change 2^m*(d+(L:Int)*(5-2*(m:Int))).natAbs≤3*(x+m)*(L*(2^m+3))
    calc
      _ ≤ 2^m*(3*(x+m)*L) := Nat.mul_le_mul_left _ hC
      _ ≤ (2^m+3)*(3*(x+m)*L) := Nat.mul_le_mul_right _ (by omega)
      _ = 3*(x+m)*(L*(2^m+3)) := by grind

/-- Incoming denominator index cannot exceed the physical exponent bound. -/
theorem edge_index_lt (b q w M : Nat) (he : inverseEdge b q w) (hb : b<2^M) : w+1<M := by
  have hE := edge_eq b q w he
  have hpow : 2^(w+1)≤b := by
    rw [Nat.pow_succ]
    omega
  by_cases h : w+1<M
  · exact h
  · have hle := Nat.pow_le_pow_right (by decide : 0<2) (show M≤w+1 by omega)
    omega

private theorem pow_five_bound (x : Nat) : 5^x≤2^(3*x) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide : 5≤2^3) _

private theorem pow_nine_bound (r : Nat) : 9^r≤2^(4*r) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide : 9≤2^4) _

private theorem le_two_pow (n : Nat) : n≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; have h:=Nat.two_pow_pos n; omega

/-- The same explicit linear bit budget works for both correction terms, at
    every reverse depth and every physical incoming valuation. -/
def historyBits (r x : Nat) : Nat := 4*x+5*r+8

theorem history_correction_bounds (r a P b L x q w : Nat) (d : Int)
    (hr : 0<r) (ha : 2*a=9^r+5) (hAP : 2^a*P<2^(2*r*a))
    (h : AffineNode a P b L x d) (he : inverseEdge b q w) :
    (d+(L:Int)*(5-2*((w+1:Nat):Int))-(2:Int)^x*3^(2*r)).natAbs<2^(historyBits r x) ∧
    (3*(d+(L:Int)*(5-2*((w+1:Nat):Int)))).natAbs<2^(historyBits r x) := by
  obtain ⟨hL,hd⟩:=history_height a P b L x d h
  obtain ⟨_,_,_,hb⟩:=affine_invariants a P (2*r*a) b L x d hAP h
  let m:=w+1
  let C:=d+(L:Int)*(5-2*(m:Int))
  have hm : m<2*r*a := edge_index_lt b q w _ he hb
  have hN : 9≤9^r := by simpa using Nat.pow_le_pow_right (by decide : 0<9) (show 1≤r by omega)
  have haN : a≤9^r := by omega
  have hC : C.natAbs≤L*(3*x+2*m+5) := by
    have hs:=Int.natAbs_add_le d ((L:Int)*(5-2*(m:Int)))
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hs
    have hlin : (5-2*(m:Int)).natAbs≤2*m+5 := by omega
    have hp:=Nat.mul_le_mul_left L hlin
    have hd' : 3*x*L=L*(3*x) := by grind
    rw [hd'] at hd
    dsimp [C]
    calc
      _ ≤ d.natAbs+L*(5-2*(m:Int)).natAbs := hs
      _ ≤ L*(3*x)+L*(2*m+5) := Nat.add_le_add hd hp
      _ = L*(3*x+2*m+5) := by grind
  have hL2 : L≤2^(3*x) := Nat.le_trans hL (pow_five_bound x)
  have h4 : 4*r*a≤2^(5*r+2) := by
    have h1 := Nat.mul_le_mul (le_two_pow r) (Nat.le_trans haN (pow_nine_bound r))
    have h2 := Nat.mul_le_mul_left 4 h1
    rw [show 4*(r*a)=4*r*a by grind,←Nat.pow_add] at h2
    rw [show r+4*r=5*r by omega] at h2
    rw [Nat.pow_add 2 (5*r) 2]
    change 4*r*a≤2^(5*r)*4
    simpa [Nat.mul_comm] using h2
  have hx2 : 3*x≤2^(x+2) := by
    have hh := Nat.mul_le_mul_left 3 (le_two_pow x)
    rw [Nat.pow_add 2 x 2]
    change 3*x≤2^x*4
    omega
  have hsum : 3*x+2*m+5≤2^(x+5*r+5) := by
    have h1 : 2^(x+2)≤2^(x+5*r+3) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2^(5*r+2)≤2^(x+5*r+3) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 5≤2^(x+5*r+3) := Nat.le_trans (by decide : 5≤2^3) (Nat.pow_le_pow_right (by decide) (by omega))
    have he : 2^(x+5*r+5)=4*2^(x+5*r+3) := by rw [show x+5*r+5=2+(x+5*r+3) by omega,Nat.pow_add]
    rw [he]
    have hm2 : 2*m≤4*r*a := by have hh := Nat.mul_le_mul_left 2 (Nat.le_of_lt hm); rw [show 2*(2*r*a)=4*r*a by grind] at hh; exact hh
    omega
  have hC2 : C.natAbs≤2^(4*x+5*r+5) := by
    calc
      _ ≤ L*(3*x+2*m+5) := hC
      _ ≤ 2^(3*x)*2^(x+5*r+5) := Nat.mul_le_mul hL2 hsum
      _ = 2^(4*x+5*r+5) := by rw [←Nat.pow_add]; congr 1 <;> omega
  have hN2 : ((2:Int)^x*3^(2*r)).natAbs≤2^(4*x+5*r+5) := by
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
    change 2^x*3^(2*r)≤2^(4*x+5*r+5)
    have h9 : 3^(2*r)=9^r := by rw [Nat.pow_mul]
    rw [h9]
    calc
      _ ≤ 2^x*2^(4*r) := Nat.mul_le_mul_left _ (pow_nine_bound r)
      _ = 2^(x+4*r) := (Nat.pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 2^(historyBits r x)=8*2^(4*x+5*r+5) := by unfold historyBits; rw [show 4*x+5*r+8=3+(4*x+5*r+5) by omega,Nat.pow_add]
  have hpos := Nat.two_pow_pos (4*x+5*r+5)
  constructor
  · change (C-(2:Int)^x*3^(2*r)).natAbs<2^(historyBits r x)
    have hs:=Int.natAbs_sub_le C ((2:Int)^x*3^(2*r))
    rw [hpow]; omega
  · change (3*C).natAbs<2^(historyBits r x)
    rw [Int.natAbs_mul,hpow]
    change 3*C.natAbs<8*2^(4*x+5*r+5)
    omega

private theorem pow_nine_dominates (r : Nat) (hr : 8≤r) : 8000*r^4≤9^r := by
  obtain ⟨k,hk⟩ : ∃ k, r=k+8 := ⟨r-8,by omega⟩
  subst r
  induction k with
  | zero => decide
  | succ k ih =>
    let n:=k+8
    have hn : 8≤n := by dsimp [n]; omega
    have hquad : (n+1)^2≤3*n^2 := by
      have h1 := Nat.mul_le_mul_right n (show 2≤n by omega)
      have h2 : 1≤n*n := Nat.mul_pos (by omega) (by omega)
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
      grind
    have hfour : (n+1)^4≤9*n^4 := by
      have hh := Nat.pow_le_pow_left hquad 2
      rw [←Nat.pow_mul,Nat.mul_pow,←Nat.pow_mul] at hh
      exact hh
    change 8000*(n+1)^4≤9^(n+1)
    rw [Nat.pow_succ]
    have h1 := Nat.mul_le_mul_left 8000 hfour
    have h2 := Nat.mul_le_mul_right 9 (ih hn)
    change 8000*n^4*9≤9^n*9 at h2
    grind

/-- For every r>=8 and every positive cumulative valuation below 2r, the
    coefficient-height condition is automatic from the cancellation family. -/
theorem shallow_height (r a x : Nat) (hr : 8≤r) (hx : x<2*r)
    (ha : 2*a=9^r+5) :
    (historyBits r x+2)*((2*r+1)*gapBudget r (historyBits r x) (historyBits r x) (historyBits r x+1)+x)≤a := by
  let H:=historyBits r x
  let B:=gapBudget r H H (H+1)
  have hH : H≤14*r := by dsimp [H,historyBits]; omega
  have hH2 : H+2≤15*r := by omega
  have hH3 : 2*H+4≤29*r := by omega
  have hF : 4*r+4≤5*r := by omega
  have hB1 := Nat.mul_le_mul hF hH2
  have hB2 : 29*r≤4*r^2 := by
    have hh := Nat.mul_le_mul_right r (show 29≤4*r by omega)
    rw [Nat.pow_succ,Nat.pow_one]
    grind
  have hB : B≤79*r^2 := by
    dsimp [B,gapBudget]
    rw [show H+1+1=H+2 by omega]
    have h1 : 5*r*(15*r)=75*r^2 := by rw [Nat.pow_succ,Nat.pow_one]; grind
    omega
  have hE := Nat.mul_le_mul (show 2*r+1≤3*r by omega) hB
  have hx3 : x≤r^3 := by
    have h1 := Nat.mul_le_mul_right r (show 2≤r by omega)
    have h2 := Nat.mul_le_mul_right (r*r) (show 1≤r by omega)
    rw [Nat.one_mul] at h2
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one]
    grind
  have hS : (2*r+1)*B+x≤238*r^3 := by
    have h1 : 3*r*(79*r^2)=237*r^3 := by rw [Nat.pow_succ  _ 2]; grind
    omega
  have hT := Nat.mul_le_mul hH2 hS
  have hT2 : (H+2)*((2*r+1)*B+x)≤4000*r^4 := by
    have he : 15*r*(238*r^3)=3570*r^4 := by rw [Nat.pow_succ _ 3]; grind
    rw [he] at hT
    omega
  have h9 := pow_nine_dominates r hr
  change (H+2)*((2*r+1)*B+x)≤a
  omega

/-- The entire exceptional branch disappears at every genuine reverse node
    with 0<x<2r, simultaneously for all r>=8. No separate per-node estimate
    or test of the exceptional divisors is required. -/
theorem shallow_history_quadratic
    (r a P b L x q w : Nat) (d : Int)
    (hr : 8≤r) (ha : 2*a=9^r+5)
    (hP : ((2:Int)^a+3)*(P:Int)+(3:Int)^(2*r)=((2:Int)^a)^(2*r))
    (hAP : 2^a*P<2^(2*r*a)) (h : AffineNode a P b L x d)
    (hx : 0<x) (hxlt : x<2*r) (he : inverseEdge b q w) :
    5*((w+1)*(w+1))≤5*(x+1+2*historyBits r x+22)*(w+1)+8*((2*r+1)*a+a) := by
  obtain ⟨hb,hL,hd,_⟩:=affine_invariants a P (2*r*a) b L x d hAP h
  obtain ⟨h2,h3⟩:=history_correction_bounds r a P b L x q w d (by omega) ha hAP h he
  have hheight:=shallow_height r a x hr hxlt ha
  have haPos : 0<a := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz] at ha
    simp at ha
  have hres:=source_gap_cutoff r a P b q w L x (historyBits r x) (historyBits r x) d (by omega) haPos hx hL hd hP hb (edge_eq b q w he) h2 h3 hheight
  rcases hres with hq|hdiv|hdiv
  · have he : x+1+historyBits r x+historyBits r x+22=x+1+2*historyBits r x+22 := by omega
    rwa [he] at hq
  · have hh:=Nat.le_of_dvd hx hdiv
    omega
  · have hh:=Nat.le_of_dvd hx hdiv
    omega

#print axioms shallow_height
#print axioms shallow_history_quadratic
#print axioms history_height
#print axioms edge_index_lt
#print axioms history_correction_bounds
end BB6.Agent46.AffineThreeAdic
