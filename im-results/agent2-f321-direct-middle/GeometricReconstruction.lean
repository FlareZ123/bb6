import Lean
namespace BB6.Agent2F321LongTail
def geom (Y q : Int) : Nat → Int
  | 0 => 0
  | e+1 => Y^e+q*geom Y q e
theorem geom_identity (Y q : Int) (e : Nat) :
    (Y-q)*geom Y q e = Y^e-q^e := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom, Int.mul_add, show (Y-q)*(q*geom Y q e)=q*((Y-q)*geom Y q e) by ac_rfl, ih, Int.pow_succ, Int.pow_succ]
    grind
theorem reconstruct_geom {Y q alpha U : Int} {e : Nat}
    (hne : Y≠q) (he : 7*(Y-q)*U=alpha*(Y^e-q^e)) :
    7*U=alpha*geom Y q e := by
  rw [←geom_identity] at he
  have hh : (Y-q)*(7*U)=(Y-q)*(alpha*geom Y q e) := by
    calc
      _ = 7*(Y-q)*U := by ac_rfl
      _ = alpha*((Y-q)*geom Y q e) := he
      _ = _ := by ac_rfl
  exact Int.eq_of_mul_eq_mul_left (by omega) hh
theorem geom_same_mod {Y q : Int} {p : Int} (heq : Y%p=q%p) (e : Nat) :
    geom Y q (e+1)%p=((e:Int)+1)*q^e%p := by
  have hp : ∀ i : Nat, Y^i%p=q^i%p := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ih, heq, ←Int.mul_emod]
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom, Int.add_emod, hp, Int.mul_emod, ih, ←Int.mul_emod]
    have h : q*((e:Int)+1)*q^e+q^(e+1) = ((e.succ:Int)+1)*q^(e+1) := by
      rw [Int.pow_succ, Int.natCast_succ]
      grind
    rw [←Int.add_emod]
    congr 1
    rw [←Int.mul_assoc]
    grind
private theorem mod7_mul_nonzero {a b : Int} (ha : a%7≠0) (hb : b%7≠0) :
    (a*b)%7≠0 := by
  rw [Int.mul_emod]
  have h : a%7=1 ∨ a%7=2 ∨ a%7=3 ∨ a%7=4 ∨ a%7=5 ∨ a%7=6 := by omega
  rcases h with h|h|h|h|h|h <;> rw [h] <;> omega
theorem geom_integral_mod7 {Y q alpha U : Int} {e : Nat}
    (hne : Y≠q) (he : 7*(Y-q)*U=alpha*(Y^e-q^e))
    (hsame : Y%7=q%7) (hq : q%7≠0) (ha : alpha%7≠0)
    (hepos : 0<e) : e%7=0 := by
  obtain ⟨i,rfl⟩ : ∃ i : Nat, e=i+1 := ⟨e-1,by omega⟩
  have hh := reconstruct_geom hne he
  have hmod := congrArg (fun x : Int => x%7) hh
  rw [Int.mul_emod, show (7:Int)%7=0 by decide, Int.zero_mul, Int.zero_emod,
    Int.mul_emod alpha, geom_same_mod hsame, ←Int.mul_emod] at hmod
  have hqpow : ∀ j : Nat, q^j%7≠0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Int.pow_succ]
      exact mod7_mul_nonzero ih hq
  by_cases hn : (i+1)%7=0
  · exact hn
  · have hn' : ((i:Int)+1)%7≠0 := by omega
    exact False.elim (mod7_mul_nonzero ha (mod7_mul_nonzero hn' (hqpow i)) hmod.symm)
#print axioms geom_integral_mod7
theorem geom_nonneg {Y q : Int} (hY : 0≤Y) (hq : 0≤q) (e : Nat) :
    0≤geom Y q e := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom]
    exact Int.add_nonneg (Int.pow_nonneg hY) (Int.mul_nonneg hq ih)

theorem geom_band {Y q : Int} (hY : 0≤Y) (hq : 0≤q) (hsep : 2*q≤Y) (e : Nat) :
    Y^e≤geom Y q (e+1) ∧ geom Y q (e+1)≤2*Y^e := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom]
    have hn := geom_nonneg hY hq (e+1)
    have hl := Int.mul_nonneg hq hn
    have hu := Int.mul_le_mul_of_nonneg_left ih.2 hq
    have hp : 0≤Y^e := Int.pow_nonneg hY
    have hs := Int.mul_le_mul_of_nonneg_right hsep hp
    rw [Int.pow_succ]
    constructor
    · omega
    · have h1 : q*(2*Y^e)=(2*q)*Y^e := by ac_rfl
      have h2 : Y^e*Y=Y*Y^e := by ac_rfl
      rw [h1] at hu
      rw [h2]
      omega
#print axioms geom_band
theorem geom_resonance_div7 {Y q : Int} {e : Nat}
    (hsame : Y%7=q%7) (he : e%7=0) :
    (7:Int)∣geom Y q e := by
  cases e with
  | zero => simp [geom]
  | succ i =>
    apply Int.dvd_iff_emod_eq_zero.mpr
    rw [geom_same_mod hsame, Int.mul_emod]
    have hi : ((i:Int)+1)%7=0 := by omega
    rw [hi, Int.zero_mul, Int.zero_emod]

theorem geom_integral_resonance_iff {Y q alpha : Int} {e : Nat}
    (hne : Y≠q) (hsame : Y%7=q%7) (hq : q%7≠0) (ha : alpha%7≠0)
    (hepos : 0<e) :
    (∃ U : Int, 7*(Y-q)*U=alpha*(Y^e-q^e)) ↔ e%7=0 := by
  constructor
  · rintro ⟨U,hu⟩
    exact geom_integral_mod7 hne hu hsame hq ha hepos
  · intro he
    obtain ⟨V,hV⟩ := geom_resonance_div7 hsame he
    refine ⟨alpha*V,?_⟩
    rw [←geom_identity Y q e, hV]
    ac_rfl
#print axioms geom_integral_resonance_iff
end BB6.Agent2F321LongTail
