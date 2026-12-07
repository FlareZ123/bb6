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
end BB6.Agent2F321LongTail
