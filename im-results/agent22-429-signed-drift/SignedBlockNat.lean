import SignedDrift

namespace Signed429

theorem int_f_to_nat {u D v E : Int} (hs : Safe u D) (hs' : Safe v E)
    (h : Block u D v E) (hf : 2*v=u) :
    u.toNat%2=0 ∧ v.toNat=u.toNat/2 ∧ E.toNat=D.toNat+3*u.toNat+3 := by
  rcases hs with ⟨hu,hD,_⟩
  rcases hs' with ⟨hv,hE,_⟩
  cases h <;> omega

theorem int_pair_to_nat {u D v E : Int} (hs : Safe u D) (hs' : Safe v E)
    (h : Block u D v E) (hp : 2*v≠u) :
    (u.toNat%2=1 ∧ D.toNat%8=0 ∧ v.toNat=u.toNat+(D.toNat+8)/8 ∧ E.toNat=D.toNat/4+4) ∨
    (u.toNat%2=0 ∧ D.toNat%8=4 ∧ v.toNat=u.toNat+(D.toNat+20)/8 ∧ E.toNat=D.toNat/4-1) := by
  rcases hs with ⟨hu,hD,_⟩
  rcases hs' with ⟨hv,hE,_⟩
  cases h with
  | f _ h _ _ => contradiction
  | ef _ _ _ _ => left; omega
  | sf _ _ _ _ => right; omega

theorem pair_input_even {u D v E : Int} (hs : Safe u D) (hs' : Safe v E)
    (h : Block u D v E) (hp : 2*v≠u) : D.toNat%2=0 := by
  rcases int_pair_to_nat hs hs' h hp with he|he <;> omega

theorem pair_output_even {u D v E : Int} (hs : Safe u D) (hs' : Safe v E)
    (h : Block u D v E) (hp : 2*v≠u) : E.toNat%2=0 := by
  rcases int_pair_to_nat hs hs' h hp with he|he <;> omega

#print axioms int_f_to_nat
#print axioms int_pair_to_nat
end Signed429
