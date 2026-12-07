import Lean
namespace BB6.Agent2F321WordAffine

/-- Least integer in the residue class rho with p*B >= R. -/
def gridFirst (p R M rho : Int) : Int :=
  let lo := (R+p-1)/p
  lo+(rho-lo)%M

theorem grid_first_eq {p R M rho B K : Int}
    (hp : 0<p) (_hM : 0<M) (hlo : R≤p*B)
    (hhi : p*B<R+K) (hK : K≤p*M)
    (hmod : B%M=rho%M) : B=gridFirst p R M rho := by
  let lo := (R+p-1)/p
  have he := Int.mul_ediv_add_emod (R+p-1) p
  have hrem0 := Int.emod_nonneg (R+p-1) (by omega : p≠0)
  have hrem1 := Int.emod_lt_of_pos (R+p-1) hp
  change p*lo+(R+p-1)%p=R+p-1 at he
  have hlow : R≤p*lo := by omega
  have hce : p*lo<R+p := by omega
  have hB : lo≤B := by
    by_cases hn : lo≤B
    · exact hn
    · have hh := Int.mul_le_mul_of_nonneg_left (show B+1≤lo by omega) (show 0≤p by omega)
      rw [Int.mul_add,Int.mul_one] at hh
      omega
  have hB' : B<lo+M := by
    apply Int.lt_of_mul_lt_mul_left _ (show 0≤p by omega)
    rw [Int.mul_add]
    omega
  have hm : (B-lo)%M=(rho-lo)%M := by
    rw [Int.sub_emod B,Int.sub_emod rho,hmod]
  rw [Int.emod_eq_of_lt (by omega : 0≤B-lo) (by omega : B-lo<M)] at hm
  unfold gridFirst
  change B=lo+(rho-lo)%M
  omega

#print axioms grid_first_eq
end BB6.Agent2F321WordAffine
