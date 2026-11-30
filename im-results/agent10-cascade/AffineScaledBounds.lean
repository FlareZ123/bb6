import Lean
namespace BB6.Agent10.AffineSplit

/-- Evaluate scaled seam corrections without materializing 2^k. -/
def scaledFloor (p k v : Nat) : Nat :=
  if k≤p then v <<< (p-k) else v >>> (k-p)

def scaledCeil (p k v : Nat) : Nat :=
  if k≤p then v <<< (p-k)
  else if (v >>> (k-p)) <<< (k-p) = v then v >>> (k-p)
       else (v >>> (k-p))+1

theorem scaledFloor_bounds (p k v : Nat) :
    scaledFloor p k v*2^k≤2^p*v ∧
    2^p*v<(scaledFloor p k v+1)*2^k := by
  unfold scaledFloor
  split
  · rename_i h
    rw [Nat.shiftLeft_eq]
    have he : v*2^(p-k)*2^k=2^p*v := by
      rw [Nat.mul_assoc,←Nat.pow_add,show p-k+k=p by omega,Nat.mul_comm]
    constructor
    · exact Nat.le_of_eq he
    · rw [Nat.add_mul,he]
      have hh : 0<2^k := Nat.pow_pos (by decide)
      omega
  · rename_i h
    rw [Nat.shiftRight_eq_div_pow]
    have hp : 2^k=2^p*2^(k-p) := by
      rw [←Nat.pow_add,show p+(k-p)=k by omega]
    have hd := Nat.div_mul_le_self v (2^(k-p))
    have hl : v<(v/2^(k-p)+1)*2^(k-p) := by
      apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp
      omega
    rw [hp,show v/2^(k-p)*(2^p*2^(k-p))=2^p*(v/2^(k-p)*2^(k-p)) by ac_rfl,
      show (v/2^(k-p)+1)*(2^p*2^(k-p))=2^p*((v/2^(k-p)+1)*2^(k-p)) by ac_rfl]
    exact ⟨Nat.mul_le_mul_left _ hd,Nat.mul_lt_mul_of_pos_left hl (Nat.pow_pos (by decide))⟩

theorem scaledCeil_bound (p k v : Nat) :
    2^p*v≤scaledCeil p k v*2^k := by
  have hf := scaledFloor_bounds p k v
  unfold scaledCeil
  split
  · rename_i h
    unfold scaledFloor at hf
    rw [if_pos h] at hf
    rw [Nat.shiftLeft_eq]
    have he : v*2^(p-k)*2^k=2^p*v := by
      rw [Nat.mul_assoc,←Nat.pow_add,show p-k+k=p by omega,Nat.mul_comm]
    exact Nat.le_of_eq he.symm
  · rename_i h
    split
    · rename_i he
      rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow] at he
      rw [Nat.shiftRight_eq_div_pow]
      have hp : 2^k=2^p*2^(k-p) := by rw [←Nat.pow_add,show p+(k-p)=k by omega]
      rw [hp,show v/2^(k-p)*(2^p*2^(k-p))=2^p*(v/2^(k-p)*2^(k-p)) by ac_rfl,he]
      exact Nat.le_refl _
    · unfold scaledFloor at hf
      rw [if_neg h] at hf
      exact Nat.le_of_lt hf.2

#print axioms scaledFloor_bounds
#print axioms scaledCeil_bound

/-- Gate tests using rounded corrections rather than materializing gates. -/
theorem gate_rounded (p k j v : Nat) (hkj : k≤j) (hv : v≤8*2^j) :
    let b := 8*2^p*2^(j-k)
    let g := 8*2^j-v
    2^p*g≤(b-scaledFloor p k v)*2^k ∧
    ∀ u l : Nat, u<b-scaledFloor p k v →
      b-scaledCeil p k v<l →
      u*2^k<2^p*g ∧ 2^p*g<l*2^k := by
  dsimp
  have hf := scaledFloor_bounds p k v
  have hc := scaledCeil_bound p k v
  let b := 8*2^p*2^(j-k)
  let fl := scaledFloor p k v
  let ce := scaledCeil p k v
  change fl*2^k≤2^p*v ∧ 2^p*v<(fl+1)*2^k at hf
  change 2^p*v≤ce*2^k at hc
  have hb : b*2^k=2^p*(8*2^j) := by
    dsimp [b]
    rw [Nat.mul_assoc (8*2^p),←Nat.pow_add,show j-k+k=j by omega]
    ac_rfl
  have hg : 2^p*(8*2^j-v)+2^p*v=b*2^k := by
    rw [hb,←Nat.mul_add,Nat.sub_add_cancel hv]
  have hfl : fl≤b := by
    have h := Nat.le_trans hf.1 (Nat.mul_le_mul_left (2^p) hv)
    rw [←hb] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide))
  have hs : (b-fl)*2^k+fl*2^k=b*2^k := by
    rw [←Nat.add_mul,Nat.sub_add_cancel hfl]
  constructor
  · change 2^p*(8*2^j-v)≤(b-fl)*2^k
    omega
  · intro u l hu hl
    change u<b-fl at hu
    change b-ce<l at hl
    have h1 : (u+1)*2^k≤(b-fl)*2^k := Nat.mul_le_mul_right _ (by omega)
    have h2 : u*2^k<2^p*(8*2^j-v) := by
      rw [Nat.add_mul,Nat.one_mul] at h1
      rw [Nat.add_mul,Nat.one_mul] at hf
      omega
    have h3 : b<l+ce := by omega
    have h4 := Nat.mul_lt_mul_of_pos_right h3 (show 0<2^k from Nat.pow_pos (by decide))
    rw [Nat.add_mul] at h4
    have hce : ce*2^k<2^p*v+2^k := by
      dsimp [ce]
      unfold scaledCeil
      split
      · rename_i h
        rw [Nat.shiftLeft_eq,Nat.mul_assoc,←Nat.pow_add,show p-k+k=p by omega,Nat.mul_comm v]
        have hp : 0<2^k := Nat.pow_pos (by decide)
        omega
      · rename_i h
        split
        · rename_i he
          rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow] at he
          rw [Nat.shiftRight_eq_div_pow]
          have hp : 2^k=2^p*2^(k-p) := by rw [←Nat.pow_add,show p+(k-p)=k by omega]
          rw [hp,show v/2^(k-p)*(2^p*2^(k-p))=2^p*(v/2^(k-p)*2^(k-p)) by ac_rfl,he]
          have hp' : 0<2^p*2^(k-p) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
          omega
        · rw [Nat.add_mul,Nat.one_mul]
          have he : (v >>> (k-p))*2^k < 2^p*v := by
            have hh := Nat.div_mul_le_self v (2^(k-p))
            rename_i hn
            rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow] at hn
            have hstrict : v/2^(k-p)*2^(k-p)<v := Nat.lt_of_le_of_ne hh hn
            have hp : 2^k=2^p*2^(k-p) := by rw [←Nat.pow_add,show p+(k-p)=k by omega]
            rw [Nat.shiftRight_eq_div_pow,hp,show v/2^(k-p)*(2^p*2^(k-p))=2^p*(v/2^(k-p)*2^(k-p)) by ac_rfl]
            exact Nat.mul_lt_mul_of_pos_left hstrict (Nat.pow_pos (by decide))
          omega
    have h5 : (b+1)*2^k≤(l+ce)*2^k := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul] at h5
    exact ⟨h2,by omega⟩

#print axioms gate_rounded
end BB6.Agent10.AffineSplit
