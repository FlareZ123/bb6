import H272CanonicalPredecessor

namespace H272CanonicalAncestry
open H272Region

def famM (h : Nat) : Nat := 20*16^h
def famK (h : Nat) : Nat := 4*famM h
def famJ (h : Nat) : Nat := famM h-(h+2)
def famD (h : Nat) : Int := stride (famK h) (famJ h)

theorem h_le_power (h : Nat) : h+1≤16^h := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ]; omega

theorem famM_ge (h : Nat) : h+2≤famM h := by
  have hp := h_le_power h
  simp [famM]
  omega

theorem famK_value (h : Nat) : (famK h:Int)=80*(16:Int)^h := by
  simp [famK,famM,Int.natCast_mul,Int.natCast_pow]
  omega

theorem famD_value (h : Nat) : famD h=720*(16:Int)^h-24*(h:Int)-4 := by
  have hm := famM_ge h
  have hj : famJ h+(h+2)=famM h := by simp [famJ]; omega
  have hcast := congrArg (fun n : Nat => (n:Int)) hj
  simp [Int.natCast_add,famM,Int.natCast_mul,Int.natCast_pow] at hcast
  rw [famD,stride,famK_value]
  omega

theorem famPower (h : Nat) :
    (2:Int)^(famK h) = (256*(16:Int)^h)*(16:Int)^(famJ h) := by
  have hm := famM_ge h
  have hj : famJ h+(h+2)=famM h := by simp [famJ]; omega
  unfold famK
  rw [Int.pow_mul,show (2:Int)^4=16 by decide,←hj,Int.pow_add,Int.pow_add]
  -- The second use expands h+2, not the variable exponent.
  simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem famScale_ge (h : Nat) : (h:Int)+1≤(16:Int)^h := by
  have hh := h_le_power h
  exact_mod_cast hh

theorem famD_pos (h : Nat) : 0<famD h := by
  rw [famD_value]
  have hh := famScale_ge h
  omega

theorem famD_mod (h : Nat) : famD h%4=0 := by rw [famD_value]; omega

/-- Every h gives three consecutive canonical reset-to-reset ancestors of
    the divergent seed with exponent k=80*16^h. All inequalities are
    proved uniformly; this is not finite extrapolation. -/
theorem family_step (h : Nat) (t : Int) (ht : 1≤t) (ht' : t≤3) :
    Rch (resetPoint 22 (base (famK h)-t*famD h))
        (resetPoint 22 (base (famK h)-(t-1)*famD h)) := by
  let F : Int := 16^h
  let Z : Int := 16^(famJ h)
  let d := famD h
  have hF : (h:Int)+1≤F := famScale_ge h
  have hZ : 1≤Z := by
    have hz : 0<(16:Int)^(famJ h) := Int.pow_pos (by decide)
    omega
  have hd : d=720*F-24*(h:Int)-4 := famD_value h
  have hdpos : 0<d := famD_pos h
  have hk : (famK h:Int)=80*F := famK_value h
  have hp : (2:Int)^(famK h)=256*F*Z := famPower h
  have htd : t*d≤3*d := Int.mul_le_mul_of_nonneg_right ht' (by omega)
  have htdlo : d≤t*d := by
    have hm := Int.mul_le_mul_of_nonneg_right ht (show 0≤d by omega)
    simpa using hm
  have hδ : 0≤(t-1)*d := Int.mul_nonneg (by omega) (by omega)
  have hδmax : (t-1)*d≤2*d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hP0 := Int.mul_le_mul_of_nonneg_left hZ (show 0≤256*F by omega)
  have hP : 256*F≤(2:Int)^(famK h) := by rw [hp]; simpa using hP0
  apply canonical_predecessor (famK h) (famJ h) ((t-1)*d) (t*d)
  · rw [hk]; omega
  · omega
  · exact hδ
  · have hm := famD_mod h
    change d%4=0 at hm
    rw [Int.mul_emod,hm]; simp
  · change t*d=(t-1)*d+d
    rw [Int.sub_mul]; omega
  · omega
  · -- Upper tail guard: there is ample slack even for the third ancestor.
    have hgap : 8*(t*d)+4224*F≤21504*F := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hgap (show 0≤Z by omega)
    have hslack := Int.mul_le_mul_of_nonneg_left hZ (show 0≤4224*F by omega)
    simp only [Int.add_mul,Int.mul_assoc,Int.one_mul,Int.mul_one] at hmul hslack
    rw [base,hp,hk]
    change 8*(t*d)*Z≤84*(256*F*Z)-3*(80*F)-(t-1)*d-14
    simp only [Int.mul_assoc] at *
    omega
  · -- Lower tail guard: already the first ancestor has enough deviation.
    have hgap : 21504*F≤32*(t*d) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hgap (show 0≤Z by omega)
    rw [base,hp,hk]
    change 84*(256*F*Z)-3*(80*F)-(t-1)*d+10≤32*(t*d)*Z
    simp only [Int.mul_assoc] at *
    omega

theorem family_three (h : Nat) :
    Rch (resetPoint 22 (base (famK h)-3*famD h))
        (resetPoint 22 (base (famK h))) := by
  have h3 := family_step h 3 (by decide) (by decide)
  have h2 := family_step h 2 (by decide) (by decide)
  have h1 := family_step h 1 (by decide) (by decide)
  simp [show (3:Int)-1=2 by decide,show (2:Int)-1=1 by decide] at h3 h2 h1
  exact rch_trans h3 (rch_trans h2 h1)


theorem family_rank_lower (h : Nat) : (h:Int)≤base (famK h)-3*famD h := by
  have hf := famScale_ge h
  have hz : 1≤(16:Int)^(famJ h) := by
    have hp : 0<(16:Int)^(famJ h) := Int.pow_pos (by decide)
    omega
  have hmul := Int.mul_le_mul_of_nonneg_left hz (show 0≤256*(16:Int)^h by omega)
  have hp := famPower h
  simp only [Int.mul_one] at hmul
  rw [base,famK_value,famD_value]
  omega

theorem family_residue (h : Nat) (t : Int) :
    (base (famK h)-t*famD h)%4=0 := by
  have hk := famK_value h
  have hd := famD_mod h
  have ht : (t*famD h)%4=0 := by rw [Int.mul_emod,hd]; simp
  have hb : base (famK h)%4=0 := by simp [base]; omega
  omega

theorem family_arbitrarily_high (M : Int) :
    ∃ h : Nat, M≤base (famK h)-3*famD h ∧ 0<famD h ∧
    (∀ t : Int, (base (famK h)-t*famD h)%4=0) ∧
    (∀ t : Int, 1≤t → t≤3 →
      Rch (resetPoint 22 (base (famK h)-t*famD h))
          (resetPoint 22 (base (famK h)-(t-1)*famD h))) := by
  refine ⟨M.toNat, ?_, famD_pos _, family_residue _, family_step _⟩
  have h := family_rank_lower M.toNat
  omega

#print axioms family_arbitrarily_high

#print axioms family_step
#print axioms family_three
end H272CanonicalAncestry
