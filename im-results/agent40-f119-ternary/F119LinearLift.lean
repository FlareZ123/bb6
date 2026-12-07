import Std
namespace AffinePeriodLift

theorem pow_one_add_mod (d e b i : Nat) (he : d ∣ e) :
    (1+e*b)^i % (e*d) = (1+e*b*i) % (e*d) := by
  obtain ⟨z,hz⟩ := he
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ]
    calc
      _ = ((1+e*b)^i % (e*d)*(1+e*b)) % (e*d) := by simp
      _ = ((1+e*b*i)*(1+e*b)) % (e*d) := by rw [ih]; simp
      _ = ((e*d)*(z*b*b*i)+(1+e*b*(i+1))) % (e*d) := by
        congr 1
        rw [hz]
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
        ac_rfl
      _ = _ := Nat.mul_add_mod _ _ _

theorem residue_pair {e d v c i w : Nat} (he : 0<e) :
    (v+e*c*i)%(e*d)=w%(e*d) ↔
      v%e=w%e ∧ (v/e+c*i)%d=(w/e)%d := by
  rw [Nat.mul_assoc e c i]
  constructor
  · intro h
    have hr := congrArg (fun x => x%e) h
    have hq := congrArg (fun x => x/e) h
    simpa [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ he] using And.intro hr hq
  · rintro ⟨hr,hq⟩
    rw [Nat.mod_mul, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ he, hr,hq]

theorem shift_residue {a x b d : Nat} (ha : a≤d) (hb : b<d) :
    (a+x)%d=b ↔ x%d=(b+d-a)%d := by
  have hsum : a+(d-a)=d := by omega
  have hb' : b+d-a=b+(d-a) := by omega
  rw [hb']
  constructor
  · intro h
    have hh := Nat.add_mod_eq_add_mod_right (d-a) (h.trans (Nat.mod_eq_of_lt hb).symm)
    have hrew : a+x+(d-a)=x+d := by omega
    simpa [hrew] using hh
  · intro h
    have hh := Nat.add_mod_eq_add_mod_left a h
    have hrew : a+(b+(d-a))=b+d := by omega
    simpa [hrew, Nat.mod_eq_of_lt hb] using hh

theorem inverse_mul_left {z u Q i j : Nat}
    (hu : (u*z)%Q=1%Q) (h : (z*i)%Q=j%Q) :
    i%Q=(u*j)%Q := by
  calc
    _ = ((u*z)%Q*i)%Q := by simp [hu]
    _ = (u*((z*i)%Q))%Q := by simp [Nat.mul_assoc]
    _ = _ := by rw [h]; simp

theorem linear_lift_necessary {d c delta e Q z u i : Nat}
    (he : 0<e) (hd : d=e*Q) (hc : c=e*z)
    (hu : (u*z)%Q=1%Q) (hdelta : delta<d) (hi : c*i%d=delta) :
    delta%e=0 ∧ i%Q=(u*(delta/e))%Q := by
  rw [hd,hc,Nat.mul_assoc,Nat.mul_mod_mul_left] at hi
  constructor
  · rw [←hi]
    exact Nat.mul_mod_right _ _
  · have hh := congrArg (fun x => x/e) hi
    have hh' : (z*i)%Q=delta/e := by
      simpa [Nat.mul_div_cancel_left _ he] using hh
    exact inverse_mul_left hu (hh'.trans (Nat.mod_eq_of_lt (by
      rw [hd] at hdelta
      exact (Nat.div_lt_iff_lt_mul he).2 (by simpa [Nat.mul_comm] using hdelta))).symm)

theorem linear_lift_iff {d c delta e Q z u i : Nat}
    (he : 0<e) (hd : d=e*Q) (hc : c=e*z)
    (hu : (u*z)%Q=1%Q) (hdelta : delta<d) :
    c*i%d=delta ↔ delta%e=0 ∧ i%Q=(u*(delta/e))%Q := by
  constructor
  · exact linear_lift_necessary he hd hc hu hdelta
  · rintro ⟨h0,hi⟩
    rw [hd,hc,Nat.mul_assoc,Nat.mul_mod_mul_left]
    have hlt : delta/e<Q := (Nat.div_lt_iff_lt_mul he).2 (by
      rw [hd] at hdelta
      simpa [Nat.mul_comm] using hdelta)
    have hzi : (z*i)%Q=delta/e := by
      calc
        _ = (z*(i%Q))%Q := by simp
        _ = (z*(u*(delta/e)))%Q := by rw [hi]; simp
        _ = (((u*z)%Q)*(delta/e))%Q := by
          simp [Nat.mul_left_comm, Nat.mul_comm]
        _ = _ := by simp [hu, Nat.mod_eq_of_lt hlt]
    rw [hzi]
    exact Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr h0)

theorem linearize_power {e d v b i B : Nat}
    (hd : d ∣ e) (hB : B%(e*d)=1+e*b) :
    (v*B^i)%(e*d)=(v+e*(v*b)*i)%(e*d) := by
  have hh : B^i%(e*d)=(1+e*b)^i%(e*d) := by
    rw [Nat.pow_mod B i (e*d), hB]
  calc
    _ = (v*(B^i%(e*d)))%(e*d) := by simp
    _ = (v*((1+e*b*i)%(e*d)))%(e*d) := by
      rw [hh,pow_one_add_mod d e b i hd]
    _ = _ := by
      simp only [Nat.mul_mod_mod, Nat.mul_add, Nat.mul_one]
      congr 1
      ac_rfl

theorem powered_residue_lift {e d v b i B w : Nat}
    (he : 0<e) (hd : d ∣ e) (hB : B%(e*d)=1+e*b) :
    (v*B^i)%(e*d)=w%(e*d) ↔
      v%e=w%e ∧ (v/e+(v*b)*i)%d=(w/e)%d := by
  rw [linearize_power hd hB, residue_pair he]

-- The extended Euclidean algorithm proposes an inverse; LinReady checks it.
def invAux : Nat → Nat → Nat → Int → Int → Int
  | 0,_,_,a,_ => a
  | fuel+1,r,s,a,b =>
      if s=0 then a else invAux fuel s (r%s) b (a-(r/s : Nat)*b)

def invMod (c d : Nat) : Nat :=
  ((invAux (d+1) d (c%d) 0 1) % (d : Int)).toNat

def linDiv (d c : Nat) := Nat.gcd d c
def linPeriod (d c : Nat) := d/linDiv d c
def linInverse (d c : Nat) := invMod (c/linDiv d c) (linPeriod d c)
def linResidue (d c delta : Nat) := (linInverse d c*(delta/linDiv d c))%linPeriod d c

def LinReady (d c : Nat) : Prop :=
  0<linDiv d c ∧ 0<linPeriod d c ∧
  d=linDiv d c*linPeriod d c ∧
  c=linDiv d c*(c/linDiv d c) ∧
  (linInverse d c*(c/linDiv d c))%linPeriod d c=1%linPeriod d c

instance (d c : Nat) : Decidable (LinReady d c) := by
  unfold LinReady
  infer_instance

theorem lin_iff {d c delta i : Nat} (hr : LinReady d c) (hdelta : delta<d) :
    c*i%d=delta ↔ delta%linDiv d c=0 ∧ i%linPeriod d c=linResidue d c delta := by
  obtain ⟨he,hQ,hd,hc,hu⟩ := hr
  exact linear_lift_iff he hd hc hu hdelta

def liftDelta (ell d v w : Nat) := ((w/ell)%d+d-(v/ell)%d)%d

theorem target_lift_iff {ell d v b i B w : Nat}
    (hell : 0<ell) (hd : 0<d) (hdiv : d ∣ ell)
    (hB : B%(ell*d)=1+ell*b) (hr : LinReady d (v*b)) :
    (v*B^i)%(ell*d)=w%(ell*d) ↔
      v%ell=w%ell ∧ liftDelta ell d v w%linDiv d (v*b)=0 ∧
      i%linPeriod d (v*b)=linResidue d (v*b) (liftDelta ell d v w) := by
  rw [powered_residue_lift hell hdiv hB]
  rw [←Nat.mod_add_mod (v/ell) d ((v*b)*i)]
  rw [shift_residue (Nat.le_of_lt (Nat.mod_lt _ hd)) (Nat.mod_lt _ hd)]
  exact and_congr_right (fun _ => lin_iff hr (Nat.mod_lt _ hd))

#print axioms pow_one_add_mod
#print axioms target_lift_iff

end AffinePeriodLift
