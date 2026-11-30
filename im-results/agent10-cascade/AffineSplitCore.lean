import Lean

namespace BB6.Agent10.AffineSplit

structure Affine where
  p : Nat
  b : Nat
  c : Nat
  h : Nat
  k0 : Nat
  k1 : Nat

def Affine.rel (f : Affine) (x y : Nat) : Prop :=
  2^f.h*y=f.p*x+f.b+2^(f.k0+4)*f.c

def Affine.join (l r : Affine) : Affine :=
  ⟨r.p*l.p,r.p*l.b+2^l.h*r.b,
    r.p*l.c+2^(l.h+r.k0-l.k0)*r.c,l.h+r.h,l.k0,r.k1⟩

/-- Relative-seam affine maps compose with no absolute-level-sized
    coefficient. -/
theorem join_sound (l r : Affine) (x y z : Nat)
    (hk : l.k0≤r.k0) (hl : l.rel x y) (hr : r.rel y z) :
    (l.join r).rel x z := by
  have hl' : 2^l.h*y=l.p*x+l.b+2^(l.k0+4)*l.c := hl
  have hr' : 2^r.h*z=r.p*y+r.b+2^(r.k0+4)*r.c := hr
  have hs : 2^(l.k0+4)*2^(l.h+r.k0-l.k0)=2^l.h*2^(r.k0+4) := by
    rw [←Nat.pow_add,←Nat.pow_add]
    congr 1
    omega
  unfold Affine.join Affine.rel
  dsimp
  rw [show 2^(l.h+r.h)=2^l.h*2^r.h by rw [Nat.pow_add]]
  change (2^l.h*2^r.h)*z =
    r.p*l.p*x+(r.p*l.b+2^l.h*r.b)+2^(l.k0+4)*(r.p*l.c+2^(l.h+r.k0-l.k0)*r.c)
  calc
    (2^l.h*2^r.h)*z = 2^l.h*(2^r.h*z) := by ac_rfl
    _ = 2^l.h*(r.p*y+r.b+2^(r.k0+4)*r.c) := by rw [hr']
    _ = r.p*(2^l.h*y)+2^l.h*r.b+(2^l.h*2^(r.k0+4))*r.c := by grind
    _ = r.p*(l.p*x+l.b+2^(l.k0+4)*l.c)+2^l.h*r.b+(2^l.h*2^(r.k0+4))*r.c := by rw [hl']
    _ = _ := by rw [←hs]; grind

/-- Exact low-bit midpoint transport. Only h+m input bits are needed
    for m bits of the output of a map dividing by 2^h. -/
theorem midpoint_residue (f : Affine) (x y xlo m : Nat)
    (hf : f.rel x y) (hx : xlo%2^(f.h+m)=x%2^(f.h+m)) :
    (f.p*xlo+f.b+2^(f.k0+4)*f.c)/2^f.h % 2^m=y%2^m := by
  let a := 2^f.h
  let b := 2^m
  have hab : 2^(f.h+m)=a*b := by simp [a,b,Nat.pow_add]
  rw [hab] at hx
  have he : (f.p*xlo+f.b+2^(f.k0+4)*f.c)%(a*b) =
      (f.p*x+f.b+2^(f.k0+4)*f.c)%(a*b) := by
    have hp : (f.p*xlo)%(a*b)=(f.p*x)%(a*b) := by
      rw [Nat.mul_mod f.p xlo,hx,←Nat.mul_mod]
    have hq : (f.p*xlo+f.b)%(a*b)=(f.p*x+f.b)%(a*b) := by
      rw [Nat.add_mod (f.p*xlo),hp,←Nat.add_mod]
    rw [Nat.add_mod (f.p*xlo+f.b),hq,←Nat.add_mod]
  have hrel : a*y=f.p*x+f.b+2^(f.k0+4)*f.c := hf
  rw [←hrel] at he
  have hdiv := congrArg (fun n : Nat => n/a) he
  change (f.p*xlo+f.b+2^(f.k0+4)*f.c)%(a*b)/a=(a*y)%(a*b)/a at hdiv
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))] at hdiv
  exact hdiv

/-- A high seam term may be omitted entirely when its shift lies
    beyond the low-bit precision. -/
theorem omit_high (p x b c k m : Nat) (hk : m≤k+4) :
    (p*x+b+2^(k+4)*c)%2^m=(p*x+b)%2^m := by
  have hd : 2^m∣2^(k+4)*c :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (Nat.dvd_mul_right _ _)
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]

/-- The exact exponent found by a low-bit scan is the full valuation. -/
theorem valuation_from_low (x Q h m : Nat)
    (hm : h<m) (hlo : ((x+Q)%2^m)%2^(h+1)=2^h) :
    ∃ d : Nat, d%2=1 ∧ x+Q=2^h*d := by
  have hdvd : 2^(h+1)∣2^m := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd] at hlo
  have he := Nat.mod_add_div (x+Q) (2^(h+1))
  rw [hlo,Nat.pow_succ] at he
  let q := (x+Q)/(2^h*2)
  refine ⟨1+2*q,by omega,?_⟩
  change 2^h+(2^h*2)*q=x+Q at he
  rw [←he,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]

/-- Outward-rounded integer fixed-point interval at dyadic level k. -/
def Encl (P k l u x : Nat) : Prop :=
  l*2^k≤P*x ∧ P*x≤u*2^k

/-- Propagate an enclosure through the exact unified reset map, with
    both the small seam offset and the denominator rounded outward. -/
theorem interval_step (P k l u x y p h v fl fu l' u' : Nat)
    (hx : Encl P k l u x)
    (hv0 : fl*2^k≤P*v) (hv1 : P*v≤fu*2^k)
    (hy : 2^h*y=p*(x+16*2^k+v))
    (hl : 2^h*l'≤p*(l+16*P+fl))
    (hu : p*(u+16*P+fu)≤2^h*u') :
    Encl P k l' u' y := by
  obtain ⟨hx0,hx1⟩ := hx
  constructor
  · apply Nat.le_of_mul_le_mul_left (c:=2^h) _ (Nat.pow_pos (by decide))
    calc
      2^h*(l'*2^k)=(2^h*l')*2^k := by ac_rfl
      _≤(p*(l+16*P+fl))*2^k := Nat.mul_le_mul_right _ hl
      _=p*(l*2^k+16*P*2^k+fl*2^k) := by grind
      _≤p*(P*x+16*P*2^k+P*v) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_right hx0 _) hv0)
      _=2^h*(P*y) := by rw [show 2^h*(P*y)=P*(2^h*y) by ac_rfl,hy]; grind
  · apply Nat.le_of_mul_le_mul_left (c:=2^h) _ (Nat.pow_pos (by decide))
    calc
      2^h*(P*y)=p*(P*x+16*P*2^k+P*v) := by rw [show 2^h*(P*y)=P*(2^h*y) by ac_rfl,hy]; grind
      _≤p*(u*2^k+16*P*2^k+fu*2^k) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_right hx1 _) hv1)
      _=(p*(u+16*P+fu))*2^k := by grind
      _≤(2^h*u')*2^k := Nat.mul_le_mul_right _ hu
      _=2^h*(u'*2^k) := by ac_rfl

/-- Rebase the enclosure to the next dyadic level by outward rounding. -/
theorem interval_rebase (P k d l u l' u' x : Nat)
    (hx : Encl P k l u x)
    (hl : l'*2^d≤l) (hu : u≤u'*2^d) :
    Encl P (k+d) l' u' x := by
  unfold Encl at *
  rw [Nat.pow_add]
  constructor
  · exact Nat.le_trans (by simpa [Nat.mul_comm, Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_right (2^k) hl) hx.1
  · exact Nat.le_trans hx.2 (by simpa [Nat.mul_comm, Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_right (2^k) hu)

/-- An interval strictly above the exact lower gate certifies nonfatality. -/
theorem gate_nonfatal (P k l u x G : Nat)
    (hx : Encl P k l u x) (hl : P*G<l*2^k) : G<x := by
  have h := Nat.lt_of_lt_of_le hl hx.1
  by_cases he : G<x
  · exact he
  · have hbad := Nat.mul_le_mul_left P (show x≤G by omega)
    omega

/-- Cross-multiplied gate comparisons certify the entire exact level band. -/
theorem gate_band (P k l u x G G' : Nat) (hP : 0<P)
    (hx : Encl P k l u x)
    (hl : P*G≤l*2^k) (hu : u*2^k<P*G') :
    G≤x ∧ x<G' := by
  constructor
  · exact Nat.le_of_mul_le_mul_left (Nat.le_trans hl hx.1) hP
  · by_cases he : x<G'
    · exact he
    · have hbad := Nat.mul_le_mul_left P (show G'≤x by omega)
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hbad hx.2) hu)

#print axioms join_sound
#print axioms midpoint_residue
#print axioms omit_high
#print axioms valuation_from_low
#print axioms interval_step
#print axioms interval_rebase
#print axioms gate_nonfatal
#print axioms gate_band
end BB6.Agent10.AffineSplit
