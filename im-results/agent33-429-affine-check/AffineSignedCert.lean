import SignedLift

/-! Adaptive dyadic interval checker for the exact signed inverse tree.
The split step partitions the parameter interval, not the state graph.
Every guarded Raw child remains in the universal proof obligation. -/
namespace Signed429.AffineCert

structure Lin where
  slope : Int
  base : Int
  deriving Repr

def Lin.at (p : Lin) (j : Nat) : Int := p.slope * (j:Int) + p.base
def Lin.add (p q : Lin) : Lin := ⟨p.slope+q.slope,p.base+q.base⟩
def Lin.scale (p : Lin) (k : Int) : Lin := ⟨k*p.slope,k*p.base⟩
def Lin.shift (p : Lin) (k : Int) : Lin := ⟨p.slope,p.base+k⟩
def Lin.div (p : Lin) (k : Int) : Lin := ⟨p.slope/k,p.base/k⟩
def Lin.split (p : Lin) (b : Int) : Lin := ⟨2*p.slope,p.base+b*p.slope⟩

@[simp] theorem at_add (p q : Lin) (j : Nat) : (p.add q).at j=p.at j+q.at j := by
  simp [Lin.add,Lin.at,Int.add_mul]; omega
@[simp] theorem at_scale (p : Lin) (k : Int) (j : Nat) : (p.scale k).at j=k*p.at j := by
  simp [Lin.scale,Lin.at,Int.mul_assoc,Int.mul_add]
@[simp] theorem at_shift (p : Lin) (k : Int) (j : Nat) : (p.shift k).at j=p.at j+k := by
  simp [Lin.shift,Lin.at,Int.add_assoc]
@[simp] theorem at_split (p : Lin) (b j : Nat) : (p.split (b:Int)).at j=p.at (2*j+b) := by
  simp [Lin.split,Lin.at,Int.mul_add,Int.natCast_add,Int.natCast_mul,Int.mul_comm,Int.add_assoc,Int.add_comm]
  ac_rfl
@[simp] theorem at_zero (p : Lin) : p.at 0=p.base := by simp [Lin.at]

theorem at_div (p : Lin) (k : Int) (j : Nat) (h : k ∣ p.slope) : (p.div k).at j=p.at j/k := by
  have hh : k ∣ p.slope*(j:Int) := Int.dvd_mul_of_dvd_left h
  simp only [Lin.div,Lin.at]
  rw [Int.add_ediv_of_dvd_left hh,Int.mul_comm p.slope,Int.mul_ediv_assoc _ h,Int.mul_comm (j:Int)]

def uniform (a b : Lin) : Bool := decide (a.slope%32=0 ∧ b.slope%32=0)

def fA (a : Lin) : Lin := (a.shift (-3)).div 2
def fB (a b : Lin) : Lin := b.add a
def eA (a b : Lin) : Lin := (((a.scale 4).add b).shift (-14)).div 4
def eB (b : Lin) : Lin := b.div 2
def sA (a b : Lin) : Lin := (((a.scale 4).add b).shift (-26)).div 4
def sB (b : Lin) : Lin := (b.shift 4).div 2

/-- Fuel counts both parameter-splitting and state-tree edges. Depth counts
only raw edges. A singleton can use the existing exact signed checker. -/
def check : Nat → Nat → Nat → Lin → Lin → Bool
  | 0, _, _, _, _ => false
  | fuel+1, d, n, a, b =>
    if n=0 then true
    else if n=1 then signedCert d a.base b.base
    else if uniform a b then
      if bad a.base b.base then true
      else match d with
      | 0 => false
      | d+1 =>
        if a.base%2=1 then
          check fuel d n (fA a) (fB a b) &&
          (if b.base%4=2 then check fuel d n (sA a b) (sB b) else true)
        else if b.base%4=2 then check fuel d n (eA a b) (eB b) else true
    else check fuel d ((n+1)/2) (a.split 0) (b.split 0) &&
         check fuel d (n/2) (a.split 1) (b.split 1)

private theorem uniform_facts {a b : Lin} (h : uniform a b=true) (j : Nat) :
    (bad (a.at j) (b.at j) ↔ bad a.base b.base) ∧
    (a.at j)%2=a.base%2 ∧ (b.at j)%4=b.base%4 ∧
    a.slope%32=0 ∧ b.slope%32=0 := by
  have hh : a.slope%32=0 ∧ b.slope%32=0 := of_decide_eq_true h
  have ha : (a.slope*(j:Int))%32=0 := by rw [Int.mul_emod,hh.1]; simp
  have hb : (b.slope*(j:Int))%32=0 := by rw [Int.mul_emod,hh.2]; simp
  refine ⟨bad_shift ha hb,?_,?_,hh.1,hh.2⟩ <;> simp only [Lin.at] <;> omega

private theorem child_f {a b : Lin} {j : Nat} {x y : Int}
    (ha : a.slope%32=0) (hx : 2*x=a.at j-3) (hy : y=b.at j+a.at j) :
    x=(fA a).at j ∧ y=(fB a b).at j := by
  have hd : (2:Int) ∣ (a.shift (-3)).slope := by
    rw [Int.dvd_iff_emod_eq_zero]; change a.slope%2=0; omega
  simp only [fA,fB,at_add,at_div _ _ _ hd,at_shift]
  omega

private theorem child_e {a b : Lin} {j : Nat} {x y : Int}
    (ha : a.slope%32=0) (hb : b.slope%32=0)
    (hx : 4*x=4*a.at j+b.at j-14) (hy : 2*y=b.at j) :
    x=(eA a b).at j ∧ y=(eB b).at j := by
  have hd : (4:Int) ∣ (((a.scale 4).add b).shift (-14)).slope := by
    rw [Int.dvd_iff_emod_eq_zero]; change (4*a.slope+b.slope)%4=0; omega
  have he : (2:Int) ∣ b.slope := by rw [Int.dvd_iff_emod_eq_zero]; omega
  simp only [eA,eB,at_div _ _ _ hd,at_div _ _ _ he,at_shift,at_add,at_scale]
  omega

private theorem child_s {a b : Lin} {j : Nat} {x y : Int}
    (ha : a.slope%32=0) (hb : b.slope%32=0)
    (hx : 4*x=4*a.at j+b.at j-26) (hy : 2*y=b.at j+4) :
    x=(sA a b).at j ∧ y=(sB b).at j := by
  have hd : (4:Int) ∣ (((a.scale 4).add b).shift (-26)).slope := by
    rw [Int.dvd_iff_emod_eq_zero]; change (4*a.slope+b.slope)%4=0; omega
  have he : (2:Int) ∣ (b.shift 4).slope := by
    rw [Int.dvd_iff_emod_eq_zero]; change b.slope%2=0; omega
  simp only [sA,sB,at_div _ _ _ hd,at_div _ _ _ he,at_shift,at_add,at_scale]
  omega

/-- Soundness for every integer affine pair, every finite parameter interval,
and every raw-tree depth; not restricted to branch 29. -/
theorem check_sound (fuel d n : Nat) (a b : Lin) (h : check fuel d n a b=true)
    (j : Nat) (hj : j<n) : Closed d (a.at j) (b.at j) := by
  induction fuel generalizing d n a b j with
  | zero => simp [check] at h
  | succ fuel ih =>
    have hn : n≠0 := by omega
    by_cases hn1 : n=1
    · have hz : j=0 := by omega
      subst j
      simp only [check,hn1,ite_true] at h
      simpa using signedCert_sound d a.base b.base h
    by_cases hu : uniform a b=true
    · obtain ⟨hbad,hpar,hmod,ha,hb⟩ := uniform_facts hu j
      by_cases hbase : bad a.base b.base
      · cases d with
        | zero => exact hbad.mpr hbase
        | succ d => exact Or.inl (hbad.mpr hbase)
      · cases d with
        | zero => simp [check,hn,hn1,hu,hbase] at h
        | succ d =>
          right
          intro x y hr
          cases hr with
          | f hg hp hx hy =>
            have hp' : a.base%2=1 := hpar.symm.trans hp
            have hh : check fuel d n (fA a) (fB a b)=true := by
              have hc := h
              simp only [check,hn,hn1,hu,hbase,hp',ite_false,ite_true,Bool.and_eq_true] at hc
              exact hc.1
            obtain ⟨he,he'⟩ := child_f ha hx hy
            rw [he,he']
            exact ih _ _ _ _ hh j hj
          | e hg hp hm hx hy =>
            have hp' : a.base%2≠1 := by omega
            have hm' : b.base%4=2 := hmod.symm.trans hm
            have hh : check fuel d n (eA a b) (eB b)=true := by
              simpa only [check,hn,hn1,hu,hbase,hp',hm',ite_false,ite_true] using h
            obtain ⟨he,he'⟩ := child_e ha hb hx hy
            rw [he,he']
            exact ih _ _ _ _ hh j hj
          | s hg hp hm hx hy =>
            have hp' : a.base%2=1 := hpar.symm.trans hp
            have hm' : b.base%4=2 := hmod.symm.trans hm
            have hh : check fuel d n (sA a b) (sB b)=true := by
              have hc := h
              simp only [check,hn,hn1,hu,hbase,hp',hm',ite_false,ite_true,Bool.and_eq_true] at hc
              exact hc.2
            obtain ⟨he,he'⟩ := child_s ha hb hx hy
            rw [he,he']
            exact ih _ _ _ _ hh j hj
    · have hh := h
      simp [check,hn,hn1,hu,Bool.and_eq_true] at hh
      by_cases he : j%2=0
      · have hj' : j/2<(n+1)/2 := by omega
        have hc := ih _ _ _ _ hh.1 (j/2) hj'
        rw [show (a.split 0).at (j/2)=a.at j from (at_split a 0 (j/2)).trans (congrArg a.at (by omega)),show (b.split 0).at (j/2)=b.at j from (at_split b 0 (j/2)).trans (congrArg b.at (by omega))] at hc
        exact hc
      · have hj' : j/2<n/2 := by omega
        have hc := ih _ _ _ _ hh.2 (j/2) hj'
        rw [show (a.split 1).at (j/2)=a.at j from (at_split a 1 (j/2)).trans (congrArg a.at (by omega)),show (b.split 1).at (j/2)=b.at j from (at_split b 1 (j/2)).trans (congrArg b.at (by omega))] at hc
        exact hc

/-- The actual branch29 exponent parameter is c=3k+4. -/
def branch29A (r m : Nat) : Lin := ⟨-96*(m:Int),-99-96*(r:Int)⟩
def branch29B (r m : Nat) : Lin := ⟨-192*(m:Int),-201-192*(r:Int)⟩

theorem branch29_closed (fuel d n r m : Nat)
    (h : check fuel d n (branch29A r m) (branch29B r m)=true)
    (j : Nat) (hj : j<n) :
    Closed d (29-32*(3*((r+m*j:Nat):Int)+4)) (55-64*(3*((r+m*j:Nat):Int)+4)) := by
  have hc := check_sound fuel d n _ _ h j hj
  have ha : (branch29A r m).at j=29-32*(3*((r+m*j:Nat):Int)+4) := by
    simp only [branch29A,Lin.at,Int.natCast_add,Int.natCast_mul,Int.mul_add,Int.mul_assoc]; omega
  have hb : (branch29B r m).at j=55-64*(3*((r+m*j:Nat):Int)+4) := by
    simp only [branch29B,Lin.at,Int.natCast_add,Int.natCast_mul,Int.mul_add,Int.mul_assoc]; omega
  rwa [ha,hb] at hc

#print axioms check_sound
#print axioms branch29_closed
end Signed429.AffineCert
