import SignedLift

namespace Signed429.NatCert

def a (u : Nat) : Int := -(u:Int)-3
def b (v : Nat) : Int := 3-(v:Int)

-- Modulo 32 suffices for every forbidden pair.
def badMask : Nat := 178359358080922944713419486158688505834424086855310376826865787059334253679585682509733169291834938467100998721189725498840880452761055646929290662080629083315932826092321170900491130290441614427151620425868397133150124557481796171352260417223197970320509775452095981257663627372710178262524672576520380743680

def fastBad (u v : Nat) : Bool := badMask.testBit ((u%32)*32+v%32)

private theorem fastBad_small : (List.range 32).all (fun u =>
    (List.range 32).all (fun v => fastBad u v == decide (bad (a u) (b v)))) = true := by
  decide +kernel

private theorem bad_mod (u v : Nat) : bad (a u) (b v) ↔ bad (a (u%32)) (b (v%32)) := by
  have hu : ((u%32:Nat):Int)%32 = (u:Int)%32 := by omega
  have hv : ((v%32:Nat):Int)%32 = (v:Int)%32 := by omega
  have hA : (a u-a (u%32))%32=0 := by unfold a; omega
  have hB : (b v-b (v%32))%32=0 := by unfold b; omega
  have h := bad_shift (a:=a (u%32)) (b:=b (v%32)) hA hB
  simpa only [Int.sub_add_cancel] using h

theorem fastBad_iff (u v : Nat) : fastBad u v = true ↔ bad (a u) (b v) := by
  have h₁ := List.all_eq_true.mp fastBad_small (u%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have h₂ := List.all_eq_true.mp h₁ (v%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have h₃ : fastBad (u%32) (v%32) = decide (bad (a (u%32)) (b (v%32))) := beq_iff_eq.mp h₂
  have h₄ : fastBad u v=fastBad (u%32) (v%32) := by simp [fastBad]
  rw [h₄,h₃]
  rw [bad_mod u v]
  exact decide_eq_true_iff


/-- Natural coordinates for a single exact signed-tree check. -/
def point : Nat → Nat → Nat → Bool
  | 0,u,v => fastBad u v
  | d+1,u,v =>
    if fastBad u v then true
    else if u%2=0 then
      point d (u/2) (v+u+3) &&
        (if v%4=1 then point d (u+(v+23)/4) (v/2) else true)
    else if v%4=1 then point d (u+(v+11)/4) ((v+3)/2) else true

theorem point_sound (d u v : Nat) (h : point d u v=true) : Closed d (a u) (b v) := by
  induction d generalizing u v with
  | zero => exact (fastBad_iff u v).mp h
  | succ d ih =>
    by_cases hb : fastBad u v=true
    · exact Or.inl ((fastBad_iff u v).mp hb)
    · have hfalse : fastBad u v=false := by cases hval : fastBad u v <;> simp_all
      right
      intro x y hr
      cases hr with
      | f hg hp hx hy =>
        have hp' : u%2=0 := by unfold a at hp; omega
        have hh := h
        simp only [point,hfalse,hp',ite_true,Bool.false_eq_true,ite_false,Bool.and_eq_true] at hh
        have hc := ih _ _ hh.1
        have hx' : x=a (u/2) := by unfold a at *; omega
        have hy' : y=b (v+u+3) := by unfold a b at *; omega
        rwa [←hx',←hy'] at hc
      | e hg hp hm hx hy =>
        have hp' : u%2≠0 := by unfold a at hp; omega
        have hm' : v%4=1 := by unfold b at hm; omega
        have hc := ih _ _ (show point d (u+(v+11)/4) ((v+3)/2)=true from by simpa [point,hfalse,hp',hm'] using h)
        have hx' : x=a (u+(v+11)/4) := by unfold a b at *; omega
        have hy' : y=b ((v+3)/2) := by unfold b at *; omega
        rwa [←hx',←hy'] at hc
      | s hg hp hm hx hy =>
        have hp' : u%2=0 := by unfold a at hp; omega
        have hm' : v%4=1 := by unfold b at hm; omega
        have hh := h
        simp only [point,hfalse,hp',hm',ite_true,Bool.false_eq_true,ite_false,Bool.and_eq_true] at hh
        have hc := ih _ _ hh.2
        have hx' : x=a (u+(v+23)/4) := by unfold a b at *; omega
        have hy' : y=b (v/2) := by unfold b at *; omega
        rwa [←hx',←hy'] at hc

structure Lin where
  slope : Nat
  base : Nat
  deriving Repr

def Lin.at (p : Lin) (j : Nat) : Nat := p.slope*j+p.base
def Lin.add (p q : Lin) : Lin := ⟨p.slope+q.slope,p.base+q.base⟩
def Lin.shift (p : Lin) (k : Nat) : Lin := ⟨p.slope,p.base+k⟩
def Lin.div (p : Lin) (k : Nat) : Lin := ⟨p.slope/k,p.base/k⟩
def Lin.split (p : Lin) (bit : Nat) : Lin := ⟨2*p.slope,p.base+bit*p.slope⟩

@[simp] theorem at_zero (p : Lin) : p.at 0=p.base := by simp [Lin.at]
@[simp] theorem at_add (p q : Lin) (j : Nat) : (p.add q).at j=p.at j+q.at j := by simp [Lin.at,Lin.add,Nat.add_mul]; omega
@[simp] theorem at_shift (p : Lin) (k j : Nat) : (p.shift k).at j=p.at j+k := by simp [Lin.at,Lin.shift,Nat.add_assoc]
@[simp] theorem at_split (p : Lin) (bit j : Nat) : (p.split bit).at j=p.at (2*j+bit) := by simp only [Lin.at,Lin.split,Nat.mul_add]; ac_rfl

theorem at_div (p : Lin) (k j : Nat) (hk : 0<k) (h : k ∣ p.slope) : (p.div k).at j=p.at j/k := by
  obtain ⟨m,hm⟩ := h
  simp only [Lin.at,Lin.div,hm,Nat.mul_assoc]
  rw [Nat.mul_div_cancel_left _ hk, Nat.add_comm (k*(m*j)) p.base, Nat.add_mul_div_left _ _ hk]
  exact Nat.add_comm _ _

def uniform (u v : Lin) : Bool := u.slope%32==0 && v.slope%32==0

def check : Nat → Nat → Nat → Lin → Lin → Bool
  | 0,_,_,_,_ => false
  | fuel+1,d,n,u,v =>
    if n==0 then true
    else if n==1 then point d u.base v.base
    else if uniform u v then
      if fastBad u.base v.base then true
      else match d with
      | 0 => false
      | d+1 =>
        if u.base%2==0 then
          check fuel d n (u.div 2) ((u.add v).shift 3) &&
            (if v.base%4==1 then check fuel d n (u.add ((v.shift 23).div 4)) (v.div 2) else true)
        else if v.base%4==1 then check fuel d n (u.add ((v.shift 11).div 4)) ((v.shift 3).div 2) else true
    else check fuel d ((n+1)/2) (u.split 0) (v.split 0) &&
         check fuel d (n/2) (u.split 1) (v.split 1)


private theorem uniform_facts {u v : Lin} (h : uniform u v=true) (j : Nat) :
    fastBad (u.at j) (v.at j)=fastBad u.base v.base ∧
    (u.at j)%2=u.base%2 ∧ (v.at j)%4=v.base%4 ∧
    u.slope%32=0 ∧ v.slope%32=0 := by
  have hh : u.slope%32=0 ∧ v.slope%32=0 := by simpa [uniform] using h
  have hu : (u.slope*j)%32=0 := by rw [Nat.mul_mod,hh.1]; simp
  have hv : (v.slope*j)%32=0 := by rw [Nat.mul_mod,hh.2]; simp
  have ha : (u.at j)%32=u.base%32 := by unfold Lin.at; omega
  have hb : (v.at j)%32=v.base%32 := by unfold Lin.at; omega
  refine ⟨by simp [fastBad,ha,hb],?_,?_,hh.1,hh.2⟩ <;> omega

/-- The fast, positive-coordinate checker proves the same universal Closed
statement for all natural affine parameterizations of the signed quadrant. -/
theorem check_sound (fuel d n : Nat) (u v : Lin) (h : check fuel d n u v=true)
    (j : Nat) (hj : j<n) : Closed d (a (u.at j)) (b (v.at j)) := by
  induction fuel generalizing d n u v j with
  | zero => simp [check] at h
  | succ fuel ih =>
    have hn : n≠0 := by omega
    by_cases hn1 : n=1
    · have hz : j=0 := by omega
      subst j
      simp [check,hn1] at h
      simpa using point_sound d u.base v.base h
    by_cases hu : uniform u v=true
    · obtain ⟨hbad,hpar,hmod,ha,hb⟩ := uniform_facts hu j
      by_cases hbase : fastBad u.base v.base=true
      · have hc := (fastBad_iff (u.at j) (v.at j)).mp (hbad.trans hbase)
        cases d with
        | zero => exact hc
        | succ d => exact Or.inl hc
      · have hbase' : fastBad u.base v.base=false := by cases hv : fastBad u.base v.base <;> simp_all
        have hd2 : 2 ∣ u.slope := by omega
        have hv2 : 2 ∣ v.slope := by omega
        have hv4 : 4 ∣ v.slope := by omega
        cases d with
        | zero => simp [check,hn,hn1,hu,hbase'] at h
        | succ d =>
          right
          intro x y hr
          cases hr with
          | f hg hp hx hy =>
            have hpu : (u.at j)%2=0 := by unfold a at hp; omega
            have hp' : u.base%2=0 := by omega
            have hh := h
            simp [check,hn,hn1,hu,hbase',hp',Bool.and_eq_true] at hh
            have hc := ih _ _ _ _ hh.1 j hj
            rw [at_div _ _ _ (by decide) hd2,at_shift,at_add] at hc
            have hx' : x=a (u.at j/2) := by unfold a at *; omega
            have hy' : y=b (u.at j+v.at j+3) := by unfold a b at *; omega
            rwa [←hx',←hy'] at hc
          | e hg hp hm hx hy =>
            have hpu : (u.at j)%2≠0 := by unfold a at hp; omega
            have hp' : u.base%2≠0 := by omega
            have hmv : (v.at j)%4=1 := by unfold b at hm; omega
            have hm' : v.base%4=1 := by omega
            have hh : check fuel d n (u.add ((v.shift 11).div 4)) ((v.shift 3).div 2)=true := by
              simpa [check,hn,hn1,hu,hbase',hp',hm'] using h
            have hc := ih _ _ _ _ hh j hj
            rw [at_add,at_div _ _ _ (by decide) (show 4 ∣ (v.shift 11).slope from hv4),at_shift,
                at_div _ _ _ (by decide) (show 2 ∣ (v.shift 3).slope from hv2),at_shift] at hc
            have hx' : x=a (u.at j+(v.at j+11)/4) := by unfold a b at *; omega
            have hy' : y=b ((v.at j+3)/2) := by unfold b at *; omega
            rwa [←hx',←hy'] at hc
          | s hg hp hm hx hy =>
            have hpu : (u.at j)%2=0 := by unfold a at hp; omega
            have hp' : u.base%2=0 := by omega
            have hmv : (v.at j)%4=1 := by unfold b at hm; omega
            have hm' : v.base%4=1 := by omega
            have hh := h
            simp [check,hn,hn1,hu,hbase',hp',hm',Bool.and_eq_true] at hh
            have hc := ih _ _ _ _ hh.2 j hj
            rw [at_add,at_div _ _ _ (by decide) (show 4 ∣ (v.shift 23).slope from hv4),at_shift,
                at_div _ _ _ (by decide) hv2] at hc
            have hx' : x=a (u.at j+(v.at j+23)/4) := by unfold a b at *; omega
            have hy' : y=b (v.at j/2) := by unfold b at *; omega
            rwa [←hx',←hy'] at hc
    · have hh := h
      simp [check,hn,hn1,hu,Bool.and_eq_true] at hh
      by_cases he : j%2=0
      · have hc := ih _ _ _ _ hh.1 (j/2) (by omega)
        simpa only [at_split,show 2*(j/2)+0=j by omega] using hc
      · have hc := ih _ _ _ _ hh.2 (j/2) (by omega)
        simpa only [at_split,show 2*(j/2)+1=j by omega] using hc

def branch29U (r m : Nat) : Lin := ⟨96*m,96+96*r⟩
def branch29V (r m : Nat) : Lin := ⟨192*m,204+192*r⟩

theorem branch29_closed (fuel d n r m : Nat)
    (h : check fuel d n (branch29U r m) (branch29V r m)=true)
    (j : Nat) (hj : j<n) :
    Closed d (29-32*(3*((r+m*j:Nat):Int)+4)) (55-64*(3*((r+m*j:Nat):Int)+4)) := by
  have hc := check_sound fuel d n _ _ h j hj
  have ha : a ((branch29U r m).at j)=29-32*(3*((r+m*j:Nat):Int)+4) := by
    simp only [a,branch29U,Lin.at,Int.natCast_add,Int.natCast_mul,Int.mul_add,Int.mul_assoc]; omega
  have hb : b ((branch29V r m).at j)=55-64*(3*((r+m*j:Nat):Int)+4) := by
    simp only [b,branch29V,Lin.at,Int.natCast_add,Int.natCast_mul,Int.mul_add,Int.mul_assoc]; omega
  rwa [ha,hb] at hc

#print axioms fastBad_iff
#print axioms point_sound
#print axioms check_sound
#print axioms branch29_closed
end Signed429.NatCert
