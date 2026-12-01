import AffineSplitCertificate
import AffineScaledBounds
import PackedHighCertificate

namespace BB6.Agent10.AffineSplit

/-- The high coefficient is truncated before shifting; no absolute-level
    power is constructed when its shift is beyond the required precision. -/
def lowHigh (c s m : Nat) : Nat :=
  if m≤s then 0 else (c%2^(m-s)) <<< s

theorem lowHigh_eq (c s m : Nat) : lowHigh c s m=(2^s*c)%2^m := by
  unfold lowHigh
  split
  · rename_i h
    have hd : 2^m∣2^s*c := Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.dvd_mul_right _ _)
    exact (Nat.mod_eq_zero_of_dvd hd).symm
  · rename_i h
    rw [Nat.shiftLeft_eq]
    have hp : 2^m=2^s*2^(m-s) := by
      rw [←Nat.pow_add,show s+(m-s)=m by omega]
    have hr : 2^s*(c%2^(m-s))<2^m := by
      rw [hp]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
    have hc : 2^s*c=2^s*(c%2^(m-s))+2^m*(c/2^(m-s)) := by
      rw [hp, Nat.mul_assoc,←Nat.mul_add]
      exact congrArg (fun z : Nat => 2^s*z) (Nat.mod_add_div c (2^(m-s))).symm
    have hz : (2^m*(c/2^(m-s)))%2^m=0 := Nat.mod_eq_zero_of_dvd ⟨_,rfl⟩
    rw [hc,Nat.add_mod,Nat.mod_eq_of_lt hr,hz,Nat.add_zero,Nat.mod_eq_of_lt hr,Nat.mul_comm]

private theorem add_mod_right_mod (a b M : Nat) :
    (a+b%M)%M=(a+b)%M := by
  rw [Nat.add_mod a (b%M),Nat.mod_mod,←Nat.add_mod]

def lowSum (k xl m : Nat) : Nat :=
  (xl+lowHigh 1 (k+4) m+(2*k+5))%2^m

theorem lowSum_eq (k xl m : Nat) : lowSum k xl m=(xl+seam k)%2^m := by
  unfold lowSum seam
  rw [lowHigh_eq,Nat.mul_one,show 2^(k+4)=16*2^k by rw [Nat.pow_add]; simp [Nat.mul_comm]]
  rw [show xl+(16*2^k)%2^m+(2*k+5) = (xl+(2*k+5))+(16*2^k)%2^m by ac_rfl,
    add_mod_right_mod]
  congr 1
  omega

/-- Only h+m bits of the affine numerator are needed to obtain m bits
    of the midpoint. This is equivalent to the unbounded expression used
    in the accepted certificate specification. -/
def midpointLow (f : Affine) (xl m : Nat) : Nat :=
  let bits := f.h+m
  ((f.p*(xl%2^bits)+f.b+lowHigh f.c (f.k0+4) bits)%2^bits) >>> f.h

theorem midpointLow_eq (f : Affine) (xl m : Nat) :
    midpointLow f xl m=(f.p*xl+f.b+2^(f.k0+4)*f.c)/2^f.h%2^m := by
  unfold midpointLow
  dsimp only
  rw [Nat.shiftRight_eq_div_pow,lowHigh_eq,add_mod_right_mod]
  let M := 2^(f.h+m)
  have hm : (f.p*(xl%M))%M=(f.p*xl)%M := by
    rw [Nat.mul_mod f.p (xl%M),Nat.mod_mod,←Nat.mul_mod]
  have hs : (f.p*(xl%M)+f.b)%M=(f.p*xl+f.b)%M := by
    rw [Nat.add_mod (f.p*(xl%M)),hm,←Nat.add_mod]
  have he : (f.p*(xl%M)+f.b+2^(f.k0+4)*f.c)%M =
      (f.p*xl+f.b+2^(f.k0+4)*f.c)%M := by
    rw [Nat.add_mod (f.p*(xl%M)+f.b),hs,←Nat.add_mod]
  change ((f.p*(xl%M)+f.b+2^(f.k0+4)*f.c)%M)/2^f.h=_
  rw [he,show M=2^f.h*2^m by simp [M,Nat.pow_add],Nat.mod_mul_right_div_self]

/-- Implement powers-of-two multiplication by shifts in the hot join. -/
def fastJoin (f g : Affine) : Affine :=
  ⟨g.p*f.p,g.p*f.b+(g.b <<< f.h),
    g.p*f.c+(g.c <<< (f.h+g.k0-f.k0)),f.h+g.h,f.k0,g.k1⟩

theorem fastJoin_eq (f g : Affine) : fastJoin f g=f.join g := by
  simp [fastJoin,Affine.join,Nat.shiftLeft_eq,Nat.mul_comm]

def gateCeil (p k j : Nat) : Nat :=
  8*2^p*2^(j-k)-scaledFloor p k (2*j+3)

private theorem gate_bound' (k : Nat) : 2*k+3≤8*2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem gateCeil_lower (p k j : Nat) (hkj : k≤j) :
    2^p*gate j≤gateCeil p k j*2^k :=
  (gate_rounded p k j (2*j+3) hkj (gate_bound' j)).1

theorem gateCeil_upper (p k j u : Nat) (hkj : k≤j)
    (hu : u<gateCeil p k j) : u*2^k<2^p*gate j := by
  have hh : 8*2^p*2^(j-k)-scaledCeil p k (2*j+3)<8*2^p*2^(j-k)+1 := by omega
  exact ((gate_rounded p k j (2*j+3) hkj (gate_bound' j)).2
    u (8*2^p*2^(j-k)+1) hu hh).1

def scanVal : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, x => if x%2=1 then 0 else 1+scanVal fuel (x/2)

def scanDelta (p k l : Nat) : Nat → Nat → Nat
  | 0, d => d
  | fuel+1, d =>
    if gateCeil p k (k+d+1)≤l then scanDelta p k l fuel (d+1) else d

def ceilShift (n s : Nat) : Nat := (n+(2^s-1)) >>> s

def cap (n : Nat) : Nat := 4*n+128

/-- Proof fields are erased during ordinary execution. The caller cannot
    obtain a successful summary unless it carries an exact Cert witness. -/
structure Checked (p k xl m l u n : Nat) where
  f : Affine
  lo : Nat
  hi : Nat
  startLevel : f.k0=k
  levelMono : k≤f.k1
  cert : Cert (2^p) k xl m l u n f lo hi

/-- Bounded valuation search and outward integer rounding. Every
    proposed numerical condition is explicitly checked; scan exhaustion,
    a bad level, or insufficient low precision returns none. -/
def checkLeaf (p k xl m l u : Nat) : Option (Checked p k xl m l u 1) := by
  let H := scanVal 39 (lowSum k xl m)
  let P := 2^p
  let fl := scaledFloor p k (2*k+5)
  let fu := scaledCeil p k (2*k+5)
  let a := 3^(H-1)
  let l1 := (a*(l+16*P+fl)) >>> H
  let u1 := ceilShift (a*(u+16*P+fu)) H
  let d := scanDelta p k l1 40 0
  let l2 := l1 >>> d
  let u2 := ceilShift u1 d
  exact if h : 0<H ∧ H<m ∧ H≤38 ∧
      (lowSum k xl m)%2^(H+1)=2^H ∧
      gateCeil p k k<l ∧
      2^H*l1≤a*(l+16*P+fl) ∧ a*(u+16*P+fu)≤2^H*u1 ∧
      gateCeil p k (k+d)≤l1 ∧ u1<gateCeil p k (k+d+1) ∧
      l2*2^d≤l1 ∧ u1≤u2*2^d then
    by
      rcases h with ⟨hH,hm,_,hv,hlo,hl,hu,hgl,hgu,hrl,hru⟩
      have hlo' : P*gate k<l*2^k :=
        Nat.lt_of_le_of_lt (gateCeil_lower p k k (Nat.le_refl k))
          (Nat.mul_lt_mul_of_pos_right hlo (Nat.pow_pos (by decide)))
      have hv' : ((xl+seam k)%2^m)%2^(H+1)=2^H := by rw [←lowSum_eq]; exact hv
      have hgl' : P*gate (k+d)≤l1*2^k :=
        Nat.le_trans (gateCeil_lower p k (k+d) (by omega)) (Nat.mul_le_mul_right _ hgl)
      have hgu' : u1*2^k<P*gate (k+d+1) := gateCeil_upper p k (k+d+1) u1 (by omega) hgu
      have hf : fl*2^k≤P*(2*k+5) := (scaledFloor_bounds p k (2*k+5)).1
      have hc : P*(2*k+5)≤fu*2^k := scaledCeil_bound p k (2*k+5)
      exact some ⟨⟨a,a*(2*k+5),a,H,k,k+d⟩,l2,u2,rfl,by change k≤k+d; omega,
        Cert.leaf hlo' hH hm hv' hf hc hl hu hgl' hgu' hrl hru⟩
  else none

/-- Divide-and-conquer construction, with logarithmic recursion depth.
    The input word is not a trace: only an initial residue and count are
    required. No guessed valuations or full intermediate tape integers. -/
def check (p : Nat) : (fuel k xl m l u n : Nat) → Option (Checked p k xl m l u n)
  | 0, _, _, _, _, _, _ => none
  | fuel+1, k, xl, m, l, u, n =>
    if hn : n=1 then by subst n; exact checkLeaf p k xl m l u
    else if 1<n then
      let n1 := n/2
      let n2 := n-n1
      let m1 := min m (cap n1)
      match check p fuel k (xl%2^m1) m1 l u n1 with
      | none => none
      | some left =>
        if hm : left.f.h<m then
          let m2 := min (m-left.f.h) (cap n2)
          match check p fuel left.f.k1 (midpointLow left.f xl m2) m2 left.lo left.hi n2 with
          | none => none
          | some right => by
            have hm1 : m1≤m := Nat.min_le_left _ _
            have hm2 : left.f.h+m2≤m := by
              have hh : m2≤m-left.f.h := Nat.min_le_left _ _
              omega
            have hsum : n1+n2=n := by dsimp [n1,n2]; omega
            have cr : Cert (2^p) left.f.k1
                ((left.f.p*xl+left.f.b+2^(left.f.k0+4)*left.f.c)/2^left.f.h%2^m2)
                m2 left.lo left.hi n2 right.f right.lo right.hi := by
              rw [←midpointLow_eq]
              exact right.cert
            have hc : Cert (2^p) k xl m l u (n1+n2) (left.f.join right.f) right.lo right.hi :=
              Cert.split hm1 hm2 left.startLevel left.levelMono right.startLevel left.cert cr
            refine some ⟨fastJoin left.f right.f,right.lo,right.hi,?_,?_,?_⟩
            · exact left.startLevel
            · exact Nat.le_trans left.levelMono right.levelMono
            · rw [fastJoin_eq,←hsum]
              exact hc
        else none
    else none

def rootCheck (n : Nat) : Option (Checked 60 0 9 (cap n) (9*2^60) (9*2^60) n) :=
  check 60 64 0 9 (cap n) (9*2^60) (9*2^60) n

def rootLevel (n : Nat) : Option Nat := (rootCheck n).map (fun c => c.f.k1)

theorem rootChecked_sound (n : Nat)
    (c : Checked 60 0 9 (cap n) (9*2^60) (9*2^60) n) :
    ∃ z, CascadeFastReturn.runBit 2 n=some z ∧
      gate c.f.k1≤2*z+5 ∧ 2*z+5<gate (c.f.k1+1) := by
  obtain ⟨z,hz,_,_,hl,hu⟩ := certificate_sound c.cert (by decide) 2
    (by decide) (by unfold Encl; decide) (by rfl)
  exact ⟨z,hz,hl,hu⟩

theorem rootLevel_sound (n k : Nat) (h : rootLevel n=some k) :
    ∃ z, CascadeFastReturn.runBit 2 n=some z ∧ gate k≤2*z+5 ∧ 2*z+5<gate (k+1) := by
  unfold rootLevel at h
  cases hc : rootCheck n with
  | none => simp [hc] at h
  | some c =>
    simp [hc] at h
    rw [←h]
    exact rootChecked_sound n c

theorem runBit_path (h n z : Nat) (hr : CascadeFastReturn.runBit h n=some z) :
    CascadeResetShield.Path CascadeResetShield.Edge h z := by
  induction n generalizing z with
  | zero =>
    simp [CascadeFastReturn.runBit] at hr
    subst z
    exact .refl h
  | succ n ih =>
    simp only [CascadeFastReturn.runBit] at hr
    cases he : CascadeFastReturn.runBit h n with
    | none => simp [he] at hr
    | some y =>
      have ho : CascadeFastReturn.bitOutcome y=some z := by simpa [he] using hr
      have hs := CascadeFastReturn.bitOutcome_sound y
      rw [ho] at hs
      have hp := CascadeResetInverse.reset_parent_necessary y z hs
      exact CascadeResetShield.path_trans (ih y he) (.step hp (.refl z))

private theorem gate_step_lt (i : Nat) : gate i<gate (i+1) := by
  unfold gate
  have hp : 1≤2^i := Nat.one_le_pow _ _ (by decide)
  have hb := gate_bound' i
  have hb' := gate_bound' (i+1)
  rw [Nat.pow_succ] at hb' ⊢
  omega

private theorem gate_lt_of_lt (N k : Nat) (h : N<k) : gate N<gate k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : N=k
    · subst k
      exact gate_step_lt N
    · exact Nat.lt_trans (ih (by omega)) (gate_step_lt k)

private theorem fatal_nat_bound (N : Nat) : N+4≤4*2^N := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [Nat.pow_succ]
    have hp : 1≤2^N := Nat.one_le_pow _ _ (by decide)
    omega

/-- The output level alone is enough for a source-level finite cutoff:
    a certified endpoint at level k excludes every fatal index <k. -/
theorem endpoint_fatal_exclusion (n k N z : Nat)
    (hz : CascadeFastReturn.runBit 2 n=some z) (hl : gate k≤2*z+5)
    (hN : N<k) (j : Nat) (hj : j≤N) :
    ¬ CascadeSweep.ReachC (2,0) (4*2^j-j-4,0) := by
  have hmono : gate N<gate k := gate_lt_of_lt N k hN
  have hgt : gate N<2*z+5 := Nat.lt_of_lt_of_le hmono hl
  have he : gate N=2*CascadeResetShield.fatal N+5 := by
    unfold gate CascadeResetShield.fatal
    have hb := fatal_nat_bound N
    omega
  rw [he] at hgt
  have hf : CascadeResetShield.fatal N<z := by omega
  exact CascadePeriodic.source_fatal_exclusion_of_path z N (runBit_path 2 n z hz) hf j hj

theorem rootLevel_fatal_exclusion (n k N : Nat) (hc : rootLevel n=some k)
    (hN : N<k) (j : Nat) (hj : j≤N) :
    ¬ CascadeSweep.ReachC (2,0) (4*2^j-j-4,0) := by
  obtain ⟨z,hz,hl,_⟩ := rootLevel_sound n k hc
  exact endpoint_fatal_exclusion n k N z hz hl hN j hj

#print axioms endpoint_fatal_exclusion
#print axioms lowHigh_eq
#print axioms lowSum_eq
#print axioms midpointLow_eq
#print axioms fastJoin_eq
#print axioms gateCeil_lower
#print axioms gateCeil_upper
#print axioms rootLevel_sound
#print axioms rootLevel_fatal_exclusion

end BB6.Agent10.AffineSplit
