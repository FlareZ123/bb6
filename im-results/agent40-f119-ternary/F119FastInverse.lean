import F119InverseTree
import F119LinearLift

namespace F119FastInverse
open F119 F119AffineInverse F119AffineRoot F119ThirdArithmetic F119ThirdRoot
open F119InverseTree AffinePeriodLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def liftD (f : Family) (h : Nat) := Nat.gcd f.D (3*3^h+1)
def liftE (f : Family) (h : Nat) := mmod f h / liftD f h

-- The period modulo the least common multiple is at most 2*(h+1)
-- when 3^L=1 mod D. The executable search is checked, not trusted.
def basePeriod (f : Family) (h : Nat) :=
  (((List.range (2*(h+1))).find? fun j =>
    powmod 3 (f.L*(j+1)) (liftE f h)==1).getD (2*(h+1)))+1
def liftB (f : Family) (h : Nat) :=
  (powmod 3 (f.L*basePeriod f h) (mmod f h)-1)/liftE f h
def baseV (f : Family) (h j : Nat) :=
  powmod 3 (f.a+f.L*j+f.shift) (mmod f h)
def liftC (f : Family) (h j : Nat) := baseV f h j * liftB f h
def delta (f : Family) (h r j : Nat) :=
  liftDelta (liftE f h) (liftD f h) (baseV f h j) (off f h r)
def liftQ (f : Family) (h j : Nat) := linPeriod (liftD f h) (liftC f h j)
def liftI (f : Family) (h r j : Nat) :=
  linResidue (liftD f h) (liftC f h j) (delta f h r j)
def nextFast (f : Family) (h r j : Nat) : Family :=
  ⟨mmod f h, 3^h*(3*f.C+f.D*(3*(h+3+(if r=2 then 1 else 0))-r)),
    f.shift+h+1, f.a+f.L*(j+basePeriod f h*liftI f h r j),
    f.L*(basePeriod f h*liftQ f h j)⟩
def branchOK (f : Family) (h r j : Nat) : Prop :=
  baseV f h j % liftE f h = off f h r % liftE f h ∧
  delta f h r j % linDiv (liftD f h) (liftC f h j) = 0
instance (f : Family) (h r j : Nat) : Decidable (branchOK f h r j) := by
  unfold branchOK
  infer_instance

def fastChildren (f : Family) : List Family :=
  (List.range (highCut f)).flatMap fun h =>
    (List.range 2).flatMap fun r =>
      (List.range (basePeriod f h)).filterMap fun j =>
        if branchOK f h (r+1) j then some (nextFast f h (r+1) j) else none

def ModReady (f : Family) (h : Nat) : Prop :=
  0<liftD f h ∧ 0<liftE f h ∧ liftD f h ∣ liftE f h ∧
  mmod f h=liftE f h*liftD f h ∧ 0<basePeriod f h ∧
  powmod 3 (f.L*basePeriod f h) (mmod f h)=1+liftE f h*liftB f h ∧
  ∀ j : Fin (basePeriod f h), LinReady (liftD f h) (liftC f h j.val)
instance (f : Family) (h : Nat) : Decidable (ModReady f h) := by
  unfold ModReady
  infer_instance

def FastReady (f : Family) (K : Nat) : Prop :=
  0<f.D ∧ f.D%3≠0 ∧ 0<f.L ∧ f.a<f.L ∧
  2≤highCut f ∧ 2*(f.C+f.D*(highCut f+4))<3^(highCut f) ∧
  2≤excCut f ∧ budget f.D f.C (excCut f)<3^(excCut f) ∧
  f.D*maxExceptional (excCut f)+f.C<3^(K+f.shift) ∧
  f.D*4+f.C<3^(K+f.shift) ∧
  ∀ h : Fin (highCut f), ModReady f h.val
instance (f : Family) (K : Nat) : Decidable (FastReady f K) := by
  unfold FastReady
  infer_instance

theorem power_split (m L a s q j i : Nat) :
    3^(a+L*(j+q*i)+s)%m =
    (powmod 3 (a+L*j+s) m * (3^(L*q))^i)%m := by
  have he : a+L*(j+q*i)+s=(a+L*j+s)+(L*q)*i := by
    rw [Nat.mul_add,Nat.mul_assoc]
    ac_rfl
  rw [he,Nat.pow_add,Nat.pow_mul,powmod_eq]
  simp

theorem fast_congruence {f : Family} {h r k : Nat} (hr : ModReady f h)
    (ha : k%f.L=f.a) (hc : 3^(k+f.shift)%mmod f h=off f h r%mmod f h) :
    ∃ j<basePeriod f h, branchOK f h r j ∧
      k%(nextFast f h r j).L=(nextFast f h r j).a := by
  obtain ⟨hd,hell,hdiv,hm,hq,hB,hlin⟩ := hr
  let q := basePeriod f h
  let t := k/f.L
  let j := t%q
  let i := t/q
  have hj : j<q := Nat.mod_lt _ hq
  have ht : t=j+q*i := (Nat.mod_add_div t q).symm
  have hk : k=f.a+f.L*t := by
    rw [←ha]
    exact (Nat.mod_add_div k f.L).symm
  have hsplit : 3^(k+f.shift)%mmod f h =
      (baseV f h j * (3^(f.L*q))^i)%mmod f h := by
    conv => lhs; rw [hk,ht]
    exact power_split _ _ _ _ _ _ _
  have hB' : 3^(f.L*q)%(liftE f h*liftD f h)=1+liftE f h*liftB f h := by
    rw [←hm,←powmod_eq]
    exact hB
  have hc' : (baseV f h j * (3^(f.L*q))^i)%(liftE f h*liftD f h)=
      off f h r%(liftE f h*liftD f h) := by
    rw [←hm,←hsplit]
    exact hc
  obtain ⟨hv,he,hi⟩ := (target_lift_iff hell hd hdiv hB' (hlin ⟨j,hj⟩)).mp hc'
  refine ⟨j,hj,⟨hv,he⟩,?_⟩
  change k%(f.L*(q*liftQ f h j))=f.a+f.L*(j+q*liftI f h r j)
  rw [progression k f.L (q*liftQ f h j) f.a ha]
  congr 1
  congr 1
  change t%(q*liftQ f h j)=j+q*liftI f h r j
  rw [Nat.mod_mul]
  change j+q*(i%liftQ f h j)=j+q*liftI f h r j
  rw [show i%liftQ f h j=liftI f h r j from hi]

theorem fast_child_exists {f : Family} {k x K : Nat} (hf : FastReady f K)
    (hk : K≤k) (hr : Realizes f k x) :
    ∃ g ∈ fastChildren f, ∃ y, Realizes g k y := by
  obtain ⟨hD,hD3,hL,ha,hH,hgap,hA,hbudget,hN,hroot,hperiod⟩ := hf
  obtain ⟨hclass,hreach,heq⟩ := hr
  have hPow : 3^(K+f.shift)≤3^(k+f.shift) :=
    Nat.pow_le_pow_right (n:=3) (by decide) (by omega)
  generalize ht : (x,1)=target at hreach
  cases hreach with
  | refl =>
    have hx : x=4 := congrArg Prod.fst ht
    rw [hx] at heq
    omega
  | tail hreach he =>
    rw [←ht] at he
    obtain ⟨h,r,t,hh,hrange,htpos,hsrc,hgen⟩ :=
      (edge_iff_branch (H:=highCut f) (A:=excCut f) (root_invariant hreach)
        hD hD3 hH hgap hA hbudget (by omega) heq).mp he
    have hEq : 3^(k+f.shift)=mmod f h*t+off f h r := by
      rw [←heq,hgen]
      unfold generic mmod off
      rw [Nat.mul_assoc f.D (3*3^h+1) t]
      simp only [Nat.mul_add]
      omega
    have hm : 3^(k+f.shift)%mmod f h=off f h r%mmod f h := by
      rw [hEq,Nat.mul_add_mod]
    obtain ⟨j,hj,hOK,hmod⟩ := fast_congruence (hperiod ⟨h,hh⟩) hclass hm
    have hmem : nextFast f h r j ∈ fastChildren f := by
      unfold fastChildren
      apply List.mem_flatMap.mpr
      refine ⟨h,List.mem_range.mpr hh,?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨r-1,List.mem_range.mpr (by omega),?_⟩
      apply List.mem_filterMap.mpr
      refine ⟨j,List.mem_range.mpr hj,?_⟩
      rw [show r-1+1=r by omega,ite_eq_left hOK]
    refine ⟨nextFast f h r j,hmem,3^h*(3*t+r),hmod,?_,?_⟩
    · rw [hsrc] at hreach
      exact hreach
    · have hscaled := inverse_affine f.D f.C h r t (k+f.shift) hrange (by rw [←hgen]; exact heq)
      simpa only [nextFast,mmod,Nat.add_assoc] using hscaled

def fastGeneration : Nat → List Family
  | 0 => initial
  | n+1 => (fastGeneration n).flatMap fastChildren

theorem fast_depth_realized {n k K : Nat} (hk : K≤k)
    (hready : ∀ d<n, ∀ f ∈ fastGeneration d, FastReady f K)
    (hr : ∃ f ∈ initial, ∃ x, Realizes f k x) :
    ∃ f ∈ fastGeneration n, ∃ x, Realizes f k x := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    obtain ⟨f,hf,x,hx⟩ := ih (fun d hd => hready d (by omega))
    obtain ⟨g,hg,y,hy⟩ := fast_child_exists (hready n (by omega) f hf) hk hx
    exact ⟨g,List.mem_flatMap.mpr ⟨f,hf,hg⟩,y,hy⟩

theorem root_fast_family {n k : Nat} (hc : F119RootInverse2.secondClasses k)
    (hr : MacroReach start (3^k,1))
    (hready : ∀ d<n, ∀ f ∈ fastGeneration d, FastReady f 39) :
    ∃ f ∈ fastGeneration n, ∃ x, Realizes f k x := by
  have hk12 := large_terminal_exponent hc hr
  have h3 := root_third_class hc hr
  unfold thirdClasses at h3
  have hk39 : 39≤k := by omega
  exact fast_depth_realized hk39 hready (initial_realized hk12 hc hr)

def fastClasses (n k : Nat) : Prop :=
  thirdClasses k ∧ ∃ f ∈ fastGeneration n, k%f.L=f.a

theorem root_halts_iff_fast_classes {n : Nat}
    (hready : ∀ d<n, ∀ f ∈ fastGeneration d, FastReady f 39) :
    Halts (.D 0 3 1) ↔ ∃ k, fastClasses n k ∧ MacroReach start (3^k,1) := by
  rw [root_halts_iff_third_classes]
  constructor
  · rintro ⟨k,hk,hr⟩
    have hc : F119RootInverse2.secondClasses k := by
      unfold thirdClasses at hk
      unfold F119RootInverse2.secondClasses
      omega
    obtain ⟨f,hf,x,hrx⟩ := root_fast_family hc hr hready
    exact ⟨k,⟨hk,f,hf,hrx.1⟩,hr⟩
  · rintro ⟨k,hk,hr⟩
    exact ⟨k,hk.1,hr⟩

#print axioms fast_congruence
#print axioms root_halts_iff_fast_classes

end F119FastInverse
