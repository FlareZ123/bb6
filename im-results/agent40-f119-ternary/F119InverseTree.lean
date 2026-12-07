import F119ThirdRoot

namespace F119InverseTree
open F119 F119AffineInverse F119AffineRoot F119ThirdArithmetic F119ThirdRoot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def powmodFuel (b m : Nat) : Nat → Nat → Nat
  | 0,_ => 1%m
  | fuel+1,e =>
    if e=0 then 1%m else
      let v := powmodFuel b m fuel (e/2)
      (v*v*(if e%2=0 then 1 else b))%m

def powmod (b e m : Nat) : Nat := powmodFuel b m (e+1) e

theorem powmodFuel_eq (b m fuel e : Nat) (hf : e<fuel) :
    powmodFuel b m fuel e = b^e%m := by
  induction fuel generalizing e with
  | zero => omega
  | succ fuel ih =>
    rw [powmodFuel]
    split
    · rename_i h
      simp [h]
    · rename_i h
      have hh := Nat.div_lt_self (show 0<e by omega) (show 1<2 by decide)
      rw [ih (e/2) (by omega)]
      have hpar : e%2=0 ∨ e%2=1 := by omega
      have eEq : e=e/2+e/2+e%2 := by omega
      have hp : (if e%2=0 then 1 else b)=b^(e%2) := by
        rcases hpar with hz|ho
        · simp [hz]
        · simp [ho]
      rw [hp]
      have he : b^e=b^(e/2)*b^(e/2)*b^(e%2) := by
        conv => lhs; rw [eEq,Nat.pow_add,Nat.pow_add]
      rw [he]
      let x := b^(e/2)
      let y := b^(e%2)
      change (x%m*(x%m)*y)%m=(x*x*y)%m
      calc
        _ = ((x%m*(x%m))%m*(y%m))%m := Nat.mul_mod _ _ _
        _ = ((x*x)%m*(y%m))%m := congrArg (fun z => z*(y%m)%m) (Nat.mul_mod x x m).symm
        _ = (x*x*y)%m := (Nat.mul_mod (x*x) y m).symm

theorem powmod_eq (b e m : Nat) : powmod b e m = b^e%m :=
  powmodFuel_eq b m (e+1) e (by omega)

structure Family where
  D : Nat
  C : Nat
  shift : Nat
  a : Nat
  L : Nat
deriving DecidableEq, Repr

def mmod (f : Family) (h : Nat) := f.D*(3*3^h+1)
def off (f : Family) (h r : Nat) :=
  f.C+f.D*(3^h*r+h+3+(if r=2 then 1 else 0))

def firstBound (p : Nat → Bool) : Nat := ((List.range 128).find? p).getD 128
def highCut (f : Family) : Nat :=
  firstBound fun h => decide (2≤h ∧ 2*(f.C+f.D*(h+4))<3^h)
def excCut (f : Family) : Nat :=
  firstBound fun a => decide (2≤a ∧ budget f.D f.C a<3^a)
def periodUpper (f : Family) (h : Nat) : Nat :=
  Nat.lcm f.L (2*(h+1))*Nat.gcd f.D (3*3^h+1)/f.L
def relPeriod (f : Family) (h : Nat) : Nat :=
  let u := periodUpper f h
  (((List.range u).find? fun j => powmod 3 (f.L*(j+1)) (mmod f h)==1).getD u)+1

def nextFamily (f : Family) (h r j : Nat) : Family :=
  ⟨mmod f h, 3^h*(3*f.C+f.D*(3*(h+3+(if r=2 then 1 else 0))-r)),
    f.shift+h+1, f.a+f.L*j, f.L*relPeriod f h⟩

def children (f : Family) : List Family :=
  (List.range (highCut f)).flatMap fun h =>
    (List.range 2).flatMap fun r =>
      (List.range (relPeriod f h)).filterMap fun j =>
        if powmod 3 (f.a+f.L*j+f.shift) (mmod f h)=off f h (r+1)%mmod f h
        then some (nextFamily f h (r+1) j) else none

def Ready (f : Family) (K : Nat) : Prop :=
  0<f.D ∧ f.D%3≠0 ∧ 0<f.L ∧ f.a<f.L ∧
  2≤highCut f ∧ 2*(f.C+f.D*(highCut f+4))<3^(highCut f) ∧
  2≤excCut f ∧ budget f.D f.C (excCut f)<3^(excCut f) ∧
  f.D*maxExceptional (excCut f)+f.C<3^(K+f.shift) ∧
  f.D*4+f.C<3^(K+f.shift) ∧
  ∀ h : Fin (highCut f),
    0<relPeriod f h.val ∧ 1<mmod f h.val ∧
    powmod 3 (f.L*relPeriod f h.val) (mmod f h.val)=1

instance (f : Family) (K : Nat) : Decidable (Ready f K) := by
  unfold Ready
  infer_instance

def Realizes (f : Family) (k x : Nat) : Prop :=
  k%f.L=f.a ∧ MacroReach start (x,1) ∧ f.D*x+f.C=3^(k+f.shift)

theorem periodic_shift (m p k s : Nat) (hm : 1<m) (hp : 3^p % m=1) :
    3^(k+s)%m=3^(k%p+s)%m := by
  have he : k+s=p*(k/p)+(k%p+s) := by
    have := Nat.mod_add_div k p
    omega
  conv => lhs; rw [he,Nat.pow_add,Nat.pow_mul,Nat.mul_mod]
  rw [Nat.pow_mod,hp, Nat.one_pow, Nat.mod_eq_of_lt hm, Nat.one_mul, Nat.mod_mod]

theorem progression (k L q a : Nat) (ha : k%L=a) :
    k%(L*q)=a+L*(k/L%q) := by
  have hd : L ∣ L*q := ⟨q,rfl⟩
  have h1 := Nat.mod_mod_of_dvd k hd
  have h2 := Nat.mod_mul_right_div_self k L q
  have h3 := Nat.mod_add_div (k%(L*q)) L
  rw [h1,h2,ha] at h3
  exact h3.symm

theorem child_exists {f : Family} {k x K : Nat} (hf : Ready f K)
    (hk : K≤k) (hr : Realizes f k x) :
    ∃ g ∈ children f, ∃ y, Realizes g k y := by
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
    have hp := hperiod ⟨h,hh⟩
    dsimp at hp
    let q := relPeriod f h
    let j := k/f.L%q
    have hj : j<q := Nat.mod_lt _ hp.1
    have hmod : k%(f.L*q)=f.a+f.L*j := progression k f.L q f.a hclass
    have hEq : 3^(k+f.shift)=mmod f h*t+off f h r := by
      rw [←heq,hgen]
      unfold generic mmod off
      rw [Nat.mul_assoc f.D (3*3^h+1) t]
      simp only [Nat.mul_add]
      omega
    have hm : 3^(k+f.shift)%mmod f h=off f h r%mmod f h := by
      rw [hEq,Nat.mul_add_mod]
    have hper : 3^(f.L*q)%mmod f h=1 := by
      rw [←powmod_eq]
      exact hp.2.2
    have htest : powmod 3 (f.a+f.L*j+f.shift) (mmod f h)=off f h r%mmod f h := by
      rw [powmod_eq,←hmod,←periodic_shift _ _ _ _ hp.2.1 hper]
      exact hm
    have hmem : nextFamily f h r j ∈ children f := by
      unfold children
      apply List.mem_flatMap.mpr
      refine ⟨h,List.mem_range.mpr hh,?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨r-1,List.mem_range.mpr (by omega),?_⟩
      apply List.mem_filterMap.mpr
      refine ⟨j,List.mem_range.mpr hj,?_⟩
      rw [show r-1+1=r by omega,ite_eq_left htest]
    refine ⟨nextFamily f h r j,hmem,3^h*(3*t+r),?_,?_,?_⟩
    · exact hmod
    · rw [hsrc] at hreach
      exact hreach
    · have hscaled := inverse_affine f.D f.C h r t (k+f.shift) hrange (by rw [←hgen]; exact heq)
      simpa only [nextFamily,mmod,Nat.add_assoc] using hscaled

def initial : List Family :=
  [⟨100,681,4,0,60⟩,⟨100,687,4,3,60⟩,⟨100,627,4,39,60⟩,⟨100,741,4,48,60⟩]

def generation : Nat → List Family
  | 0 => initial
  | n+1 => (generation n).flatMap children

theorem initial_realized {k : Nat} (hk : 12≤k)
    (hc : F119RootInverse2.secondClasses k) (hr : MacroReach start (3^k,1)) :
    ∃ f ∈ initial, ∃ x, Realizes f k x := by
  obtain ⟨i,x,hclass,hreach,heq⟩ := second_parent_reaches hk hc hr
  have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases hi with h0|h1|h2|h3
  · have hi : i=(0:Fin 4) := Fin.ext h0
    subst i
    exact ⟨⟨100,681,4,0,60⟩,by simp [initial],x,hclass,hreach,heq⟩
  · have hi : i=(1:Fin 4) := Fin.ext h1
    subst i
    exact ⟨⟨100,687,4,3,60⟩,by simp [initial],x,hclass,hreach,heq⟩
  · have hi : i=(2:Fin 4) := Fin.ext h2
    subst i
    exact ⟨⟨100,627,4,39,60⟩,by simp [initial],x,hclass,hreach,heq⟩
  · have hi : i=(3:Fin 4) := Fin.ext h3
    subst i
    exact ⟨⟨100,741,4,48,60⟩,by simp [initial],x,hclass,hreach,heq⟩

theorem next_realized {fs : List Family} {k K : Nat} (hk : K≤k)
    (hready : ∀ f ∈ fs, Ready f K) (hr : ∃ f ∈ fs, ∃ x, Realizes f k x) :
    ∃ g ∈ fs.flatMap children, ∃ y, Realizes g k y := by
  obtain ⟨f,hf,x,hx⟩ := hr
  obtain ⟨g,hg,y,hy⟩ := child_exists (hready f hf) hk hx
  exact ⟨g,List.mem_flatMap.mpr ⟨f,hf,hg⟩,y,hy⟩

theorem depth_realized {n k K : Nat} (hk : K≤k)
    (hready : ∀ d<n, ∀ f ∈ generation d, Ready f K)
    (hr : ∃ f ∈ initial, ∃ x, Realizes f k x) :
    ∃ f ∈ generation n, ∃ x, Realizes f k x := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    apply next_realized hk (hready n (by omega))
    exact ih (fun d hd => hready d (by omega))

def readyList (n K : Nat) : Bool := (generation n).all fun f => decide (Ready f K)

theorem checked_ready {n K : Nat} (h : readyList n K=true) :
    ∀ f ∈ generation n, Ready f K := by
  intro f hf
  unfold readyList at h
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)


-- Fifth inverse gate: two further exact generic predecessor layers after
-- the third gate. Every readiness and period check is kernel-reduced.
theorem ready0 : readyList 0 39=true := by decide
theorem ready1 : readyList 1 39=true := by decide
theorem ready2 : readyList 2 39=true := by decide
theorem count_fifth : (generation 3).length=80 := by decide

theorem ready_below_three {n : Nat} (hn : n<3) :
    ∀ f ∈ generation n, Ready f 39 := by
  have h : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases h with rfl|rfl|rfl
  · exact checked_ready ready0
  · exact checked_ready ready1
  · exact checked_ready ready2

theorem root_fifth_family {k : Nat} (hc : F119RootInverse2.secondClasses k)
    (hr : MacroReach start (3^k,1)) :
    ∃ f ∈ generation 3, ∃ x, Realizes f k x := by
  have hk12 := large_terminal_exponent hc hr
  have h3 := root_third_class hc hr
  unfold thirdClasses at h3
  have hk39 : 39≤k := by omega
  exact depth_realized (n:=3) hk39 (fun d hd => ready_below_three hd)
    (initial_realized hk12 hc hr)

def fifthClasses (k : Nat) : Prop :=
  thirdClasses k ∧ ∃ f ∈ generation 3, k%f.L=f.a

theorem root_halts_iff_fifth_classes : Halts (.D 0 3 1) ↔
    ∃ k, fifthClasses k ∧ MacroReach start (3^k,1) := by
  rw [root_halts_iff_third_classes]
  constructor
  · rintro ⟨k,hk,hr⟩
    have hc : F119RootInverse2.secondClasses k := by
      unfold thirdClasses at hk
      unfold F119RootInverse2.secondClasses
      omega
    obtain ⟨f,hf,x,hrx⟩ := root_fifth_family hc hr
    exact ⟨k,⟨hk,f,hf,hrx.1⟩,hr⟩
  · rintro ⟨k,hk,hr⟩
    exact ⟨k,hk.1,hr⟩

#print axioms powmod_eq
#print axioms root_halts_iff_fifth_classes

end F119InverseTree
