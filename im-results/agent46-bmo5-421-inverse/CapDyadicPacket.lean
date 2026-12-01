import CapPositiveMacroCore

namespace CapDyadic

structure Packet where
  n : Nat
  m : Nat
  c : Nat
  d : Nat
  deriving Repr, DecidableEq

def Packet.empty : Packet := ⟨0,1,0,0⟩
def Packet.single (e : Nat) : Packet := ⟨1,3^(e+1),1,1⟩
def Packet.join (a b : Packet) : Packet :=
  ⟨a.n+b.n,b.m*a.m,b.m*a.c+2^a.n*b.c,b.m*a.d+b.d⟩

/-- Exact, subtraction-free affine relation for an ordinary block. -/
def Packet.Rel (p : Packet) (k q r : Nat) : Prop :=
  p.m*q+3*p.d = r+10*2^k*p.c

theorem empty_rel (k q : Nat) : Packet.empty.Rel k q q := by
  simp [Packet.Rel,Packet.empty]

theorem join_rel {a b : Packet} {k q r z : Nat}
    (ha : a.Rel k q r) (hb : b.Rel (k+a.n) r z) :
    (a.join b).Rel k q z := by
  unfold Packet.Rel at *
  have h : b.m*(a.m*q+3*a.d)=b.m*(r+10*2^k*a.c) := congrArg (fun x : Nat => b.m*x) ha
  rw [Nat.mul_add,Nat.mul_add] at h
  rw [show b.m*(a.m*q)=b.m*a.m*q by ac_rfl,
      show b.m*(3*a.d)=3*(b.m*a.d) by ac_rfl,
      show b.m*(10*2^k*a.c)=10*2^k*(b.m*a.c) by ac_rfl] at h
  rw [Nat.pow_add] at hb
  change b.m*a.m*q+3*(b.m*a.d+b.d)=z+10*2^k*(b.m*a.c+2^a.n*b.c)
  rw [Nat.mul_add,Nat.mul_add]
  rw [show 10*2^k*(2^a.n*b.c)=10*(2^k*2^a.n)*b.c by ac_rfl]
  omega

/-- Sufficient interval tests for the exact exponent, with no rounding assumptions. -/
theorem count_of_interval {k q l u s e : Nat}
    (hq : 0<q) (hb : q≤10*2^k-2)
    (hl : l*s≤q) (hu : q≤u*s)
    (hprev : 3^e*(u*s)≤10*2^k-2)
    (hnext : 10*2^k-2<3^(e+1)*(l*s)) :
    CapMacro.tripleCount (10*2^k-2) q=e := by
  apply CapMacro.triple_window_unique hq (CapMacro.tripleCount_spec hq hb)
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ hu) hprev,
    Nat.lt_of_lt_of_le hnext (Nat.mul_le_mul_left _ hl)⟩

/-- Every input in an enclosing interval is mapped inside the returned interval.
    B*s is the large dyadic term, and dl,du are rounded additive offsets. -/
theorem transport_interval {p : Packet} {k q r l u s B dl du l' u' : Nat}
    (hrel : p.Rel k q r) (hl : l*s≤q) (hu : q≤u*s)
    (hB : B*s=10*2^k*p.c)
    (hdl : dl*s≤3*p.d) (hdu : 3*p.d≤du*s)
    (hl' : l'+B=p.m*l+dl) (hu' : u'+B=p.m*u+du) :
    l'*s≤r ∧ r≤u'*s := by
  have h1 := Nat.mul_le_mul_left p.m hl
  have h2 := Nat.mul_le_mul_left p.m hu
  have h3 := congrArg (fun x : Nat => x*s) hl'
  have h4 := congrArg (fun x : Nat => x*s) hu'
  simp only [Nat.add_mul,Nat.mul_assoc] at h3 h4
  rw [hB] at h3 h4
  unfold Packet.Rel at hrel
  omega

/-- Outward dyadic rounding never drops an actual integer. -/
theorem coarsen {q l u s t l' u' : Nat}
    (hl : l*s≤q) (hu : q≤u*s)
    (hl' : l'*t≤l) (hu' : u≤u'*t) :
    l'*(t*s)≤q ∧ q≤u'*(t*s) := by
  have h1 := Nat.mul_le_mul_right s hl'
  have h2 := Nat.mul_le_mul_right s hu'
  rw [Nat.mul_assoc] at h1 h2
  exact ⟨Nat.le_trans h1 hl,Nat.le_trans hu h2⟩

/-- The arithmetic criterion used by the source's ordinary one-band return. -/
def Ordinary (k q e r : Nat) : Prop :=
  0<q ∧ q≤10*2^k-2 ∧
  3^e*q≤10*2^k-2 ∧ 10*2^k-2<3^(e+1)*q ∧
  r+10*2^k=3^(e+1)*q+3 ∧ k+7≤r

theorem ordinary_of_interval {k q r l u s e : Nat}
    (hq : 0<q) (hb : q≤10*2^k-2)
    (hl : l*s≤q) (hu : q≤u*s)
    (hprev : 3^e*(u*s)≤10*2^k-2)
    (hnext : 10*2^k-2<3^(e+1)*(l*s))
    (hEq : r+10*2^k=3^(e+1)*q+3)
    (hGate : k+7+10*2^k≤3^(e+1)*(l*s)+3) :
    Ordinary k q e r := by
  have h1 := Nat.mul_le_mul_left (3^e) hu
  have h2 := Nat.mul_le_mul_left (3^(e+1)) hl
  exact ⟨hq,hb,Nat.le_trans h1 hprev,Nat.lt_of_lt_of_le hnext h2,hEq,by omega⟩

theorem ordinary_count {k q e r : Nat} (h : Ordinary k q e r) :
    CapMacro.tripleCount (10*2^k-2) q=e :=
  CapMacro.triple_window_unique h.1 (CapMacro.tripleCount_spec h.1 h.2.1) ⟨h.2.2.1,h.2.2.2.1⟩

theorem ordinary_rel {k q e r : Nat} (h : Ordinary k q e r) : (Packet.single e).Rel k q r := by
  simpa [Packet.Rel,Packet.single] using h.2.2.2.2.1.symm

/-- An exact derivation tree for consecutive ordinary steps. -/
inductive Run : Nat → Nat → Packet → Nat → Prop where
  | empty (k q : Nat) : Run k q Packet.empty q
  | single {k q e r : Nat} : Ordinary k q e r → Run k q (Packet.single e) r
  | join {k q r z : Nat} {a b : Packet} :
    Run k q a r → Run (k+a.n) r b z → Run k q (a.join b) z

theorem run_rel {k q r : Nat} {p : Packet} (h : Run k q p r) : p.Rel k q r := by
  induction h with
  | empty k q => exact empty_rel k q
  | single h => exact ordinary_rel h
  | join _ _ ha hb => exact join_rel ha hb

/-- A positive band is the invariant of a successful ordinary segment. -/
def Pos (k q : Nat) : Prop := 0<q ∧ q≤10*2^k-2

theorem ordinary_pos {k q e r : Nat} (h : Ordinary k q e r) : Pos (k+1) r := by
  have h1 := Nat.mul_le_mul_left 3 h.2.2.1
  rw [← Nat.mul_assoc,show 3*3^e=3^(e+1) by rw [Nat.pow_succ]; ac_rfl] at h1
  unfold Pos
  rw [Nat.pow_succ]
  have := h.2.2.2.2.1
  have := h.2.2.2.2.2
  omega

theorem run_pos {k q r : Nat} {p : Packet} (h : Run k q p r) (hq : Pos k q) : Pos (k+p.n) r := by
  induction h with
  | empty => simpa [Packet.empty] using hq
  | single h => exact ordinary_pos h
  | @join k q r z a b ha hb ia ib =>
    simpa [Packet.join,Nat.add_assoc] using ib (ia hq)

structure Interval where
  lo : Nat
  hi : Nat
  shift : Nat
  deriving Repr, DecidableEq

def Interval.Has (i : Interval) (q : Nat) : Prop := i.lo*2^i.shift≤q ∧ q≤i.hi*2^i.shift

/-- The ceiling of an unsigned power-of-two division without constructing the divisor. -/
def ceilShift (n d : Nat) : Nat := if n=0 then 0 else ((n-1) >>> d)+1

theorem ceilShift_eq (n d : Nat) : ceilShift n d=(n+2^d-1)/2^d := by
  have hp := Nat.two_pow_pos d
  unfold ceilShift
  split
  next h =>
    rw [h,Nat.zero_add]
    symm
    apply Nat.div_eq_of_lt
    omega
  next h =>
    rw [Nat.shiftRight_eq_div_pow]
    have he : n+2^d-1=n-1+2^d := by omega
    rw [he,Nat.add_div_right _ hp]

def Interval.round (i : Interval) (d : Nat) : Interval :=
  ⟨i.lo >>> d, ceilShift i.hi d, i.shift+d⟩

theorem round_has {i : Interval} {q : Nat} (h : i.Has q) (d : Nat) : (i.round d).Has q := by
  have ht : 0<2^d := Nat.two_pow_pos _
  have h1 : (i.lo/2^d)*2^d≤i.lo := Nat.div_mul_le_self _ _
  have h2 : i.hi≤((i.hi+2^d-1)/2^d)*2^d := by
    have hmod := Nat.mod_lt (i.hi+2^d-1) ht
    have he := Nat.mod_add_div (i.hi+2^d-1) (2^d)
    rw [Nat.mul_comm] at he
    omega
  unfold Interval.Has Interval.round
  dsimp
  rw [Nat.shiftRight_eq_div_pow,ceilShift_eq,Nat.pow_add,Nat.mul_comm (2^i.shift) (2^d)]
  exact coarsen h.1 h.2 h1 h2

/-- Boolean local witness, with the exponent (minus one) supplied externally.
    Only the interval endpoints are inspected. -/
def gateCheck (k : Nat) (i : Interval) (e : Nat) : Bool :=
  let T := 10 <<< (k-i.shift)
  let u := 3^e*i.hi
  let l := 3^(e+1)*i.lo
  if i.shift=0 then
    decide (u≤T-2 ∧ T-2<l ∧ k+7+T≤l+3)
  else
    decide (u<T ∧ T≤l ∧ T+ceilShift (k+4) i.shift≤l)

/-- The scaled checker is sound while constructing only the truncated threshold. -/
theorem gateCheck_bounds {k : Nat} {i : Interval} {e : Nat} (hs : i.shift≤k)
    (hc : gateCheck k i e=true) :
    3^e*(i.hi*2^i.shift)≤10*2^k-2 ∧
    10*2^k-2<3^(e+1)*(i.lo*2^i.shift) ∧
    k+7+10*2^k≤3^(e+1)*(i.lo*2^i.shift)+3 := by
  unfold gateCheck at hc
  dsimp at hc
  rw [Nat.shiftLeft_eq] at hc
  by_cases hz : i.shift=0
  · rw [if_pos hz] at hc
    simp only [hz,Nat.sub_zero,Nat.pow_zero,Nat.mul_one] at hc ⊢
    exact of_decide_eq_true hc
  · rw [if_neg hz] at hc
    have h := of_decide_eq_true hc
    let T := 10*2^(k-i.shift)
    let s := 2^i.shift
    let u := 3^e*i.hi
    let l := 3^(e+1)*i.lo
    change u<T ∧ T≤l ∧ T+ceilShift (k+4) i.shift≤l at h
    have hs2 : 2≤s := by
      apply Nat.pow_le_pow_right (by decide : 0<2) (show 1≤i.shift by omega)
    have hT : T*s=10*2^k := by
      dsimp [T,s]
      rw [Nat.mul_assoc,←Nat.pow_add,show k-i.shift+i.shift=k by omega]
    have h1 := Nat.mul_le_mul_right s (show u+1≤T by omega)
    have h2 := Nat.mul_le_mul_right s h.2.1
    have h3 := Nat.mul_le_mul_right s h.2.2
    rw [Nat.add_mul,Nat.one_mul,hT] at h1
    rw [hT] at h2
    rw [Nat.add_mul,hT] at h3
    have hceil : k+4≤ceilShift (k+4) i.shift*s := by
      rw [ceilShift_eq]
      change k+4≤(k+4+s-1)/s*s
      have hm := Nat.mod_lt (k+4+s-1) (show 0<s by omega)
      have he := Nat.mod_add_div (k+4+s-1) s
      rw [Nat.mul_comm s ((k+4+s-1)/s)] at he
      omega
    change 3^e*(i.hi*s)≤10*2^k-2 ∧ 10*2^k-2<3^(e+1)*(i.lo*s) ∧
      k+7+10*2^k≤3^(e+1)*(i.lo*s)+3
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    change u*s≤10*2^k-2 ∧ 10*2^k-2<l*s ∧ k+7+10*2^k≤l*s+3
    have ht : 2≤10*2^k := by have := Nat.two_pow_pos k; omega
    omega

def nextValue (k q e : Nat) : Nat := 3^(e+1)*q+3-10*2^k

theorem gateCheck_sound {k q e : Nat} {i : Interval} (hi : i.Has q)
    (hp : Pos k q) (hs : i.shift≤k) (hc : gateCheck k i e=true) : Ordinary k q e (nextValue k q e) := by
  have hc' := gateCheck_bounds hs hc
  have h := Nat.mul_le_mul_left (3^(e+1)) hi.1
  apply ordinary_of_interval hp.1 hp.2 hi.1 hi.2 hc'.1 hc'.2.1 _ hc'.2.2
  unfold nextValue
  omega

/-- Check the affine packet's image interval using integer endpoints.
    The dyadic base and additive offsets are computed exactly. -/
def image (k : Nat) (i : Interval) (p : Packet) : Interval :=
  let B := (10*p.c) <<< (k-i.shift)
  ⟨p.m*i.lo+((3*p.d) >>> i.shift)-B,
   p.m*i.hi+ceilShift (3*p.d) i.shift-B, i.shift⟩

theorem image_has {k q r : Nat} {i : Interval} {p : Packet}
    (hs : i.shift≤k) (hi : i.Has q) (hr : p.Rel k q r) : (image k i p).Has r := by
  let s := 2^i.shift
  let B := 10*2^k*p.c/s
  let dl := 3*p.d/s
  let du := (3*p.d+s-1)/s
  have hsp : 0<s := Nat.two_pow_pos _
  have hB : B*s=10*2^k*p.c := by
    dsimp [B,s]
    obtain ⟨d,rfl⟩ : ∃ d,k=i.shift+d := ⟨k-i.shift,by omega⟩
    rw [Nat.pow_add,show 10*(2^i.shift*2^d)*p.c=(10*2^d*p.c)*2^i.shift by ac_rfl,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hdl : dl*s≤3*p.d := Nat.div_mul_le_self _ _
  have hdu : 3*p.d≤du*s := by
    dsimp [du]
    have hm := Nat.mod_lt (3*p.d+s-1) hsp
    have he := Nat.mod_add_div (3*p.d+s-1) s
    rw [Nat.mul_comm s ((3*p.d+s-1)/s)] at he
    omega
  have h1 := Nat.mul_le_mul_left p.m hi.1
  have h2 := Nat.mul_le_mul_left p.m hi.2
  unfold Packet.Rel at hr
  have h2' : p.m*q≤p.m*i.hi*s := by simpa [s,Nat.mul_assoc] using h2
  have h1' : p.m*i.lo*s≤p.m*q := by simpa [s,Nat.mul_assoc] using h1
  have hu : B≤p.m*i.hi+du := by
    by_cases hlt : p.m*i.hi+du < B
    · have hlt' := Nat.mul_lt_mul_of_pos_right hlt hsp
      rw [Nat.add_mul,hB] at hlt'
      omega
    · omega
  unfold image Interval.Has
  dsimp
  rw [Nat.shiftRight_eq_div_pow,ceilShift_eq,Nat.shiftLeft_eq]
  have hbase : 10*p.c*2^(k-i.shift)=B := by
    apply Nat.eq_of_mul_eq_mul_right hsp
    rw [hB]
    rw [show 10*p.c*2^(k-i.shift)*s=10*(2^(k-i.shift)*s)*p.c by ac_rfl]
    dsimp [s]
    rw [←Nat.pow_add,show k-i.shift+i.shift=k by omega]
  rw [hbase]
  change (p.m*i.lo+dl-B)*s≤r ∧ r≤(p.m*i.hi+du-B)*s
  rw [Nat.sub_mul,Nat.sub_mul,Nat.add_mul,Nat.add_mul,hB]
  constructor
  · exact Nat.sub_le_of_le_add (by omega)
  · exact Nat.le_sub_of_add_le (by omega)

/-- A certificate may round at any internal node. Its size depends only on the
    number of exponent leaves, and the large affine packets are built by joins. -/
inductive Cert where
  | empty
  | step (e : Nat)
  | round (d : Nat) (child : Cert)
  | join (a b : Cert)
  deriving Repr

def Cert.check (k : Nat) (i : Interval) : Cert → Option Packet
  | .empty => some Packet.empty
  | .step e => if gateCheck k i e then some (Packet.single e) else none
  | .round d child => if i.shift+d≤k then child.check k (i.round d) else none
  | .join a b => do
      let pa ← a.check k i
      let pb ← b.check (k+pa.n) (image k i pa)
      return pa.join pb

theorem Cert.check_sound {k q : Nat} {i : Interval} {c : Cert} {p : Packet}
    (hp : Pos k q) (hi : i.Has q) (hs : i.shift≤k) (hc : c.check k i=some p) :
    ∃ r, Run k q p r := by
  induction c generalizing k q i p with
  | empty =>
    simp [Cert.check] at hc
    subst p
    exact ⟨q,.empty k q⟩
  | step e =>
    simp only [Cert.check] at hc
    split at hc
    next h =>
      simp at hc
      subst p
      exact ⟨_, .single (gateCheck_sound hi hp hs h)⟩
    next => contradiction
  | round d child ih =>
    simp only [Cert.check] at hc
    split at hc
    next h => exact ih hp (round_has hi d) h hc
    next => contradiction
  | join a b ia ib =>
    simp only [Cert.check] at hc
    cases ha : a.check k i with
    | none => simp [ha] at hc
    | some pa =>
      obtain ⟨r,hr⟩ := ia hp hi hs ha
      cases hb : b.check (k+pa.n) (image k i pa) with
      | none => simp [ha,hb] at hc
      | some pb =>
        simp [ha,hb] at hc
        subst p
        have hs' : (image k i pa).shift≤k+pa.n := by
          change i.shift≤k+pa.n
          omega
        obtain ⟨z,hz⟩ := ib (run_pos hr hp) (image_has hs hi (run_rel hr)) hs' hb
        exact ⟨z,.join hr hz⟩

#print axioms Cert.check_sound

#print axioms join_rel
#print axioms count_of_interval
#print axioms transport_interval
#print axioms coarsen
#print axioms ordinary_of_interval
#print axioms run_rel
end CapDyadic
