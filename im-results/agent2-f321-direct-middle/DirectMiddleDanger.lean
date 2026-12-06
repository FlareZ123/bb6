import DirectMiddle
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0

namespace BB6.Agent2F321DirectMiddleDanger
open BB6.Agent2F321DirectMiddle

private theorem scale_bounds {c h : Nat} (hc : Phase c) :
    4*2^h≤Scale c h ∧ Scale c h≤5*2^h := by
  rcases hc with rfl | rfl <;> unfold Scale <;> omega

private theorem pow_dominates (h : Nat) : 3*h<2^h+12 := by
  induction h with
  | zero => decide
  | succ h ih =>
    by_cases hh : 2≤h
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) hh
      change 4≤2^h at hp
      rw [Nat.pow_succ]
      omega
    · have he : h=0 ∨ h=1 := by omega
      rcases he with rfl | rfl <;> decide

/-- Exponents on arbitrary consecutive direct-HM inverse edges are
    nonincreasing and drop by at most one, without a scale cutoff. -/
theorem adjacent_exponents {T e A c B d h j : Nat}
    (hp : HM A c T e h) (hn : HM B d A c j) :
    j≤h ∧ h≤j+1 := by
  rcases hp with ⟨hc,_,_,u,ht,hlo,hhi,hbal,_⟩
  rcases hn with ⟨hd,_,_,v,ha,jlo,jhi,jbal,_⟩
  have hb := scale_bounds (h:=h) hc
  have jb := scale_bounds (h:=j) hd
  have hc' : c≤2 := by rcases hc with rfl|rfl <;> decide
  constructor
  · by_cases hh : j≤h
    · exact hh
    · have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show h+1≤j by omega)
      rw [Nat.pow_succ] at hpow
      omega
  · by_cases hh : h≤j+1
    · exact hh
    · have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show j+2≤h by omega)
      rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hpow
      have hdom := pow_dominates h
      omega

def scaleExp (k : Nat) : Nat := 24*k+21
def initialLow (k : Nat) : Nat := 168*k+176
def initialHigh (k : Nat) : Nat := 2^(scaleExp k+6)

/-- The shifted form of the known single-Far dangerous terminal-anchor
    family: A=R+2, and 7A+168k+176=2^(24k+27). -/
def Danger (k A : Nat) : Prop := 7*A+initialLow k=initialHigh k

private theorem scale_large (k : Nat) : 42*k+100<2^scaleExp k := by
  have hp : k+1≤2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have he : k+21≤scaleExp k := by unfold scaleExp; omega
  have hpow := Nat.pow_le_pow_right (by decide : 0<2) he
  rw [Nat.pow_add,show (2:Nat)^21=2097152 by decide] at hpow
  omega

theorem first_exponent {k T e A c h : Nat}
    (hd : Danger k T) (hr : HM A c T e h) :
    h≤scaleExp k ∧ scaleExp k≤h+1 := by
  rcases hr with ⟨hc,_,_,u,ht,hlo,hhi,hbal,_⟩
  let m := scaleExp k
  let P := 2^m
  have hp : 42*k+100<P := scale_large k
  have hd' : 28*u+168*k+176=64*P := by
    unfold Danger initialHigh initialLow at hd
    rw [Nat.pow_add,show (2:Nat)^6=64 by decide] at hd
    change 7*T+(168*k+176)=P*64 at hd
    omega
  have hloU : 2*P<u := by omega
  have hhiU : 3*u<7*P := by omega
  have hb := scale_bounds (h:=h) hc
  change h≤m ∧ m≤h+1
  constructor
  · by_cases hh : h≤m
    · exact hh
    · have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤h by omega)
      rw [Nat.pow_succ] at hpow
      change P*2≤2^h at hpow
      omega
  · by_cases hh : m≤h+1
    · exact hh
    · have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show h+2≤m by omega)
      rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hpow
      change 2^h*4≤P at hpow
      omega

/-- Small signed virtual coordinate z = 3L - 28h.  The high part is
    divisible by eight, so the signature transfers exactly. -/
def Valid (z : Int) (c h : Nat) : Prop :=
  z%7≠0 ∧ ((c=1 ∧ (z+4*(h:Int))%8=0) ∨
            (c=2 ∧ (z+4*(h:Int))%8=4))

instance (z : Int) (c h : Nat) : Decidable (Valid z c h) := by
  unfold Valid
  infer_instance

theorem valid_phase {z : Int} {c h : Nat} (hv : Valid z c h) : Phase c := by
  rcases hv.2 with hh | hh
  · exact Or.inl hh.1
  · exact Or.inr hh.1

theorem valid_mod_parity {z : Int} {c h : Nat} (hv : Valid z c h) :
    Valid z c (h%2) := by
  unfold Valid at hv ⊢
  rcases hv with ⟨hz,hv|hv⟩
  · exact ⟨hz,Or.inl ⟨hv.1,by omega⟩⟩
  · exact ⟨hz,Or.inr ⟨hv.1,by omega⟩⟩

theorem valid_of_balance {T c h Q L : Nat}
    (hs : Signature T c) (hb : 7*T+L=Q)
    (hq : 8∣Q) (hl : L%7≠0) :
    Valid (3*(L:Int)-28*(h:Int)) c h := by
  have h8 := Nat.dvd_iff_mod_eq_zero.mp hq
  unfold Signature at hs
  unfold Valid
  refine ⟨by omega,?_⟩
  rcases hs with hs | hs
  · exact Or.inl ⟨hs.1,by omega⟩
  · exact Or.inr ⟨hs.1,by omega⟩

/-- Every retained low-path vertex is a signature anchor.  All edges
    obey the exact contracting recurrence and h' in {h,h-1}. -/
inductive LowPath : Nat → Int → Nat → Nat → Prop where
  | nil {z : Int} {c h : Nat} : Valid z c h → LowPath 0 z c h
  | cons {n c h d j : Nat} {z Z : Int} :
      Valid z c h → j≤h → h≤j+1 →
      4*Z=z+28*((h:Int)-(j:Int))+84*((d:Int)+3) →
      LowPath n Z d j → LowPath (n+1) z c h

theorem LowPath.valid {n : Nat} {z : Int} {c h : Nat}
    (hr : LowPath n z c h) : Valid z c h := by
  cases hr with
  | nil hv => exact hv
  | cons hv => exact hv

/-- The tiny exact rank table.  Rank r lists precisely the states in
    the core from which r edges can remain in the core. -/
def coreRank (z : Int) (c p : Nat) : Nat :=
  if (z,c,p)∈([(108,2,0),(148,1,1)] : List (Int×Nat×Nat)) then 3
  else if (z,c,p)∈([(100,2,0),(108,2,0),(128,1,0),(128,2,1),
                     (132,2,0),(148,1,1),(156,1,1),(160,2,1)] : List (Int×Nat×Nat)) then 2
  else if (z,c,p)∈([(100,2,0),(108,2,0),(116,1,1),(124,1,1),
                     (128,1,0),(128,2,1),(132,2,0),(144,1,0),
                     (144,2,1),(148,1,1),(156,1,1),(160,1,0),
                     (160,2,1)] : List (Int×Nat×Nat)) then 1
  else 0

theorem coreRank_le (z : Int) (c p : Nat) : coreRank z c p≤3 := by
  unfold coreRank
  split
  · decide
  · split
    · decide
    · split <;> decide

/-- The test is Boolean, so finite universal decision only needs the
    ordinary kernel Fin and Bool decision procedures. -/
def coreTest (i c p d q : Nat) : Bool :=
  let z : Int := 100+(i:Int)
  let Z : Int := z/4+7*(q:Int)+21*((d:Int)+4)
  let pp : Nat := (p+2-q)%2
  !(decide (z%4=0 ∧ Valid z (c+1) p ∧ 100≤Z ∧ Z≤160 ∧ Valid Z (d+1) pp)) ||
    decide (coreRank Z (d+1) pp<coreRank z (c+1) p)

theorem core_table_bool : ∀ i : Fin 61, ∀ c p d q : Fin 2,
    coreTest i.val c.val p.val d.val q.val = true := by
  decide +kernel

/-- Exhaustive finite arithmetic verification, only 61*2^4 cases.
    It checks decreasing rank, not a sampled trajectory. -/
theorem core_table :
    ∀ i : Fin 61, ∀ c p d q : Fin 2,
    let z : Int := 100+(i.val:Int)
    let Z : Int := z/4+7*(q.val:Int)+21*((d.val:Int)+4)
    let pp : Nat := (p.val+2-q.val)%2
    z%4=0 → Valid z (c.val+1) p.val →
    100≤Z → Z≤160 → Valid Z (d.val+1) pp →
    coreRank Z (d.val+1) pp<coreRank z (c.val+1) p.val := by
  intro i c p d q
  dsimp only
  intro hz hv hlo hhi hV
  have ht := core_table_bool i c p d q
  simpa [coreTest,hz,hv,hlo,hhi,hV] using ht

theorem core_decrease {z Z : Int} {c h d j : Nat}
    (hz : 100≤z) (hz' : z≤160)
    (hZ : 100≤Z) (hZ' : Z≤160)
    (hv : Valid z c h) (hV : Valid Z d j)
    (hj : j≤h) (hj' : h≤j+1)
    (he : 4*Z=z+28*((h:Int)-(j:Int))+84*((d:Int)+3)) :
    coreRank Z d (j%2)<coreRank z c (h%2) := by
  have hc := valid_phase hv
  have hd := valid_phase hV
  have hc0 : c=1 ∨ c=2 := hc
  have hd0 : d=1 ∨ d=2 := hd
  let i : Fin 61 := ⟨(z-100).toNat,by omega⟩
  let cc : Fin 2 := ⟨c-1,by omega⟩
  let pp : Fin 2 := ⟨h%2,by omega⟩
  let dd : Fin 2 := ⟨d-1,by omega⟩
  let qq : Fin 2 := ⟨h-j,by omega⟩
  have hi : (100:Int)+(i.val:Int)=z := by dsimp [i]; omega
  have hcc : cc.val+1=c := by dsimp [cc]; omega
  have hdd : dd.val+1=d := by dsimp [dd]; omega
  have hpp : pp.val=h%2 := rfl
  have hqq : qq.val=h-j := rfl
  have hpar : (h%2+2-qq.val)%2=j%2 := by omega
  have hz4 : z%4=0 := by omega
  have hEq : z/4+7*(qq.val:Int)+21*((dd.val:Int)+4)=Z := by omega
  have ht := core_table i cc pp dd qq
  simp only [hi,hcc,hdd,hpp,hpar,hEq] at ht
  exact ht hz4 (valid_mod_parity hv) hZ hZ' (valid_mod_parity hV)

theorem low_step_bounds {z Z : Int} {d h j : Nat}
    (hv : Valid Z d j) (hj : j≤h) (hj' : h≤j+1)
    (he : 4*Z=z+28*((h:Int)-(j:Int))+84*((d:Int)+3)) :
    z+336≤4*Z ∧ 4*Z≤z+448 := by
  have hp := valid_phase hv
  rcases hp with rfl | rfl <;> omega

theorem LowPath.core_bound {n : Nat} {z : Int} {c h : Nat}
    (hr : LowPath n z c h) (hz : 100≤z) (hz' : z≤160) :
    n≤coreRank z c (h%2) := by
  induction hr with
  | nil => omega
  | @cons n c h d j z Z hv hj hj' he ht ih =>
    have hb := low_step_bounds ht.valid hj hj' he
    have hZ : (100:Int)≤Z := by omega
    have hZ' : Z≤160 := by omega
    have hh := core_decrease hz hz' hZ hZ' hv ht.valid hj hj' he
    have hh' := ih hZ hZ'
    omega

/-- After r contracting steps from any signed z with deficit <=4^r,
    four more core steps are impossible. -/
theorem no_long_low_path {r : Nat} {z : Int} {c h : Nat}
    (hr : LowPath (r+4) z c h) (hz : z≤160)
    (hdef : 112-z≤(4:Int)^r) : False := by
  induction r generalizing z c h with
  | zero =>
    have hlo : 100≤z := by simp at hdef; omega
    have hb := hr.core_bound hlo hz
    have hh := coreRank_le z c (h%2)
    omega
  | succ r ih =>
    cases hr with
    | cons hv hj hj' he ht =>
      have hb := low_step_bounds ht.valid hj hj' he
      rw [Int.pow_succ] at hdef
      exact ih ht (by omega) (by omega)

#print axioms adjacent_exponents
#print axioms first_exponent
#print axioms valid_of_balance
#print axioms core_table
#print axioms core_decrease
#print axioms LowPath.core_bound
#print axioms no_long_low_path


theorem back_signature {w T c Z C} (hr : Back w T c Z C)
    (hlen : 0<w.length) : Signature T c := by
  cases hr with
  | nil => simp at hlen
  | cons hm ht => exact hm_signature hm

private theorem pow_dvd_mod8 {p Q : Nat} (hp : 3≤p) (hq : 2^p∣Q) : 8∣Q := by
  have hh : 2^3∣2^p := Nat.pow_dvd_pow 2 hp
  exact Nat.dvd_trans hh hq

private theorem pow_div4 {p Q : Nat} (hq : 2^(p+2)∣Q) : 2^p∣Q/4 := by
  obtain ⟨q,hq⟩ := hq
  rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hq
  refine ⟨q,Nat.div_eq_of_eq_mul_left (by decide) ?_⟩
  rw [hq]
  ac_rfl

def nextHigh (Q c h : Nat) : Nat := Q/4+7*Scale c h
def nextLow (L c h : Nat) : Nat := L/4+7*(c+3+h)

/-- Exact transport of the exponential and low parts through one inverse
    direct-HM edge.  All division by four is justified before it is used. -/
theorem pull_balance {T e A c h Q L p : Nat}
    (hm : HM A c T e h) (hb : 7*T+L=Q)
    (hQ : 2^(p+2)∣Q) (hh : p≤h) (hL : L%7≠0) :
    7*A+nextLow L c h=nextHigh Q c h ∧
    2^p∣nextHigh Q c h ∧ nextLow L c h%7≠0 ∧ L%4=0 := by
  rcases hm with ⟨_,_,_,u,ht,_,_,hbal,_⟩
  have h4 : 4∣Q := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 2≤p+2 by omega)) hQ
  have hQ4 := Nat.dvd_iff_mod_eq_zero.mp h4
  have hL4 : L%4=0 := by omega
  have hdiv : 7*u+L/4=Q/4 := by omega
  have hdQ := pow_div4 hQ
  have hdB : 2^p∣Scale c h := Nat.dvd_trans (Nat.pow_dvd_pow 2 hh) (Nat.dvd_mul_right _ _)
  have hd7 : 2^p∣7*Scale c h := Nat.dvd_trans hdB (Nat.dvd_mul_left _ _)
  unfold nextHigh nextLow
  refine ⟨by omega,Nat.dvd_add hdQ hd7,by omega,hL4⟩

private theorem low_recurrence {L c h j : Nat} (hL : L%4=0) :
    4*(3*(nextLow L c j:Int)-28*(j:Int)) =
      (3*(L:Int)-28*(h:Int))+28*((h:Int)-(j:Int))+84*((c:Int)+3) := by
  unfold nextLow
  omega

/-- Extract an arbitrary finite low path, not a heuristic projection.
    The input h and the exponent of two dividing Q provide the budget
    needed to justify every division and signature check. The extra
    Back edge ensures the last retained anchor is internal. -/
theorem lowPath_of_back {n : Nat} {w : List (Nat×Nat)}
    {T c Z C P ep h Q L : Nat}
    (hp : HM T c P ep h)
    (hr : Back w T c Z C) (hlen : n+1≤w.length)
    (hQ : 2^(2*n+3)∣Q) (hh : 2*n+3≤h)
    (hb : 7*T+L=Q) (hL : L%7≠0) :
    LowPath n (3*(L:Int)-28*(h:Int)) c h := by
  induction n generalizing w T c P ep h Q L with
  | zero =>
    exact .nil (valid_of_balance (back_signature hr (by omega)) hb
      (pow_dvd_mod8 (by omega) hQ) hL)
  | succ n ih =>
    have hv := valid_of_balance (h:=h) (back_signature hr (by omega)) hb
      (pow_dvd_mod8 (by omega) hQ) hL
    cases hr with
    | nil => simp at hlen
    | @cons w A d T c Z C j hm ht =>
      obtain ⟨hj,hj'⟩ := adjacent_exponents hp hm
      have hh' : 2*n+3≤j := by omega
      have hQ' : 2^((2*n+3)+2)∣Q := by
        rwa [show (2*n+3)+2=2*(n+1)+3 by omega]
      obtain ⟨hb',hdiv,hL',hL4⟩ := pull_balance hm hb hQ' hh' hL
      have hlen' : n+1≤w.length := by simp at hlen; omega
      have htail := ih hm ht hlen' hdiv hh' hb' hL'
      exact .cons hv hj hj' (low_recurrence hL4) htail

/-- Logarithmic direct-HM depth bound for the complete infinite
    single-Far dangerous family.  r is any logarithmic horizon with
    42k+44<=4^r; the mild r<=k+3 supplies the high-part divisibility
    budget.  No finite cutoff on k is used. -/
theorem danger_back_bound {k r T e Z C : Nat} {w : List (Nat×Nat)}
    (hd : Danger k T) (hr : Back w T e Z C)
    (hpow : 42*k+44≤4^r) (hrk : r≤k+3) :
    w.length≤r+5 := by
  cases hr with
  | nil => simp
  | @cons w A c T e Z C h hm ht =>
    by_cases hlen : w.length≤r+4
    · simp; omega
    · exfalso
      obtain ⟨hh,hhi⟩ := first_exponent hd hm
      have hc : c=1∨c=2 := hm.1
      unfold scaleExp at hh hhi
      let n := r+4
      have hn : n=r+4 := rfl
      have hsize : 2*n+3≤h := by omega
      have hQ : 2^((2*n+3)+2)∣initialHigh k := by
        unfold initialHigh scaleExp
        exact Nat.pow_dvd_pow 2 (by omega)
      have hL : initialLow k%7≠0 := by unfold initialLow; omega
      obtain ⟨hb,hdiv,hL',_⟩ := pull_balance hm hd hQ hsize hL
      have hlen' : n+1≤w.length := by omega
      have hp := lowPath_of_back (n:=n) hm ht hlen' hdiv hsize hb hL'
      have hlow : nextLow (initialLow k) c h=42*k+44+7*(c+3+h) := by
        unfold nextLow initialLow
        omega
      have hlowI : (nextLow (initialLow k) c h:Int)=42*(k:Int)+44+7*((c:Int)+3+(h:Int)) := by
        rw [hlow]
        omega
      have hpowI : 42*(k:Int)+44≤(4:Int)^r := by
        exact_mod_cast hpow
      have hupper : 3*(nextLow (initialLow k) c h:Int)-28*(h:Int)≤160 := by
        rw [hlowI]
        omega
      have hdef : 112-(3*(nextLow (initialLow k) c h:Int)-28*(h:Int))≤(4:Int)^r := by
        rw [hlowI]
        omega
      exact no_long_low_path hp hupper hdef

private theorem horizon_exp (k : Nat) : 42*k+44<4^(k+3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+3=(k+3)+1 by omega,Nat.pow_succ]
    omega

def horizon (k : Nat) : Nat := ((42*k+44).log2+2)/2

theorem horizon_properties (k : Nat) :
    42*k+44≤4^horizon k ∧ horizon k≤k+3 := by
  have hpos : 42*k+44≠0 := by omega
  have h := horizon_exp k
  have h2 : 42*k+44<2^(2*(k+3)) := by
    rwa [Nat.pow_mul,show (2:Nat)^2=4 by decide]
  have hlog := (Nat.log2_lt hpos).mpr h2
  have hh : (42*k+44).log2<2*horizon k := by unfold horizon; omega
  have hp := (Nat.log2_lt hpos).mp hh
  rw [Nat.pow_mul,show (2:Nat)^2=4 by decide] at hp
  exact ⟨by omega,by unfold horizon; omega⟩

/-- Explicit O(log k) bound, with no unspecified constants, for all
    complete direct-HM histories ending in any dangerous family anchor. -/
theorem danger_log_bound {k T e Z C : Nat} {w : List (Nat×Nat)}
    (hd : Danger k T) (hr : Back w T e Z C) :
    w.length≤horizon k+5 :=
  danger_back_bound hd hr (horizon_properties k).1 (horizon_properties k).2

#print axioms pull_balance
#print axioms lowPath_of_back
#print axioms danger_back_bound
#print axioms danger_log_bound

end BB6.Agent2F321DirectMiddleDanger
