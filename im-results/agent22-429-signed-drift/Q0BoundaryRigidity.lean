import Q0RankBarrier
import BoundaryRunRigidity

/-! Bounded-defect long boundary excursions in the actual q0 macro graph. -/
namespace BB429Q0Macro.RankBarrier.Boundary
open BB429Q0Macro BoundaryRunRigidity
set_option maxHeartbeats 4000000

inductive Side where
  | low | high
  deriving DecidableEq, Repr

def pureDigit : Side → Digit
  | .low => .zero | .high => .five

def coord (s : Side) (p y : Nat) : Int :=
  match s with
  | .low => 3*(y:Int)
  | .high => (p:Int)-3*(y:Int)

def bcoef (s : Side) (d : Digit) : Int :=
  match s with
  | .low => 3*(digit d:Int)
  | .high => 15-3*(digit d:Int)

def ccoef (s : Side) (d : Digit) : Int :=
  match s with
  | .low => 3*(offset d:Int)
  | .high => 16*(cost d:Int)-3*(offset d:Int)

theorem coef_bounds (s : Side) (d : Digit) :
    0≤bcoef s d ∧ bcoef s d≤15 ∧ 0≤ccoef s d ∧ ccoef s d≤7*bcoef s d := by
  cases s <;> cases d <;> decide

theorem pure_coefficients (s : Side) :
    bcoef s (pureDigit s)=0 ∧ ccoef s (pureDigit s)=0 := by
  cases s <;> decide

theorem coord_bounds (s : Side) {p y : Nat} (hy : 0<y) (hc : 3*y<p) :
    0<coord s p y ∧ coord s p y<(p:Int) := by
  cases s <;> simp [coord] <;> omega

theorem step_coord (s : Side) (d : Digit) (p y : Nat) (hd : num d p y%16=0) :
    16*coord s (nextP d p) (nextY d p y)=coord s p y+bcoef s d*p+ccoef s d := by
  have hdiv := Nat.mod_add_div (num d p y) 16
  have hh : 16*(nextY d p y:Int)=(y:Int)+(digit d:Int)*p+offset d := by
    unfold nextY num at *
    omega
  have hr : (nextP d p:Int)=(p:Int)+cost d := by simp [nextP]
  cases s <;> simp only [coord,bcoef,ccoef,hr] <;> grind

def B (s : Side) : List Digit → Int
  | [] => 0
  | d::w => bcoef s d+16*B s w

def C (s : Side) : List Digit → Int
  | [] => 0
  | d::w => ccoef s d+16*(B s w*cost d+C s w)

theorem connector_bounds (s : Side) (w : List Digit) :
    0≤B s w ∧ B s w<(16:Int)^w.length ∧
    0≤C s w ∧ C s w≤7*(w.length:Int)*B s w := by
  induction w with
  | nil => simp [B,C]
  | cons d w ih =>
    obtain ⟨hb0,hb1,hc0,hc1⟩ := ih
    obtain ⟨hbd0,hbd1,hcd0,hcd1⟩ := coef_bounds s d
    have hcost : (cost d:Int)≤6 := by cases d <;> decide
    have hcost0 : 0≤(cost d:Int) := by omega
    have hlen : 0≤(w.length:Int) := by omega
    have hx := Int.mul_le_mul_of_nonneg_left hcost hb0
    have hxc := Int.mul_nonneg hb0 hcost0
    have hy := Int.mul_nonneg (show 0≤7*(w.length:Int) by omega) hbd0
    simp only [B,C,List.length_cons,Int.natCast_add,Int.natCast_one,Int.pow_succ]
    constructor
    · omega
    constructor
    · omega
    constructor
    · omega
    · grind

theorem connector_formula (s : Side) {w p y P Y} (ht : Trace w p y P Y) :
    (16:Int)^w.length*coord s P Y=coord s p y+B s w*p+C s w := by
  induction ht with
  | nil p y => simp [B,C]
  | @cons d w p y P Y hd tail ih =>
    have he := step_coord s d p y hd
    have hr : (nextP d p:Int)=(p:Int)+cost d := by simp [nextP]
    rw [hr] at ih
    simp only [List.length_cons,Int.pow_succ,B,C]
    grind

theorem pure_run_formula (s : Side) {n p y P Y}
    (ht : Trace (List.replicate n (pureDigit s)) p y P Y) :
    (16:Int)^n*coord s P Y=coord s p y := by
  have hz : B s (List.replicate n (pureDigit s))=0 ∧ C s (List.replicate n (pureDigit s))=0 := by
    clear ht
    induction n with
    | zero => simp [B,C]
    | succ n ih => simp [List.replicate_succ,B,C,ih,pure_coefficients]
  simpa [hz] using connector_formula s ht

theorem trace_bounds {w p y P Y} (ht : Trace w p y P Y) :
    p+3*w.length≤P ∧ P≤p+6*w.length := by
  induction ht with
  | nil p y => simp
  | @cons d w p y P Y hd tail ih =>
    have hc : 3≤cost d ∧ cost d≤6 := by cases d <;> decide
    simp only [nextP] at ih
    simp only [List.length_cons]
    omega

theorem strict_trace {w p y P Y} (ht : Trace w p y P Y)
    (hy : 0<y) (hc : 3*y<p) : 0<Y ∧ 3*Y<P := by
  induction ht with
  | nil p y => exact ⟨hy,hc⟩
  | @cons d w p y P Y hd tail ih =>
    exact ih (interior_step d p y hy hc hd).1 (interior_step d p y hy hc hd).2

theorem trace_append_split {w v p y P Y} (ht : Trace (w++v) p y P Y) :
    ∃ q e, Trace w p y q e ∧ Trace v q e P Y := by
  induction w generalizing p y with
  | nil => exact ⟨p,y,.nil ..,by simpa using ht⟩
  | cons d w ih =>
    cases ht with
    | cons d hd tail =>
      obtain ⟨q,e,hw,hv⟩ := ih tail
      exact ⟨q,e,.cons d hd hw,hv⟩

/-- A connector followed by a pure run: the start and end coordinates may
    belong to the same or opposite boundary. -/
theorem excursion_formula (s t : Side) {w n p y Q Z P Y}
    (hw : Trace w p y Q Z) (hn : Trace (List.replicate n (pureDigit t)) Q Z P Y) :
    ∃ b c σ : Int, 0≤b ∧ b≤16^w.length ∧ 0≤c ∧ c≤7*(w.length:Int)*b ∧
      (σ=1 ∨ σ= -1) ∧
      (16:Int)^(w.length+n)*coord t P Y=b*p+σ*coord s p y+c := by
  obtain ⟨hb0,hb1,hc0,hc1⟩ := connector_bounds t w
  have hf := connector_formula t hw
  have hp := pure_run_formula t hn
  have hmul : (16:Int)^(w.length+n)*coord t P Y = coord t p y+B t w*p+C t w := by
    rw [Int.pow_add,Int.mul_assoc,hp,hf]
  by_cases hst : s=t
  · subst t
    exact ⟨B s w,C s w,1,hb0,by omega,hc0,hc1,Or.inl rfl,by simpa [Int.one_mul,Int.add_comm,Int.add_left_comm,Int.add_assoc] using hmul⟩
  · have hcomp : coord t p y=(p:Int)-coord s p y := by cases s <;> cases t <;> simp [coord] at * <;> omega
    have hnon := Int.mul_nonneg (show 0≤7*(w.length:Int) by omega) (show 0≤(1:Int) by decide)
    refine ⟨B t w+1,C t w,-1,by omega,by omega,hc0,?_,Or.inr rfl,?_⟩
    · rw [Int.mul_add,Int.mul_one]
      omega
    · rw [hmul,hcomp,Int.add_mul,Int.one_mul,Int.neg_mul,Int.one_mul]
      omega

/-- A pure run of length at least R leaves a coordinate below S whenever
    the rank at the beginning of the run is at most 16^R*S. -/
theorem small_after_run (s : Side) {n R p y P Y : Nat} {S : Int}
    (ht : Trace (List.replicate n (pureDigit s)) p y P Y)
    (hR : R≤n) (hy : 0<y) (hc : 3*y<p)
    (hP : (p:Int)≤(16:Int)^R*S) : 0<coord s P Y ∧ coord s P Y≤S := by
  have hstrict := strict_trace ht hy hc
  have hz := coord_bounds s hstrict.1 hstrict.2
  have hx := coord_bounds s hy hc
  have hpow : (16:Int)^R≤(16:Int)^n := by
    exact_mod_cast Nat.pow_le_pow_right (n:=16) (by decide : 0<16) hR
  have he := pure_run_formula s ht
  have hmul := Int.mul_le_mul_of_nonneg_right hpow (show 0≤coord s P Y by omega)
  have hpos : 0<(16:Int)^R := Int.pow_pos (by decide)
  have hh : (16:Int)^R*coord s P Y≤(16:Int)^R*S := by omega
  exact ⟨hz.1,Int.le_of_mul_le_mul_left hh hpos⟩

/-- The actual q0 trace forces the rank-offset rigidity equations whenever
    the connecting word and the next long run fit the modulus. -/
theorem rigid_excursion (s t : Side) {w : List Digit} {n R p y Q Z P Y : Nat} {A W S K : Int}
    (hw : Trace w p y Q Z) (hn : Trace (List.replicate n (pureDigit t)) Q Z P Y)
    (hR : R≤n) (hA : (16:Int)^(w.length+R) ∣ A)
    (hsmall : W+S+K<(16:Int)^R) (hK : 7*(w.length:Int)≤K)
    (hx : 0<coord s p y ∧ coord s p y≤S)
    (hz : 0<coord t P Y) (hq : -W≤(p:Int)-A ∧ (p:Int)-A≤W) :
    ∃ b c σ : Int, 0<b ∧ b≤16^w.length ∧ 0≤c ∧ c≤K*b ∧ (σ=1 ∨ σ= -1) ∧
      σ*coord s p y+b*((p:Int)-A)+c=0 ∧
      (16:Int)^(w.length+n)*coord t P Y=b*A ∧
      -(S+K)≤(p:Int)-A ∧ (p:Int)-A≤S+K := by
  obtain ⟨b,c,σ,hb0,hb1,hc0,hc1,hσ,he⟩ := excursion_formula s t hw hn
  let z := (16:Int)^(n-R)*coord t P Y
  have hn' : w.length+n=(w.length+R)+(n-R) := by omega
  have hf : (16:Int)^w.length*(16:Int)^R*z=b*A+σ*coord s p y+b*((p:Int)-A)+c := by
    have hp : (p:Int)=A+((p:Int)-A) := by omega
    rw [hn',Int.pow_add,Int.mul_assoc,Int.pow_add,Int.mul_assoc] at he
    rw [Int.mul_assoc]
    dsimp only [z]
    grind
  have hcc := Int.mul_le_mul_of_nonneg_right hK hb0
  have hA' : (16:Int)^w.length*(16:Int)^R ∣ A := by simpa [Int.pow_add] using hA
  have hzp : 0<z := Int.mul_pos (Int.pow_pos (by decide)) hz
  obtain ⟨hb,hr,_,hq1,hq2⟩ := pair_rigidity (Int.pow_pos (by decide)) (Int.pow_pos (by decide)) hA' hx hzp hq ⟨hb0,hb1⟩ ⟨hc0,by omega⟩ (by omega) hσ hsmall hf
  exact ⟨b,c,σ,hb,hb1,hc0,by omega,hσ,hr,by grind,hq1,hq2⟩

/-- Three long pure runs, separated by short arbitrary connectors, cannot
    all fit in the given rank band. The bound is independent of their
    order (low/high) and allows zero-length connectors. -/
theorem triple_excursion_no_go (s t u : Side)
    {n₁ n₂ n₃ R p₀ y₀ p₁ y₁ p₂ y₂ p₃ y₃ p₄ y₄ p₅ y₅ : Nat}
    {w v : List Digit} {A W S K : Int}
    (hr₁ : Trace (List.replicate n₁ (pureDigit s)) p₀ y₀ p₁ y₁)
    (hw : Trace w p₁ y₁ p₂ y₂)
    (hr₂ : Trace (List.replicate n₂ (pureDigit t)) p₂ y₂ p₃ y₃)
    (hv : Trace v p₃ y₃ p₄ y₄)
    (hr₃ : Trace (List.replicate n₃ (pureDigit u)) p₄ y₄ p₅ y₅)
    (hl : R≤n₁ ∧ R≤n₂ ∧ R≤n₃)
    (hA₁ : (16:Int)^(w.length+R) ∣ A) (hA₂ : (16:Int)^(v.length+R) ∣ A)
    (hK₁ : 7*(w.length:Int)≤K) (hK₂ : 7*(v.length:Int)≤K)
    (hsmall : W+S+K<(16:Int)^R) (hsep : 2*(S+K)<3*(R:Int))
    (hband₀ : A-W≤(p₀:Int)) (hband₅ : (p₅:Int)≤A+W)
    (hcap : A+W≤(16:Int)^R*S)
    (hy : 0<y₀) (hc : 3*y₀<p₀) : False := by
  have hp₁ := trace_bounds hr₁
  have hp₂ := trace_bounds hw
  have hp₃ := trace_bounds hr₂
  have hp₄ := trace_bounds hv
  have hp₅ := trace_bounds hr₃
  simp only [List.length_replicate] at hp₁ hp₃ hp₅
  have hs₁ := strict_trace hr₁ hy hc
  have hs₂ := strict_trace hw hs₁.1 hs₁.2
  have hs₃ := strict_trace hr₂ hs₂.1 hs₂.2
  have hs₄ := strict_trace hv hs₃.1 hs₃.2
  have hs₅ := strict_trace hr₃ hs₄.1 hs₄.2
  have hx₁ := small_after_run s hr₁ hl.1 hy hc (by omega : (p₀:Int)≤(16:Int)^R*S)
  have hx₃ := small_after_run t hr₂ hl.2.1 hs₂.1 hs₂.2 (by omega : (p₂:Int)≤(16:Int)^R*S)
  have hx₅ := (coord_bounds u hs₅.1 hs₅.2).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hq₁,hq₁'⟩ := rigid_excursion s t hw hr₂ hl.2.1 hA₁ hsmall hK₁ hx₁ hx₃.1 (by omega)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hq₃,hq₃'⟩ := rigid_excursion t u hv hr₃ hl.2.2 hA₂ hsmall hK₂ hx₃ hx₅ (by omega)
  exact triple_no_go ⟨hq₁,hq₁'⟩ ⟨hq₃,hq₃'⟩ (by omega : 3*(R:Int)≤((p₃:Int)-A)-((p₁:Int)-A)) hsep

/-- Word-level exclusion; a crossing containing this contiguous factor
    cannot exist under the rank and scale hypotheses. -/
theorem triple_word_no_go (s t u : Side)
    {n₁ n₂ n₃ R p y P Y : Nat} {w v : List Digit} {A W S K : Int}
    (ht : Trace (List.replicate n₁ (pureDigit s) ++
      (w ++ (List.replicate n₂ (pureDigit t) ++
      (v ++ List.replicate n₃ (pureDigit u))))) p y P Y)
    (hl : R≤n₁ ∧ R≤n₂ ∧ R≤n₃)
    (hA₁ : (16:Int)^(w.length+R) ∣ A) (hA₂ : (16:Int)^(v.length+R) ∣ A)
    (hK₁ : 7*(w.length:Int)≤K) (hK₂ : 7*(v.length:Int)≤K)
    (hsmall : W+S+K<(16:Int)^R) (hsep : 2*(S+K)<3*(R:Int))
    (hband₀ : A-W≤(p:Int)) (hband₅ : (P:Int)≤A+W)
    (hcap : A+W≤(16:Int)^R*S) (hy : 0<y) (hc : 3*y<p) : False := by
  obtain ⟨p₁,y₁,h₁,hrest₁⟩ := trace_append_split ht
  obtain ⟨p₂,y₂,hw,hrest₂⟩ := trace_append_split hrest₁
  obtain ⟨p₃,y₃,h₂,hrest₃⟩ := trace_append_split hrest₂
  obtain ⟨p₄,y₄,hv,h₃⟩ := trace_append_split hrest₃
  exact triple_excursion_no_go s t u h₁ hw h₂ hv h₃ hl hA₁ hA₂ hK₁ hK₂ hsmall hsep hband₀ hband₅ hcap hy hc

private theorem pow16_linear (n : Nat) (hn : 2≤n) : 32*(n+1)≤16^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 2≤n
    · rw [Nat.pow_succ]; have := ih h; omega
    · have he : n=1 := by omega
      subst n; decide

private theorem power_divides_scale (a k c : Nat) (hc : c≤k) :
    (16:Int)^c ∣ (a:Int)*16^k := by
  refine ⟨(a:Int)*16^(k-c),?_⟩
  have hk : k=c+(k-c) := by omega
  calc
    (a:Int)*16^k = (a:Int)*16^(c+(k-c)) := by rw [←hk]
    _ = 16^c*((a:Int)*16^(k-c)) := by rw [Int.pow_add]; ac_rfl

/-- Uniform bounded-defect theorem at rank a*16^k. For any fixed a,h,
    the explicit finite threshold excludes every triple of runs of length
    at least k-h linked by connectors of length at most h. The whole
    factor may lie anywhere within the standard three-row crossing band. -/
theorem near_power_triple_no_go (s t u : Side)
    {a k h n₁ n₂ n₃ p y P Y : Nat} {w v : List Digit}
    (ht : Trace (List.replicate n₁ (pureDigit s) ++
      (w ++ (List.replicate n₂ (pureDigit t) ++
      (v ++ List.replicate n₃ (pureDigit u))))) p y P Y)
    (hlarge : 2*((a+1)*16^h)+16*h+32≤k)
    (hl : k-h≤n₁ ∧ k-h≤n₂ ∧ k-h≤n₃)
    (hw : w.length≤h) (hv : v.length≤h)
    (hlo : (a:Int)*16^k-(12*(k:Int)+11)≤p)
    (hhi : (P:Int)≤(a:Int)*16^k+(12*(k:Int)+11))
    (hy : 0<y) (hc : 3*y<p) : False := by
  let R := k-h
  let A : Int := (a:Int)*16^k
  let W : Int := 12*(k:Int)+11
  let S : Int := ((a+1)*16^h:Nat)
  let K : Int := 7*(h:Int)
  have hR : 2≤R := by dsimp [R]; omega
  have hkh : k=h+R := by dsimp [R]; omega
  have hlin : (32:Int)*((R:Int)+1)≤16^R := by exact_mod_cast pow16_linear R hR
  have hlinK : (32:Int)*((k:Int)+1)≤16^k := by exact_mod_cast pow16_linear k (by omega)
  have hlargeI : 2*S+16*(h:Int)+32≤k := by dsimp [S]; exact_mod_cast hlarge
  have hsmall : W+S+K<(16:Int)^R := by dsimp [W,K,R] at *; omega
  have hsep : 2*(S+K)<3*(R:Int) := by dsimp [K,R]; omega
  have hcap : A+W≤(16:Int)^R*S := by
    have hS : S=((a:Int)+1)*16^h := by simp [S]
    have hprod : (16:Int)^R*S=A+16^k := by
      rw [hS,hkh,Int.pow_add]
      have ha : A=(a:Int)*16^h*16^R := by dsimp [A]; rw [hkh,Int.pow_add]; ac_rfl
      rw [ha]
      grind
    rw [hprod]
    dsimp [W]
    omega
  exact triple_word_no_go s t u ht hl
    (power_divides_scale a k _ (by omega))
    (power_divides_scale a k _ (by omega))
    (by dsimp [K]; omega) (by dsimp [K]; omega)
    hsmall hsep hlo hhi hcap hy hc

#print axioms connector_bounds
#print axioms connector_formula
#print axioms excursion_formula
#print axioms small_after_run
#print axioms rigid_excursion
#print axioms triple_excursion_no_go
#print axioms triple_word_no_go
#print axioms near_power_triple_no_go
end BB429Q0Macro.RankBarrier.Boundary
