import ArbitraryFar
import Lean.Elab.Tactic.Omega

namespace BB6.Agent31F321FixedWord
open BB6.Agent31F321Density BB6.Agent31F321ArbitraryFar
set_option maxHeartbeats 1000000

inductive Letter where
 | H | F
 deriving DecidableEq, Repr
open Letter

/-- Literal word run. The Far guard forces its output to be interior. -/
inductive Run : List Letter → Nat → Nat → Nat → Nat → Prop where
 | nil (a d : Nat) : Run [] a d a d
 | high {w a d A D} (g : d+2≤a) (t : Run w (a-d-2) (2*d+3) A D) : Run (H::w) a d A D
 | far {w a d A D} (g : 3*a+3≤d) (t : Run w (4*a+6) (d-3*a) A D) : Run (F::w) a d A D

structure Profile where
 B : Int
 Q : Int
 S : Int
 K : Int
 deriving Repr, DecidableEq

def profile : List Letter → Profile
 | [] => ⟨1,0,0,0⟩
 | H::w => let p := profile w; ⟨2*p.B,p.Q,p.S+1,p.K-p.Q⟩
 | F::w => let p := profile w; ⟨4*p.B,3*p.B+p.Q,p.S+6,p.K+6*p.B-6*p.Q⟩

def X (a d : Nat) : Int := (a:Int)+d+5
def V (d : Nat) : Int := (d:Int)+3

theorem profile_positive (w : List Letter) : 0<(profile w).B ∧ 0≤(profile w).Q ∧ (profile w).Q<(profile w).B := by
 induction w with
 | nil => decide
 | cons l w ih => cases l <;> simp only [profile] <;> omega

theorem affine {w a d A D} (h : Run w a d A D) :
 X A D = X a d+(profile w).S ∧
 V D=(profile w).B*V d-(profile w).Q*X a d+(profile w).K := by
 induction h with
 | nil => simp [profile]
 | @high w a d A D hg ht ih =>
   have hx : X (a-d-2) (2*d+3)=X a d+1 := by unfold X; omega
   have hv : V (2*d+3)=2*V d := by unfold V; omega
   rcases ih with ⟨hs,hv'⟩
   rw [hx] at hs hv'
   rw [hv] at hv'
   simp only [profile]
   constructor
   · omega
   · rw [hv']; simp only [Int.mul_add,Int.mul_comm 2,Int.mul_assoc]; omega
 | @far w a d A D hg ht ih =>
   have hx : X (4*a+6) (d-3*a)=X a d+6 := by unfold X; omega
   have hv : V (d-3*a)=4*V d-3*X a d+6 := by unfold V X; omega
   rcases ih with ⟨hs,hv'⟩
   rw [hx] at hs hv'
   rw [hv] at hv'
   simp only [profile]
   constructor
   · omega
   · rw [hv']; simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.mul_assoc,Int.mul_comm 4,Int.mul_comm 3,Int.mul_comm 6]; omega

private theorem pow_ge (h : Nat) : h+1≤2^h := by
 induction h with
 | zero => decide
 | succ h ih => rw [Nat.pow_succ]; omega

/-- Exact leading block legality reduces to its last guard. -/
theorem highBlock_of_end {h r c a d : Nat}
 (hs : a+d=r+c+h) (hv : d+3=2^h*(c+3)) : HighBlock h r c a d := by
 induction h generalizing r c with
 | zero =>
   simp at hv
   subst d
   have he : a=r := by omega
   subst a
   exact HighBlock.nil r c
 | succ h ih =>
   have hpow : 2^(h+1) ≥ h+2 := pow_ge (h+1)
   have hmul := Nat.mul_le_mul_right (c+3) hpow
   have he : (h+2)*(c+3) ≥ 2*c+h+6 := by
     rw [Nat.add_mul,Nat.mul_add h c 3]; omega
   have hg : c+2≤r := by omega
   apply HighBlock.cons hg
   apply ih
   · omega
   · rw [hv,Nat.pow_succ,Nat.mul_assoc]; congr 1

/-- Executable Int guard sequence, retaining all intermediate guards. -/
def Guards : List Letter → Int → Int → Prop
 | [],_,_ => True
 | H::w,x,v => 2*v+1≤x ∧ Guards w (x+1) (2*v)
 | F::w,x,v => 3*x≤4*v ∧ Guards w (x+6) (4*v-3*x+6)

theorem run_guards {w a d A D} (h : Run w a d A D) : Guards w (X a d) (V d) := by
 induction h with
 | nil => trivial
 | @high w a d A D hg ht ih =>
   have hx : X (a-d-2) (2*d+3)=X a d+1 := by unfold X; omega
   have hv : V (2*d+3)=2*V d := by unfold V; omega
   rw [hx,hv] at ih
   exact ⟨by unfold X V; omega,ih⟩
 | @far w a d A D hg ht ih =>
   have hx : X (4*a+6) (d-3*a)=X a d+6 := by unfold X; omega
   have hv : V (d-3*a)=4*V d-3*X a d+6 := by unfold V X; omega
   rw [hx,hv] at ih
   exact ⟨by unfold X V; omega,ih⟩

theorem guards_run {w a d} (h : Guards w (X a d) (V d)) : ∃ A D, Run w a d A D := by
 induction w generalizing a d with
 | nil => exact ⟨a,d,Run.nil a d⟩
 | cons l w ih => cases l with
   | H =>
     rcases h with ⟨hg,ht⟩
     have hguard : d+2≤a := by unfold X V at hg; omega
     have hx : X (a-d-2) (2*d+3)=X a d+1 := by unfold X; omega
     have hv : V (2*d+3)=2*V d := by unfold V; omega
     rw [←hx,←hv] at ht
     obtain ⟨A,D,hr⟩ := ih ht
     exact ⟨A,D,Run.high hguard hr⟩
   | F =>
     rcases h with ⟨hg,ht⟩
     have hguard : 3*a+3≤d := by unfold X V at hg; omega
     have hx : X (4*a+6) (d-3*a)=X a d+6 := by unfold X; omega
     have hv : V (d-3*a)=4*V d-3*X a d+6 := by unfold V X; omega
     rw [←hx,←hv] at ht
     obtain ⟨A,D,hr⟩ := ih ht
     exact ⟨A,D,Run.far hguard hr⟩

theorem run_iff_guards_affine {w a d A D} :
 Run w a d A D ↔ Guards w (X a d) (V d) ∧
 X A D = X a d+(profile w).S ∧
 V D=(profile w).B*V d-(profile w).Q*X a d+(profile w).K := by
 constructor
 · intro h; exact ⟨run_guards h,affine h⟩
 · rintro ⟨hg,hx,hv⟩
   obtain ⟨A',D',hr⟩ := guards_run hg
   obtain ⟨hx',hv'⟩ := affine hr
   have hd : D'=D := by unfold V at hv hv'; omega
   subst D'
   have ha : A'=A := by unfold X at hx hx'; omega
   subst A'
   exact hr


/-- The Python compiler scans the word forward; these snoc formulas
    identify its profile with the source theorem's recursive profile. -/
theorem profile_snoc_H (w : List Letter) :
 profile (w++[H]) = ⟨2*(profile w).B,2*(profile w).Q,(profile w).S+1,2*(profile w).K⟩ := by
 induction w with
 | nil => decide
 | cons l w ih => cases l <;> simp only [List.cons_append,profile,ih] <;> congr 1 <;> omega

theorem profile_snoc_F (w : List Letter) :
 profile (w++[F]) = ⟨4*(profile w).B,4*(profile w).Q+3,(profile w).S+6,4*(profile w).K-3*(profile w).S+6⟩ := by
 induction w with
 | nil => decide
 | cons l w ih => cases l <;> simp only [List.cons_append,profile,ih] <;> congr 1 <;> omega

/-- Exact final non-Equal boundary, expressed in the shifted coordinates. -/
def FinalGuard (x v : Int) : Prop :=
 (x+2≤2*v ∧ 4*v+3≤3*x ∧ x%2=0) ∨ 4*v=3*x-2

theorem finalGuard_iff {a d : Nat} :
 FinalGuard (X a d) (V d) ↔ a≠d ∧ CounterMove a d (4*a+6) 1 := by
 unfold FinalGuard X V
 constructor
 · intro h
   rcases h with ⟨h1,h2,h3⟩ | h
   · exact ⟨by omega,CounterMove.middleOdd a d (by omega) (by omega) (by omega)⟩
   · have hf := CounterMove.far a d (by omega) (by omega)
     have he : d-3*a=1 := by omega
     rw [he] at hf
     exact ⟨by omega,hf⟩
 · rintro ⟨hne,hm⟩
   generalize he : 4*a+6=R at hm
   generalize hc : (1:Nat)=C at hm
   cases hm <;> omega

/-- General arithmetic equivalence for arbitrary words and initial parameters.
    No fixed-word bound, finite k scan, or authentic-root assumption. -/
def FeederCheck (w : List Letter) (x v : Int) (k : Nat) : Prop :=
 let p := profile w
 Guards w x v ∧
 7*((p.Q+1)*x) = 16*(2:Int)^(24*k+21)+7*(p.B*v)-42*(k:Int)-44-7*p.S+7*p.K ∧
 FinalGuard (x+p.S) (p.B*v-p.Q*x+p.K)

theorem feederCheck_iff {w a d k} :
 FeederCheck w (X a d) (V d) k ↔
 ∃ A D, Run w a d A D ∧ A≠D ∧ CounterMove A D (4*A+6) 1 ∧
 7*(4*A+6)+168*k+190=2^(24*k+27) := by
 have hp : (2:Int)^(24*k+27)=64*(2:Int)^(24*k+21) := by
   rw [show 24*k+27=24*k+21+6 by omega,Int.pow_add,show (2:Int)^6=64 by decide,Int.mul_comm]
 constructor
 · intro h
   rcases h with ⟨hg,hi,hf⟩
   obtain ⟨A,D,hr⟩ := guards_run hg
   obtain ⟨hx,hv⟩ := affine hr
   rw [←hx,←hv] at hf
   obtain ⟨hne,hm⟩ := finalGuard_iff.mp hf
   have he : 7*(4*(A:Int)+6)+168*(k:Int)+190=(2:Int)^(24*k+27) := by
     rw [hp]
     rw [Int.add_mul,Int.one_mul] at hi
     have hu : X A D-V D=(A:Int)+2 := by unfold X V; omega
     omega
   have hn : (↑(7*(4*A+6)+168*k+190):Int)=(↑(2^(24*k+27):Nat):Int) := by
     rw [Int.natCast_add,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
     exact he
   exact ⟨A,D,hr,hne,hm,Int.natCast_inj.mp hn⟩
 · rintro ⟨A,D,hr,hne,hm,he⟩
   obtain ⟨hx,hv⟩ := affine hr
   refine ⟨run_guards hr,?_,?_⟩
   · have hn : 7*(4*(A:Int)+6)+168*(k:Int)+190=(2:Int)^(24*k+27) := by
       have hn := Int.natCast_inj.mpr he
       rw [Int.natCast_add,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at hn
       exact hn
     rw [hp] at hn
     rw [Int.add_mul,Int.one_mul]
     have hu : X A D-V D=(A:Int)+2 := by unfold X V; omega
     omega
   · rw [←hx,←hv]
     exact finalGuard_iff.mpr ⟨hne,hm⟩

/-- The leading-block endpoint inequalities are sufficient, not merely necessary. -/
theorem leading_iff {h r c : Nat} {x v : Int}
 (hx : x=(r:Int)+c+h+5) (hv : v=(2:Int)^h*((c:Int)+3)) :
 v+2≤x ↔ ∃ a d, HighBlock h r c a d ∧ X a d=x ∧ V d=v := by
 constructor
 · intro hg
   have hp : 1≤2^h := Nat.one_le_pow _ _ (by decide)
   let dd := 2^h*(c+3)-3
   have hd : dd+3=2^h*(c+3) := by
     have hn := Nat.mul_le_mul_right (c+3) hp
     unfold dd; omega
   have hd' : V dd=v := by
     rw [hv]
     unfold V
     exact_mod_cast hd
   have hdle : dd≤r+c+h := by unfold V at hd'; omega
   let aa := r+c+h-dd
   have hs : aa+dd=r+c+h := by unfold aa; omega
   have hx' : X aa dd=x := by unfold X; omega
   exact ⟨aa,dd,highBlock_of_end hs hd,hx',hd'⟩
 · rintro ⟨a,d,_,hx',hv'⟩
   simp only [X,V] at hx' hv'; omega

/-- Integer scaled guard sequence used by fixed_word.py, avoiding division. -/
def ScaledGuards (n : Int) : List Letter → Int → Int → Prop
 | [],_,_ => True
 | H::w,x,v => 2*v+n≤x ∧ ScaledGuards n w (x+n) (2*v)
 | F::w,x,v => 3*x≤4*v ∧ ScaledGuards n w (x+6*n) (4*v-3*x+6*n)

theorem scaledGuards_iff {n : Int} (hn : 0<n) (w : List Letter) (x v : Int) :
 ScaledGuards n w (n*x) (n*v) ↔ Guards w x v := by
 induction w generalizing x v with
 | nil => rfl
 | cons l w ih =>
   cases l with
   | H =>
     simp only [ScaledGuards,Guards]
     rw [show n*x+n=n*(x+1) by rw [Int.mul_add,Int.mul_one],show 2*(n*v)=n*(2*v) by ac_rfl,ih]
     have he : n*(2*v)+n=n*(2*v+1) := by rw [Int.mul_add,Int.mul_one]
     rw [he,Int.mul_le_mul_left hn]
   | F =>
     simp only [ScaledGuards,Guards]
     rw [show n*x+6*n=n*(x+6) by rw [Int.mul_add,Int.mul_comm 6 n],show 4*(n*v)-3*(n*x)+6*n=n*(4*v-3*x+6) by simp only [Int.mul_add,Int.mul_sub]; congr 1 <;> ac_rfl,ih]
     rw [show 3*(n*x)=n*(3*x) by ac_rfl,show 4*(n*v)=n*(4*v) by ac_rfl,Int.mul_le_mul_left hn]

#print axioms profile_snoc_H
#print axioms profile_snoc_F
#print axioms run_iff_guards_affine
#print axioms feederCheck_iff
#print axioms leading_iff
#print axioms scaledGuards_iff
/-- Final guard in the same scaled coordinates. -/
def ScaledFinal (n x v : Int) : Prop :=
 (x+2*n≤2*v ∧ 4*v+3*n≤3*x ∧ x%(2*n)=0) ∨ 4*v=3*x-2*n

theorem scaledFinal_iff {n : Int} (hn : 0<n) (x v : Int) :
 ScaledFinal n (n*x) (n*v) ↔ FinalGuard x v := by
 unfold ScaledFinal FinalGuard
 rw [show n*x+2*n=n*(x+2) by rw [Int.mul_add,Int.mul_comm 2 n],
     show 2*(n*v)=n*(2*v) by ac_rfl,
     show 4*(n*v)+3*n=n*(4*v+3) by rw [Int.mul_add]; congr 1 <;> ac_rfl,
     show 3*(n*x)=n*(3*x) by ac_rfl,
     show 2*n=n*2 by ac_rfl,
     Int.mul_le_mul_left hn,Int.mul_le_mul_left hn,
     Int.mul_emod_mul_of_pos x 2 hn,
     show 4*(n*v)=n*(4*v) by ac_rfl,
     ←Int.mul_sub]
 have h0 : n≠0 := by omega
 rw [Int.mul_eq_zero]
 simp only [h0,false_or]
 constructor
 · rintro (h|h)
   · exact Or.inl h
   · exact Or.inr (Int.eq_of_mul_eq_mul_left h0 h)
 · rintro (h|h)
   · exact Or.inl h
   · exact Or.inr (congrArg (fun z => n*z) h)

/-- A division-free arithmetic certificate for the full epoch. The candidate
    anchor r can be reconstructed from the numerator by exact division. -/
def CompiledCheck (w : List Letter) (r c h k : Nat) : Prop :=
 let p := profile w
 let n := 7*(p.Q+1)
 let v := (2:Int)^h*((c:Int)+3)
 let z := 16*(2:Int)^(24*k+21)+7*(p.B*v)-42*(k:Int)-44-7*p.S+7*p.K
 z=n*((r:Int)+c+h+5) ∧ n*(v+2)≤z ∧ ScaledGuards n w z (n*v) ∧
 ScaledFinal n (z+n*p.S) (p.B*(n*v)-p.Q*z+n*p.K)

theorem compiledCheck_iff {w r c h k} : CompiledCheck w r c h k ↔
 ∃ a d A D, HighBlock h r c a d ∧ Run w a d A D ∧ A≠D ∧
 CounterMove A D (4*A+6) 1 ∧ 7*(4*A+6)+168*k+190=2^(24*k+27) := by
 let p := profile w
 let n := 7*(p.Q+1)
 let x := (r:Int)+c+h+5
 let v := (2:Int)^h*((c:Int)+3)
 let z := 16*(2:Int)^(24*k+21)+7*(p.B*v)-42*(k:Int)-44-7*p.S+7*p.K
 have hn : 0<n := by have hp := (profile_positive w).2.1; dsimp [n,p]; omega
 have hlead := leading_iff (h:=h) (r:=r) (c:=c) (x:=x) (v:=v) rfl rfl
 have hscale (hz : z=n*x) :
    ScaledGuards n w z (n*v) ∧ ScaledFinal n (z+n*p.S) (p.B*(n*v)-p.Q*z+n*p.K) ↔
    Guards w x v ∧ FinalGuard (x+p.S) (p.B*v-p.Q*x+p.K) := by
   rw [hz,scaledGuards_iff hn]
   rw [show n*x+n*p.S=n*(x+p.S) from (Int.mul_add n x p.S).symm,
       show p.B*(n*v)-p.Q*(n*x)+n*p.K=n*(p.B*v-p.Q*x+p.K) by simp only [Int.mul_add,Int.mul_sub]; congr 1 <;> ac_rfl,
       scaledFinal_iff hn]
 change (z=n*x ∧ n*(v+2)≤z ∧ ScaledGuards n w z (n*v) ∧ ScaledFinal n (z+n*p.S) (p.B*(n*v)-p.Q*z+n*p.K)) ↔ _
 constructor
 · rintro ⟨hz,hb,hg,hf⟩
   have hb' : v+2≤x := (Int.mul_le_mul_left hn).mp (hz ▸ hb)
   obtain ⟨a,d,hl,hx,hv⟩ := hlead.mp hb'
   obtain ⟨hg',hf'⟩ := (hscale hz).mp ⟨hg,hf⟩
   have hcheck : FeederCheck w (X a d) (V d) k := by
     rw [hx,hv]
     change Guards w x v ∧ 7*((p.Q+1)*x)=z ∧ FinalGuard (x+p.S) (p.B*v-p.Q*x+p.K)
     exact ⟨hg',by rw [hz]; dsimp [n]; ac_rfl,hf'⟩
   obtain ⟨A,D,hr,hne,hm,he⟩ := feederCheck_iff.mp hcheck
   exact ⟨a,d,A,D,hl,hr,hne,hm,he⟩
 · rintro ⟨a,d,A,D,hl,hr,hne,hm,he⟩
   obtain ⟨hs,hv0⟩ := highBalance hl
   have hx : X a d=x := by unfold X x; omega
   have hv : V d=v := by unfold V v; exact_mod_cast hv0
   have hcheck := feederCheck_iff.mpr ⟨A,D,hr,hne,hm,he⟩
   rw [hx,hv] at hcheck
   change Guards w x v ∧ 7*((p.Q+1)*x)=z ∧ FinalGuard (x+p.S) (p.B*v-p.Q*x+p.K) at hcheck
   obtain ⟨hg,hz',hf⟩ := hcheck
   have hz : z=n*x := by rw [←hz']; dsimp [n]; ac_rfl
   have hb := hlead.mpr ⟨a,d,hl,hx,hv⟩
   have hb' := (Int.mul_le_mul_left hn).mpr hb
   rw [←hz] at hb'
   exact ⟨hz,hb',(hscale hz).mpr ⟨hg,hf⟩⟩

#print axioms scaledFinal_iff
#print axioms compiledCheck_iff
/-- Conversion to the original counter relation, without weakening any guards. -/
theorem run_source {w a d A D} (h : Run w a d A D) : SourceInterior a d A D := by
 induction h with
 | nil => exact SourceInterior.nil _ _
 | high hg ht ih => exact SourceInterior.cons (CounterMove.high _ _ hg) (by omega) ih
 | far hg ht ih => exact SourceInterior.cons (CounterMove.far _ _ (by omega) (by omega)) (by omega) ih

theorem source_run {a d A D} (h : SourceInterior a d A D) : ∃ w, Run w a d A D := by
 induction h with
 | nil => exact ⟨[],Run.nil _ _⟩
 | cons hm hq ht ih =>
   obtain ⟨w,hw⟩ := ih
   cases hm with
   | high => exact ⟨H::w,Run.high (by assumption) hw⟩
   | far => exact ⟨F::w,Run.far (by omega) hw⟩
   | equal => omega
   | middleEven => omega
   | middleOdd => omega

/-- Eliminate the unknown start anchor: exact divisibility plus nonnegativity
    is equivalent to a natural-number solution of the numerator equation. -/
theorem numerator_exists {n z base : Int} (hn : 0<n) :
 (n∣z ∧ n*base≤z) ↔ ∃ r : Nat, z=n*((r:Int)+base) := by
 constructor
 · rintro ⟨⟨t,ht⟩,hb⟩
   have htb : base≤t := (Int.mul_le_mul_left hn).mp (ht ▸ hb)
   let r := (t-base).toNat
   have hr : (r:Int)=t-base := Int.toNat_of_nonneg (by omega)
   exact ⟨r,by rw [hr,show t-base+base=t by omega]; exact ht⟩
 · rintro ⟨r,hr⟩
   refine ⟨⟨(r:Int)+base,hr⟩,?_⟩
   rw [hr]
   exact (Int.mul_le_mul_left hn).mpr (by omega)

/-- Anchor-free certificate exactly as in the symbolic classifier. -/
def CandidateCheck (w : List Letter) (c h k : Nat) : Prop :=
 let p := profile w
 let n := 7*(p.Q+1)
 let v := (2:Int)^h*((c:Int)+3)
 let z := 16*(2:Int)^(24*k+21)+7*(p.B*v)-42*(k:Int)-44-7*p.S+7*p.K
 (n∣z) ∧ n*((c:Int)+h+5)≤z ∧ n*(v+2)≤z ∧ ScaledGuards n w z (n*v) ∧
 ScaledFinal n (z+n*p.S) (p.B*(n*v)-p.Q*z+n*p.K)

theorem candidateCheck_iff {w c h k} : CandidateCheck w c h k ↔
 ∃ r a d A D, HighBlock h r c a d ∧ Run w a d A D ∧ A≠D ∧
 CounterMove A D (4*A+6) 1 ∧ 7*(4*A+6)+168*k+190=2^(24*k+27) := by
 let p := profile w
 let n := 7*(p.Q+1)
 let v := (2:Int)^h*((c:Int)+3)
 let z := 16*(2:Int)^(24*k+21)+7*(p.B*v)-42*(k:Int)-44-7*p.S+7*p.K
 let base := (c:Int)+h+5
 have hn : 0<n := by have hp := (profile_positive w).2.1; dsimp [n,p]; omega
 change (n∣z) ∧ n*base≤z ∧ n*(v+2)≤z ∧ ScaledGuards n w z (n*v) ∧ ScaledFinal n (z+n*p.S) (p.B*(n*v)-p.Q*z+n*p.K) ↔ _
 constructor
 · rintro ⟨hd,hb,hv,hg,hf⟩
   obtain ⟨r,hr⟩ := (numerator_exists hn).mp ⟨hd,hb⟩
   have hc : CompiledCheck w r c h k := by
     change z=n*((r:Int)+c+h+5) ∧ _
     have he : (r:Int)+base=(r:Int)+c+h+5 := by unfold base; omega
     rw [he] at hr
     exact ⟨hr,hv,hg,hf⟩
   obtain ⟨a,d,A,D,hl,hw,hne,hm,he⟩ := compiledCheck_iff.mp hc
   exact ⟨r,a,d,A,D,hl,hw,hne,hm,he⟩
 · rintro ⟨r,a,d,A,D,hl,hw,hne,hm,he⟩
   have hc := compiledCheck_iff.mpr ⟨a,d,A,D,hl,hw,hne,hm,he⟩
   change z=n*((r:Int)+c+h+5) ∧ _ at hc
   obtain ⟨hr,hv,hg,hf⟩ := hc
   have h : (r:Int)+c+h+5=(r:Int)+base := by unfold base; omega
   rw [h] at hr
   obtain ⟨hd,hb⟩ := (numerator_exists hn).mpr ⟨r,hr⟩
   exact ⟨hd,hb,hv,hg,hf⟩

theorem compiledCheck_unique {w r r' c h k} (h1 : CompiledCheck w r c h k) (h2 : CompiledCheck w r' c h k) : r=r' := by
 have hn : 0<7*((profile w).Q+1) := by have hp := (profile_positive w).2.1; omega
 have he := h1.1.symm.trans h2.1
 have h := Int.eq_of_mul_eq_mul_left (by omega : 7*((profile w).Q+1)≠0) he
 omega

#print axioms run_source
#print axioms source_run
#print axioms candidateCheck_iff
#print axioms compiledCheck_unique
end BB6.Agent31F321FixedWord
