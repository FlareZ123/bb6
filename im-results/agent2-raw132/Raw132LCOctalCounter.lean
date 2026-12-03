import Raw132LDRunBridge
import Agent46CanonicalCut
namespace BB6.Agent46Raw132LCOctal
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2Raw132LDRunBridge (bits Equiv equiv_refl equiv_symm equiv_trans equiv_run bits_head_eq bits_tail_eq)
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def table : PartialMachine := FAR.fromCodes [7,6,11,20,13,3,17,16,10,24,5,22]
def O (n : Nat) : List Bool := List.replicate n true
def cfg (k : Nat) (R : List Bool) : Z0 := ⟨0,R.headD false :: (O (3*k) ++ [true,true,false]),R.tail⟩
def hub := cfg 0

theorem ones_snoc (n : Nat) (R : List Bool) : O n ++ true::R = O (n+1) ++ R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::(O n ++ true::R) = true::(O (n+1) ++ R)
    rw [ih]

theorem scan_one (k : Nat) (R : List Bool) : run0 table 3 (cfg k (false::false::true::R)) = some (cfg (k+1) R) := by
  have h : 3*(k+1)=3*k+3 := by omega
  unfold cfg
  rw [h]
  rfl

theorem f_one (L R : List Bool) : run0 table 1 ⟨5,true::L,R⟩ = some ⟨5,L,true::R⟩ := by rfl

theorem f_sweep (n : Nat) (R : List Bool) : run0 table n ⟨5,O n++[false],R⟩ = some ⟨5,[false],O n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (f_one (O n++[false]) R) (ih (true::R))
    rw [ones_snoc n R,show 1+n=n+1 by omega] at h
    exact h

theorem f_finish (R : List Bool) : run0 table 5 ⟨5,[false],true::true::R⟩ = some (hub R) := by rfl

theorem f_return (n : Nat) (R : List Bool) : run0 table (n+2+5) ⟨5,O (n+2)++[false],R⟩ = some (hub (O n++R)) := by
  exact join0 (f_sweep (n+2) R) (f_finish (O n++R))

theorem odd_base (b c : Bool) (R : List Bool) : run0 table 16 (hub (true::b::c::R)) = some (hub (false::b::c::R)) := by rfl

theorem odd_turn (k : Nat) (b c : Bool) (R : List Bool) : run0 table 2 (cfg (k+1) (true::b::c::R)) = some ⟨5,O (3*k+4)++[false],false::true::b::c::R⟩ := by
  unfold cfg
  rw [show 3*(k+1)=3*k+3 by omega]
  change some (⟨5,true::(true::(O (3*k) ++ [true,true,false])),false::true::b::c::R⟩ : Z0) = _
  rw [ones_snoc (3*k) [true,false],ones_snoc (3*k+1) [false]]
  rfl

theorem even_turn (k : Nat) (c : Bool) (R : List Bool) : run0 table 2 (cfg k (false::true::c::R)) = some ⟨5,O (3*k+3)++[false],false::c::R⟩ := by
  change some (⟨5,true::(O (3*k) ++ [true,true,false]),false::c::R⟩ : Z0) = _
  rw [ones_snoc (3*k) [true,false],ones_snoc (3*k+1) [false]]
  rfl

theorem zero_odd_turn (k : Nat) (b c : Bool) (R : List Bool) : run0 table 8 (cfg k (false::false::false::true::b::c::R)) = some ⟨5,O (3*k+3)++[false],false::true::false::b::c::R⟩ := by
  change some (⟨5,true::(O (3*k) ++ [true,true,false]),false::true::false::b::c::R⟩ : Z0) = _
  rw [ones_snoc (3*k) [true,false],ones_snoc (3*k+1) [false]]
  rfl

theorem zero_even_turn (k : Nat) (c : Bool) (R : List Bool) : run0 table 14 (cfg k (false::false::false::false::false::c::R)) = some ⟨5,O (3*k+3)++[false],false::true::false::false::c::R⟩ := by
  change some (⟨5,true::(O (3*k) ++ [true,true,false]),false::true::false::false::c::R⟩ : Z0) = _
  rw [ones_snoc (3*k) [true,false],ones_snoc (3*k+1) [false]]
  rfl

def D (a b c : Bool) (R : List Bool) := a::b::c::R
def P (a b c : Bool) : Nat → List Bool → List Bool
  | 0,R => R
  | n+1,R => D a b c (P a b c n R)
abbrev P4 := P false false true
abbrev P7 := P true true true

theorem p_snoc (a b c : Bool) (n : Nat) (R : List Bool) : P a b c n (D a b c R) = P a b c (n+1) R := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [P]; rw [ih]; rfl
theorem p7_ones (n : Nat) (R : List Bool) : P7 n R = O (3*n)++R := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 3*(n+1)=3*n+3 by omega]; change true::true::true::P7 n R = _; rw [ih]; rfl

theorem scan_all (k n : Nat) (R : List Bool) : run0 table (3*n) (cfg k (P4 n R)) = some (cfg (k+n) R) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have h := join0 (scan_one k (P4 n R)) (ih (k+1))
    rw [show 3+3*n=3*(n+1) by omega,show k+1+n=k+(n+1) by omega] at h
    exact h

theorem odd_rule (k : Nat) (b c : Bool) (R : List Bool) : run0 table (6*k+14) (hub (P4 (k+1) (D true b c R))) = some (hub (P7 k (D true true false (D true b c R)))) := by
  have t := odd_turn k b c R
  have g := f_return (3*k+2) (false::true::b::c::R)
  rw [show 3*k+4=3*k+2+2 by omega] at t
  have sc := scan_all 0 (k+1) (D true b c R)
  simp only [Nat.zero_add] at sc
  have h := join0 (join0 sc t) g
  rw [show 3*(k+1)+2+(3*k+2+2+5)=6*k+14 by omega] at h
  rw [p7_ones]
  rw [← ones_snoc (3*k+1) (false::true::b::c::R),← ones_snoc (3*k) (true::false::true::b::c::R)] at h
  exact h

theorem even_rule (k : Nat) (c : Bool) (R : List Bool) : run0 table (6*k+10) (hub (P4 k (D false true c R))) = some (hub (P7 k (D true false c R))) := by
  have sc := scan_all 0 k (D false true c R)
  simp only [Nat.zero_add] at sc
  have t := even_turn k c R
  rw [show 3*k+3=3*k+1+2 by omega] at t
  have h := join0 (join0 sc t) (f_return (3*k+1) (false::c::R))
  rw [show 3*k+2+(3*k+1+2+5)=6*k+10 by omega,← ones_snoc (3*k) (false::c::R)] at h
  rw [p7_ones]; exact h

theorem zero_odd_rule (k : Nat) (b c : Bool) (R : List Bool) : run0 table (6*k+16) (hub (P4 k (D false false false (D true b c R)))) = some (hub (P7 k (D true false true (D false b c R)))) := by
  have sc := scan_all 0 k (D false false false (D true b c R))
  simp only [Nat.zero_add] at sc
  have t := zero_odd_turn k b c R
  rw [show 3*k+3=3*k+1+2 by omega] at t
  have h := join0 (join0 sc t) (f_return (3*k+1) (false::true::false::b::c::R))
  rw [show 3*k+8+(3*k+1+2+5)=6*k+16 by omega,← ones_snoc (3*k) (false::true::false::b::c::R)] at h
  rw [p7_ones]; exact h

theorem zero_even_rule (k : Nat) (c : Bool) (R : List Bool) : run0 table (6*k+22) (hub (P4 k (D false false false (D false false c R)))) = some (hub (P7 k (D true false true (D false false c R)))) := by
  have sc := scan_all 0 k (D false false false (D false false c R))
  simp only [Nat.zero_add] at sc
  have t := zero_even_turn k c R
  rw [show 3*k+3=3*k+1+2 by omega] at t
  have h := join0 (join0 sc t) (f_return (3*k+1) (false::true::false::false::c::R))
  rw [show 3*k+14+(3*k+1+2+5)=6*k+22 by omega,← ones_snoc (3*k) (false::true::false::false::c::R)] at h
  rw [p7_ones]; exact h

-- Exact costs of the two mutually inductive sections.
def costs : Nat → Nat × Nat
  | 0 => (0,16)
  | n+1 => let (a,o) := costs n; (2*a+2*o+6*n+10,3*a+3*o+18*n+40)

def A (n : Nat) := (costs n).1
def Q (n : Nat) := (costs n).2

theorem A_next (n : Nat) : A (n+1) = 2*A n+2*Q n+6*n+10 := by rfl
theorem Q_next (n : Nat) : Q (n+1) = 3*A n+3*Q n+18*n+40 := by rfl

theorem two_sections (n : Nat) :
  (∀ R, run0 table (A n) (hub (P7 n R)) = some (hub (P4 n R))) ∧
  (∀ b c R, run0 table (Q n) (hub (P4 n (D true b c R))) = some (hub (P4 n (D false b c R)))) := by
  induction n with
  | zero => exact ⟨fun _ => rfl,odd_base⟩
  | succ n ih =>
    obtain ⟨ha,hq⟩ := ih
    constructor
    · intro R
      unfold P7 P4
      rw [← p_snoc true true true,← p_snoc false false true,A_next]
      have h := join0 (ha (D true true true R)) (hq true true R)
      have h := join0 h (even_rule n true R)
      have h := join0 h (ha (D true false true R))
      have h := join0 h (hq false true R)
      rw [show A n+Q n+(6*n+10)+A n+Q n=2*A n+2*Q n+6*n+10 by omega] at h
      exact h
    · intro b c R
      rw [Q_next]
      have h := odd_rule n b c R
      have h := join0 h (ha (D true true false (D true b c R)))
      have h := join0 h (hq true false (D true b c R))
      have h := join0 h (even_rule n false (D true b c R))
      have h := join0 h (ha (D true false false (D true b c R)))
      have h := join0 h (hq false false (D true b c R))
      have h := join0 h (zero_odd_rule n b c R)
      have h := join0 h (ha (D true false true (D false b c R)))
      have h := join0 h (hq false true (D false b c R))
      unfold P4 at h
      rw [p_snoc false false true] at h
      rw [show 6*n+14+A n+Q n+(6*n+10)+A n+Q n+(6*n+16)+A n+Q n=3*A n+3*Q n+18*n+40 by omega] at h
      exact h

theorem clock_sum (n : Nat) : A n + Q n + 6*n+14 = 30*5^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [A_next,Q_next,Nat.pow_succ]; omega

theorem pad_bits (a b c : Bool) (R S : List Bool) (h : bits R = bits S) : bits (D a b c R) = bits (D a b c S) := by
  simp only [D,bits,h]
theorem pad_p4 (n : Nat) (R S : List Bool) (h : bits R = bits S) : bits (P4 n R) = bits (P4 n S) := by
  induction n with
  | zero => exact h
  | succ n ih => exact pad_bits false false true _ _ ih

theorem hub_equiv (R S : List Bool) (h : bits R = bits S) : Equiv (hub R) (hub S) := by
  obtain h1 := bits_head_eq h
  obtain h2 := bits_tail_eq h
  exact ⟨rfl,by simp only [hub,cfg,h1],h2⟩

theorem growth (n : Nat) : ∃ z, run0 table (30*5^n+8) (hub (P4 n [])) = some z ∧ Equiv z (hub (P4 (n+1) [])) := by
  let zeros := D false false false (D false false false [])
  have t := zero_even_rule n false []
  obtain ⟨ha,hq⟩ := two_sections n
  have h := join0 (join0 t (ha (D true false true (D false false false [])))) (hq false true (D false false false []))
  unfold P4 at h
  rw [p_snoc false false true] at h
  have hc : 6*n+22+A n+Q n=30*5^n+8 := by have hs := clock_sum n; omega
  rw [hc] at h
  have he := hub_equiv (P4 n zeros) (P4 n []) (pad_p4 n _ _ rfl)
  obtain ⟨z,hz,hz'⟩ := equiv_run table _ he h
  exact ⟨z,hz,equiv_trans (equiv_symm hz') (hub_equiv _ _ (pad_p4 (n+1) _ _ rfl))⟩

theorem entry : ∃ z, run0 table 28 ⟨0,[],[]⟩ = some z ∧ Equiv z (hub []) := by
  exact ⟨_,rfl,⟨rfl,rfl,rfl⟩⟩

theorem live (k : Nat) : ∃ t n z, k ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some z ∧ Equiv z (hub (P4 n [])) := by
  induction k with
  | zero => obtain ⟨z,hz,he⟩ := entry; exact ⟨28,0,z,by omega,hz,he⟩
  | succ k ih =>
    obtain ⟨t,n,z,ht,hz,he⟩ := ih
    obtain ⟨z',hz',he'⟩ := growth n
    obtain ⟨w,hw,hew⟩ := equiv_run table _ (equiv_symm he) hz'
    exact ⟨t+(30*5^n+8),n+1,w,by omega,join0 hz hw,equiv_trans (equiv_symm hew) he'⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,w,z,ht,hr,_⟩ := live n
  have hz : (zrun table t start).map project = some z := (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some zz =>
    have H := zrun_sound table m hm t start zz h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n blank).bind (run m (t-n)) = some (embed zz) at H
    cases he : run m n blank with
    | none => rw [he] at H; contradiction
    | some c => rfl

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never m hm)

#print axioms cover
end BB6.Agent46Raw132LCOctal
