import GapKernel
import Lean.Elab.Tactic.Omega

namespace BB6Coverage.Agent46GapExt
open BB6Coverage Agent31Pump
open BB6Coverage.Agent46Gap (LEq ZEq leq_refl leq_symm leq_trans leq_cons leq_nil_zero leq_zeros zeq_refl zeq_symm zeq_trans run_congr step_none_congr gap gaps)

/-- The three extended F0 variants omitted by the original gap kernel. -/
inductive Variant where
  | lc1 | lc0 | le0
  deriving DecidableEq, Repr

def fmove : Variant → Move
  | .lc1 => ⟨true,false,2⟩
  | .lc0 => ⟨false,false,2⟩
  | .le0 => ⟨false,false,4⟩

def table (v : Variant) : PartialMachine := fun (q,b) =>
  some (match q.val,b with
  | 0,false => some ⟨true,true,1⟩
  | 0,true  => some ⟨false,false,2⟩
  | 1,false => some ⟨false,true,2⟩
  | 1,true  => some ⟨false,true,1⟩
  | 2,false => some ⟨true,false,3⟩
  | 2,true  => some ⟨false,true,4⟩
  | 3,false => some ⟨false,false,4⟩
  | 3,true  => some ⟨false,false,5⟩
  | 4,false => some ⟨true,false,0⟩
  | 4,true  => some ⟨false,false,1⟩
  | 5,false => some (fmove v)
  | _,_ => none)

def Exec (v : Variant) (n : Nat) (a b : Z0) : Prop :=
  ∃ z, run0 (table v) n a = some z ∧ ZEq z b

theorem exactE {v n a b} (h : run0 (table v) n a = some b) :
    Exec v n a b := ⟨b,h,zeq_refl b⟩
theorem reflE (v : Variant) (a : Z0) : Exec v 0 a a := exactE rfl
theorem joinE {v n k a b c}
    (h : Exec v n a b) (g : Exec v k b c) : Exec v (n+k) a c := by
  obtain ⟨z,hz,hzb⟩ := h
  obtain ⟨t,ht,htc⟩ := g
  obtain ⟨u,hu,htu⟩ := run_congr (table v) k (zeq_symm hzb) ht
  exact ⟨u,join0 hz hu,zeq_trans (zeq_symm htu) htc⟩
theorem frameE {v n a b c d} (ha : ZEq a b) (hb : ZEq c d)
    (h : Exec v n a c) : Exec v n b d := by
  obtain ⟨z,hz,hzc⟩ := h
  obtain ⟨t,ht,hzt⟩ := run_congr (table v) n ha hz
  exact ⟨t,ht,zeq_trans (zeq_symm hzt) (zeq_trans hzc hb)⟩

theorem zeros_eq (n k : Nat) : LEq (List.replicate n false) (List.replicate k false) :=
  leq_trans (leq_symm (leq_zeros n)) (leq_zeros k)

inductive Sep where
  | one | two
  deriving DecidableEq, Repr
def Sep.val : Sep → Nat
  | .one => 1
  | .two => 2
inductive Run where
  | one | two | three
  deriving DecidableEq, Repr
def Run.val : Run → Nat
  | .one => 1
  | .two => 2
  | .three => 3
inductive Small where
  | one | two
  deriving DecidableEq, Repr
def Small.val : Small → Nat
  | .one => 1
  | .two => 2
def Small.run : Small → Run
  | .one => .one
  | .two => .two
def Small.inc : Small → Run
  | .one => .two
  | .two => .three
inductive First where
  | one | two | three | four
  deriving DecidableEq, Repr
def First.val : First → Nat
  | .one => 1
  | .two => 2
  | .three => 3
  | .four => 4
def First.after : Run → First
  | .one => .two
  | .two => .three
  | .three => .four

/-- Each near-to-far token contains the separator *before* that run. -/
abbrev Tail := List (Sep × Run)
def t1 (r : Run) : Sep × Run := (.one,r)
def t2 (r : Run) : Sep × Run := (.two,r)
def u : Sep × Run := t1 .one
def tailBits : Tail → List Bool
  | [] => []
  | (d,r)::T => List.replicate d.val false ++ (List.replicate r.val true ++ tailBits T)
def A1 (G : List Nat) (T : Tail) : Z0 := ⟨0,true::gaps G,true::tailBits T⟩
def A0 (G : List Nat) (a : First) (T : Tail) : Z0 :=
  ⟨0,false::gaps G,List.replicate a.val true ++ tailBits T⟩
def B (G : List Nat) (h : Small) (extra : Bool) (T : Tail) : Z0 :=
  ⟨1,gaps G,List.replicate (if extra then 3 else 2) false ++ (List.replicate h.val true ++ tailBits T)⟩
def F (G : List Nat) (h : Small) (T : Tail) : Z0 :=
  ⟨5,gaps G,false::(List.replicate h.val true ++ tailBits T)⟩
def C (G : List Nat) : Z0 := A1 G [u]

def bh (h : Small) (extra : Bool) : Sep × Run :=
  (if extra then .two else .one,h.run)
def bt (h : Small) (extra : Bool) (T : Tail) : Tail := u::bh h extra::T
def bm (h : Small) (extra : Bool) (T : Tail) : Tail :=
  if extra then u::t1 h.run::T else t1 h.inc::T

theorem root (v : Variant) : run0 (table v) 32 ⟨0,[],[]⟩ = some (C [2,0,2]) := by
  cases v <;> rfl

-- The arbitrary tails are untouched by each fixed-size literal macro.
theorem a_zero (v : Variant) (G : List Nat) (T : Tail) :
    Exec v 3 (A1 (0::G) T) (A0 G .two T) := by
  apply exactE; cases v <;> rfl
theorem a_one (v : Variant) (G : List Nat) (T : Tail) :
    Exec v 3 (A1 (1::G) T) (F G .one (u::T)) := by
  apply exactE; cases v <;> rfl
theorem a_two (v : Variant) (G : List Nat) (T : Tail) :
    Exec v 4 (A1 (2::G) T) (B G .one false (u::T)) := by
  apply exactE; cases v <;> rfl
theorem a_three (v : Variant) (G : List Nat) (T : Tail) :
    Exec v 4 (A1 (3::G) T) (A1 G (u::u::T)) := by
  apply exactE; cases v <;> rfl
theorem a_large (v : Variant) (n : Nat) (G : List Nat) (T : Tail) :
    Exec v 4 (A1 ((n+4)::G) T) (A0 (n::G) .one (u::u::T)) := by
  apply exactE; cases v <;> rfl
theorem a_empty (v : Variant) (T : Tail) :
    Exec v 4 (A1 [] T) (A0 [] .one (u::u::T)) := by
  cases v <;> exact ⟨_,rfl,⟨rfl,leq_nil_zero,leq_refl _⟩⟩

theorem b_one (v : Variant) (h : Small) (extra : Bool) (G : List Nat) (T : Tail) :
    Exec v 4 (B (1::G) h extra T) (B G .one false (bh h extra::T)) := by
  apply exactE; cases v <;> cases h <;> cases extra <;> rfl
theorem b_zero_zero (v : Variant) (h : Small) (extra : Bool) (G : List Nat) (T : Tail) :
    Exec v 5 (B (0::0::G) h extra T) (A1 G (bm h extra T)) := by
  apply exactE; cases v <;> cases h <;> cases extra <;> rfl
theorem b_zero_pos (v : Variant) (h : Small) (extra : Bool) (n : Nat) (G : List Nat) (T : Tail) :
    Exec v 5 (B (0::(n+1)::G) h extra T) (A0 (n::G) .one (bm h extra T)) := by
  apply exactE; cases v <;> cases h <;> cases extra <;> rfl
theorem b_zero_empty (v : Variant) (h : Small) (extra : Bool) (T : Tail) :
    Exec v 5 (B [0] h extra T) (A0 [] .one (bm h extra T)) := by
  cases v <;> cases h <;> cases extra <;> exact ⟨_,rfl,⟨rfl,leq_nil_zero,leq_refl _⟩⟩
theorem b_two (v : Variant) (h : Small) (extra : Bool) (G : List Nat) (T : Tail) :
    Exec v 4 (B (2::G) h extra T) (A1 G (bt h extra T)) := by
  apply exactE; cases v <;> cases h <;> cases extra <;> rfl
theorem b_large (v : Variant) (h : Small) (extra : Bool) (n : Nat) (G : List Nat) (T : Tail) :
    Exec v 4 (B ((n+3)::G) h extra T) (A0 (n::G) .one (bt h extra T)) := by
  apply exactE; cases v <;> cases h <;> cases extra <;> rfl
theorem b_empty (v : Variant) (h : Small) (extra : Bool) (T : Tail) :
    Exec v 4 (B [] h extra T) (A0 [] .one (bt h extra T)) := by
  cases v <;> cases h <;> cases extra <;> exact ⟨_,rfl,⟨rfl,leq_nil_zero,leq_refl _⟩⟩

theorem f_halt (v : Variant) (h : Small) (G : List Nat) (T : Tail) :
    step0 (table v) (F (0::G) h T) = none := by
  cases v <;> rfl

theorem f_lc1_two (h : Small) (G : List Nat) (T : Tail) :
    Exec .lc1 3 (F (2::G) h T) (F G .two (t1 h.run::T)) := by
  apply exactE; cases h <;> rfl
theorem f_lc0_two (h : Small) (G : List Nat) (T : Tail) :
    Exec .lc0 3 (F (2::G) h T) (F G .one (t2 h.run::T)) := by
  apply exactE; cases h <;> rfl
theorem f_le0_two (h : Small) (G : List Nat) (T : Tail) :
    Exec .le0 2 (F (2::G) h T) (A1 G (t2 h.run::T)) := by
  apply exactE; cases h <;> rfl

theorem f_lc1_three (h : Small) (G : List Nat) (T : Tail) :
    Exec .lc1 4 (F (3::G) h T) (B G .two false (t1 h.run::T)) := by
  apply exactE; cases h <;> rfl
theorem f_lc0_three (h : Small) (G : List Nat) (T : Tail) :
    Exec .lc0 4 (F (3::G) h T) (B G .one false (t2 h.run::T)) := by
  apply exactE; cases h <;> rfl

theorem f_lc1_four (h : Small) (G : List Nat) (T : Tail) :
    Exec .lc1 4 (F (4::G) h T) (A1 G (t1 .two::t1 h.run::T)) := by
  apply exactE; cases h <;> rfl
theorem f_lc0_four (h : Small) (G : List Nat) (T : Tail) :
    Exec .lc0 4 (F (4::G) h T) (A1 G (u::t2 h.run::T)) := by
  apply exactE; cases h <;> rfl

theorem f_lc1_large (h : Small) (n : Nat) (G : List Nat) (T : Tail) :
    Exec .lc1 4 (F ((n+5)::G) h T) (A0 (n::G) .one (t1 .two::t1 h.run::T)) := by
  apply exactE; cases h <;> rfl
theorem f_lc0_large (h : Small) (n : Nat) (G : List Nat) (T : Tail) :
    Exec .lc0 4 (F ((n+5)::G) h T) (A0 (n::G) .one (u::t2 h.run::T)) := by
  apply exactE; cases h <;> rfl
theorem f_le0_large (h : Small) (n : Nat) (G : List Nat) (T : Tail) :
    Exec .le0 8 (F ((n+3)::G) h T) (A1 (n::G) (t1 h.inc::T)) := by
  apply exactE; cases h <;> rfl

theorem f_lc1_empty (h : Small) (T : Tail) :
    Exec .lc1 4 (F [] h T) (A0 [] .one (t1 .two::t1 h.run::T)) := by
  cases h <;> exact ⟨_,rfl,⟨rfl,leq_nil_zero,leq_refl _⟩⟩
theorem f_lc0_empty (h : Small) (T : Tail) :
    Exec .lc0 4 (F [] h T) (A0 [] .one (u::t2 h.run::T)) := by
  cases h <;> exact ⟨_,rfl,⟨rfl,leq_nil_zero,leq_refl _⟩⟩
theorem f_le0_empty (h : Small) (T : Tail) :
    Exec .le0 8 (F [] h T) (A1 [] (t1 h.inc::T)) := by
  apply exactE; cases h <;> rfl

theorem f_lc0_one (h : Small) (G : List Nat) (T : Tail) :
    Exec .lc0 3 (F (1::G) h T) (A0 G .one (t1 h.run::T)) := by
  apply exactE; cases h <;> rfl
theorem f_le0_one (h : Small) (G : List Nat) (T : Tail) :
    Exec .le0 2 (F (1::G) h T) (B G h true T) := by
  apply exactE; cases h <;> rfl

theorem f_lc1_one_zero (h : Small) (G : List Nat) (T : Tail) :
    Exec .lc1 7 (F (1::0::G) h T) (B G .one false (t1 h.run::T)) := by
  apply exactE; cases h <;> rfl
theorem f_lc1_one_one (h : Small) (G : List Nat) (T : Tail) :
    Exec .lc1 7 (F (1::1::G) h T) (A1 G (u::t1 h.run::T)) := by
  apply exactE; cases h <;> rfl
theorem f_lc1_one_large (h : Small) (n : Nat) (G : List Nat) (T : Tail) :
    Exec .lc1 7 (F (1::(n+2)::G) h T) (A0 (n::G) .one (u::t1 h.run::T)) := by
  apply exactE; cases h <;> rfl
theorem f_lc1_one_empty (h : Small) (T : Tail) :
    Exec .lc1 7 (F [1] h T) (A0 [] .one (u::t1 h.run::T)) := by
  cases h <;> exact ⟨_,rfl,⟨rfl,leq_nil_zero,leq_refl _⟩⟩

inductive Phase where
  | a | b (h : Small) (extra : Bool) | f (h : Small)
  deriving DecidableEq, Repr

def Phase.cfg : Phase → List Nat → Tail → Z0
  | .a => A1
  | .b h extra => fun G T => B G h extra T
  | .f h => fun G T => F G h T

def Phase.level : Phase → Nat
  | .a => 0
  | _ => 1

def span : List Nat → Nat
  | [] => 0
  | g::G => g+1+span G

inductive ScanEnd where
  | exit (G : List Nat) (a : First) (T : Tail)
  | halt (G : List Nat) (h : Small) (T : Tail)
  deriving Repr

def ScanEnd.cfg : ScanEnd → Z0
  | .exit G a T => A0 G a T
  | .halt G h T => F (0::G) h T

structure ScanResult where
  cost : Nat
  stop : ScanEnd
  deriving Repr

def bump (n : Nat) (s : ScanResult) : ScanResult := ⟨n+s.cost,s.stop⟩

/-- The extra B phase handles 0LE's three-zero defect. The F0=0LE
    normalization consumes physical span even when it preserves gap count. -/
def scan (v : Variant) : Phase → List Nat → Tail → ScanResult
  | .a, [], T => ⟨4,.exit [] .one (u::u::T)⟩
  | .a, 0::G,T => ⟨3,.exit G .two T⟩
  | .a, 1::G,T => bump 3 (scan v (.f .one) G (u::T))
  | .a, 2::G,T => bump 4 (scan v (.b .one false) G (u::T))
  | .a, 3::G,T => bump 4 (scan v .a G (u::u::T))
  | .a, (n+4)::G,T => ⟨4,.exit (n::G) .one (u::u::T)⟩
  | .b h extra, [],T => ⟨4,.exit [] .one (bt h extra T)⟩
  | .b h extra, [0],T => ⟨5,.exit [] .one (bm h extra T)⟩
  | .b h extra, 0::0::G,T => bump 5 (scan v .a G (bm h extra T))
  | .b h extra, 0::(n+1)::G,T => ⟨5,.exit (n::G) .one (bm h extra T)⟩
  | .b h extra, 1::G,T => bump 4 (scan v (.b .one false) G (bh h extra::T))
  | .b h extra, 2::G,T => bump 4 (scan v .a G (bt h extra T))
  | .b h extra, (n+3)::G,T => ⟨4,.exit (n::G) .one (bt h extra T)⟩
  | .f h, 0::G,T => ⟨0,.halt G h T⟩
  | .f h, [],T => match v with
    | .lc1 => ⟨4,.exit [] .one (t1 .two::t1 h.run::T)⟩
    | .lc0 => ⟨4,.exit [] .one (u::t2 h.run::T)⟩
    | .le0 => bump 8 (scan v .a [] (t1 h.inc::T))
  | .f h, 1::G,T => match v with
    | .lc1 => match G with
      | [] => ⟨7,.exit [] .one (u::t1 h.run::T)⟩
      | 0::H => bump 7 (scan v (.b .one false) H (t1 h.run::T))
      | 1::H => bump 7 (scan v .a H (u::t1 h.run::T))
      | (n+2)::H => ⟨7,.exit (n::H) .one (u::t1 h.run::T)⟩
    | .lc0 => ⟨3,.exit G .one (t1 h.run::T)⟩
    | .le0 => bump 2 (scan v (.b h true) G T)
  | .f h, 2::G,T => match v with
    | .lc1 => bump 3 (scan v (.f .two) G (t1 h.run::T))
    | .lc0 => bump 3 (scan v (.f .one) G (t2 h.run::T))
    | .le0 => bump 2 (scan v .a G (t2 h.run::T))
  | .f h, 3::G,T => match v with
    | .lc1 => bump 4 (scan v (.b .two false) G (t1 h.run::T))
    | .lc0 => bump 4 (scan v (.b .one false) G (t2 h.run::T))
    | .le0 => bump 8 (scan v .a (0::G) (t1 h.inc::T))
  | .f h, 4::G,T => match v with
    | .lc1 => bump 4 (scan v .a G (t1 .two::t1 h.run::T))
    | .lc0 => bump 4 (scan v .a G (u::t2 h.run::T))
    | .le0 => bump 8 (scan v .a (1::G) (t1 h.inc::T))
  | .f h, (n+5)::G,T => match v with
    | .lc1 => ⟨4,.exit (n::G) .one (t1 .two::t1 h.run::T)⟩
    | .lc0 => ⟨4,.exit (n::G) .one (u::t2 h.run::T)⟩
    | .le0 => bump 8 (scan v .a ((n+2)::G) (t1 h.inc::T))
termination_by p G _ => 2 * span G + p.level
decreasing_by all_goals (simp [span,Phase.level] <;> omega)

set_option maxHeartbeats 2000000 in
theorem scan_sound (v : Variant) (p : Phase) (G : List Nat) (T : Tail) :
    Exec v (scan v p G T).cost (p.cfg G T) (scan v p G T).stop.cfg := by
  fun_induction scan v p G T
  all_goals simp only [ScanEnd.cfg,Phase.cfg,bump] at *
  all_goals try subst v
  case case1 => exact a_empty _ _
  case case2 => exact a_zero _ _ _
  case case3 => exact joinE (a_one _ _ _) (by assumption)
  case case4 => exact joinE (a_two _ _ _) (by assumption)
  case case5 => exact joinE (a_three _ _ _) (by assumption)
  case case6 => exact a_large _ _ _ _
  case case7 => exact b_empty _ _ _ _
  case case8 => exact b_zero_empty _ _ _ _
  case case9 => exact joinE (b_zero_zero _ _ _ _ _) (by assumption)
  case case10 => exact b_zero_pos _ _ _ _ _ _
  case case11 => exact joinE (b_one _ _ _ _ _) (by assumption)
  case case12 => exact joinE (b_two _ _ _ _ _) (by assumption)
  case case13 => exact b_large _ _ _ _ _ _
  case case14 => exact reflE _ _
  case case15 => exact f_lc1_empty _ _
  case case16 => exact f_lc0_empty _ _
  case case17 => exact joinE (f_le0_empty _ _) (by assumption)
  case case18 => exact f_lc1_one_empty _ _
  case case19 => exact joinE (f_lc1_one_zero _ _ _) (by assumption)
  case case20 => exact joinE (f_lc1_one_one _ _ _) (by assumption)
  case case21 => exact f_lc1_one_large _ _ _ _
  case case22 => exact f_lc0_one _ _ _
  case case23 => exact joinE (f_le0_one _ _ _) (by assumption)
  case case24 => exact joinE (f_lc1_two _ _ _) (by assumption)
  case case25 => exact joinE (f_lc0_two _ _ _) (by assumption)
  case case26 => exact joinE (f_le0_two _ _ _) (by assumption)
  case case27 => exact joinE (f_lc1_three _ _ _) (by assumption)
  case case28 => exact joinE (f_lc0_three _ _ _) (by assumption)
  case case29 => exact joinE (f_le0_large _ _ _ _) (by assumption)
  case case30 => exact joinE (f_lc1_four _ _ _) (by assumption)
  case case31 => exact joinE (f_lc0_four _ _ _) (by assumption)
  case case32 => exact joinE (f_le0_large _ _ _ _) (by assumption)
  case case33 => exact f_lc1_large _ _ _ _
  case case34 => exact f_lc0_large _ _ _ _
  case case35 => exact joinE (f_le0_large _ _ _ _) (by assumption)

def decValid (a : First) (T : Tail) : Prop :=
  match a,T with
  | .one,(.two,_)::_ => False
  | _,_ => True

def ScanEnd.valid : ScanEnd → Prop
  | .exit _ a T => decValid a T
  | .halt .. => True

theorem scan_valid (v : Variant) (p : Phase) (G : List Nat) (T : Tail) :
    (scan v p G T).stop.valid := by
  fun_induction scan v p G T
  all_goals try subst v
  all_goals simp only [ScanEnd.valid,bump] at *
  all_goals first | assumption | trivial | (simp [decValid,u,t1,t2,bt,bm])
  case case8 => rename_i h extra T; cases extra <;> trivial
  case case10 => rename_i h extra n G T; cases extra <;> trivial

end BB6Coverage.Agent46GapExt
