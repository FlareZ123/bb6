import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6Coverage.Agent46Gap
open BB6Coverage Agent31Pump

/-- Literal standard alternating-gap machine, with F0 chosen from the six
    defect-free variants.  The F1 transition is genuinely halting. -/
inductive Variant where
  | ra0 | ra1 | re0 | lb1 | rb0 | la1
  deriving DecidableEq, Repr

def fmove : Variant → Move
  | .ra0 => ⟨false,true,0⟩
  | .ra1 => ⟨true,true,0⟩
  | .re0 => ⟨false,true,4⟩
  | .lb1 => ⟨true,false,1⟩
  | .rb0 => ⟨false,true,1⟩
  | .la1 => ⟨true,false,0⟩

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

/-- Extensional equality of zero-padded tape halves. -/
def LEq (a b : List Bool) : Prop :=
  ∀ n : Nat, a.getD n false = b.getD n false

theorem leq_refl (a : List Bool) : LEq a a := fun _ => rfl
theorem leq_symm {a b : List Bool} (h : LEq a b) : LEq b a :=
  fun n => (h n).symm
theorem leq_trans {a b c : List Bool} (h : LEq a b) (g : LEq b c) : LEq a c :=
  fun n => (h n).trans (g n)
theorem leq_cons {a b : List Bool} (x : Bool) (h : LEq a b) :
    LEq (x::a) (x::b) := by
  intro n
  cases n with
  | zero => rfl
  | succ n => exact h n
theorem leq_head {a b : List Bool} (h : LEq a b) :
    a.headD false = b.headD false := by
  cases a <;> cases b <;> exact h 0
theorem leq_tail {a b : List Bool} (h : LEq a b) : LEq a.tail b.tail := by
  intro n
  cases a <;> cases b <;> exact h (n+1)
theorem leq_nil_zero : LEq [] [false] := by
  intro n
  cases n <;> rfl
theorem leq_append {a b : List Bool} (pre : List Bool) (h : LEq a b) :
    LEq (pre++a) (pre++b) := by
  induction pre with
  | nil => exact h
  | cons x pre ih => exact leq_cons x ih

def ZEq (a b : Z0) : Prop := a.q=b.q ∧ LEq a.l b.l ∧ LEq a.r b.r
theorem zeq_refl (a : Z0) : ZEq a a := ⟨rfl,leq_refl _,leq_refl _⟩
theorem zeq_symm {a b : Z0} (h : ZEq a b) : ZEq b a :=
  ⟨h.1.symm,leq_symm h.2.1,leq_symm h.2.2⟩
theorem zeq_trans {a b c : Z0} (h : ZEq a b) (g : ZEq b c) : ZEq a c :=
  ⟨h.1.trans g.1,leq_trans h.2.1 g.2.1,leq_trans h.2.2 g.2.2⟩

theorem move_congr (mv : Move) {a b : Z0} (h : ZEq a b) :
    ZEq (move0 mv a) (move0 mv b) := by
  rcases h with ⟨hq,hl,hr⟩
  cases hm : mv.right
  · simp only [move0,hm,Bool.false_eq_true,ite_false,ZEq]
    exact ⟨True.intro,leq_tail hl,leq_cons _ hr⟩
  · simp only [move0,hm,ite_true,ZEq]
    rw [leq_head hr]
    exact ⟨True.intro,leq_cons _ (leq_cons _ (leq_tail hl)),leq_tail hr⟩

theorem step_congr (p : PartialMachine) {a b c : Z0}
    (h : ZEq a b) (ha : step0 p a = some c) :
    ∃ d, step0 p b = some d ∧ ZEq c d := by
  have hh : (a.q,a.l.headD false)=(b.q,b.l.headD false) :=
    Prod.ext h.1 (leq_head h.2.1)
  unfold step0 at ha ⊢
  rw [hh] at ha
  cases hp : (p (b.q,b.l.headD false)).bind id with
  | none => rw [hp] at ha; contradiction
  | some mv =>
    rw [hp] at ha
    have he : move0 mv a = c := Option.some.inj ha
    exact ⟨move0 mv b,rfl,he ▸ move_congr mv h⟩

theorem run_congr (p : PartialMachine) (n : Nat) {a b c : Z0}
    (h : ZEq a b) (ha : run0 p n a = some c) :
    ∃ d, run0 p n b = some d ∧ ZEq c d := by
  induction n generalizing a b c with
  | zero =>
    simp [run0] at ha
    exact ⟨b,rfl,ha ▸ h⟩
  | succ n ih =>
    cases hs : step0 p a with
    | none => simp [run0,hs] at ha
    | some e =>
      obtain ⟨f,hf,he⟩ := step_congr p h hs
      rw [run0,hs] at ha
      change run0 p n e = some c at ha
      obtain ⟨d,hd,hcd⟩ := ih he ha
      exact ⟨d,by rw [run0,hf]; exact hd,hcd⟩

def Exec (v : Variant) (n : Nat) (a b : Z0) : Prop :=
  ∃ z, run0 (table v) n a = some z ∧ ZEq z b

theorem exact_exec {v n a b} (h : run0 (table v) n a = some b) :
    Exec v n a b := ⟨b,h,zeq_refl b⟩
theorem exec_refl (v : Variant) (a : Z0) : Exec v 0 a a := exact_exec rfl
theorem exec_join {v n k a b c}
    (h : Exec v n a b) (g : Exec v k b c) : Exec v (n+k) a c := by
  obtain ⟨z,hz,hzb⟩ := h
  obtain ⟨t,ht,htc⟩ := g
  obtain ⟨u,hu,htu⟩ := run_congr (table v) k (zeq_symm hzb) ht
  exact ⟨u,join0 hz hu,zeq_trans (zeq_symm htu) htc⟩

theorem exec_frame {v n a b c d} (ha : ZEq a b) (hb : ZEq c d)
    (h : Exec v n a c) : Exec v n b d := by
  obtain ⟨z,hz,hzc⟩ := h
  obtain ⟨t,ht,hzt⟩ := run_congr (table v) n ha hz
  exact ⟨t,ht,zeq_trans (zeq_symm hzt) (zeq_trans hzc hb)⟩

def gap (n : Nat) : List Bool := List.replicate n false ++ [true]
def gaps : List Nat → List Bool
  | [] => []
  | g::G => gap g ++ gaps G
def sepRuns : List Nat → List Bool
  | [] => []
  | a::T => false :: (List.replicate a true ++ sepRuns T)
def runs : List Nat → List Bool
  | [] => []
  | a::T => List.replicate a true ++ sepRuns T
def A1 (G R : List Nat) : Z0 :=
  ⟨0,true::gaps G,(runs R).tail⟩
def A0 (G R : List Nat) : Z0 :=
  ⟨0,false::gaps G,runs R⟩
def C (G : List Nat) : Z0 := A1 G [2,1]


theorem root (v : Variant) : run0 (table v) 32 ⟨0,[],[]⟩ = some (C [2,0,2]) := by
  cases v <;> rfl

theorem leq_zeros (n : Nat) : LEq [] (List.replicate n false) := by
  induction n with
  | zero => exact leq_refl []
  | succ n ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ih i

def B (G T : List Nat) : Z0 := ⟨1,gaps G,false::false::true::sepRuns T⟩
def F (G T : List Nat) : Z0 := ⟨5,gaps G,false::true::false::true::sepRuns T⟩

theorem a1_zero (v : Variant) (G T : List Nat) :
    Exec v 3 (A1 (0::G) (2::T)) (A0 G (2::T)) := by
  apply exact_exec
  cases v <;> rfl

theorem a1_three (v : Variant) (G T : List Nat) :
    Exec v 4 (A1 (3::G) (2::T)) (A1 G (2::1::1::T)) := by
  apply exact_exec
  cases v <;> rfl

theorem a1_large (v : Variant) (n : Nat) (G T : List Nat) :
    Exec v 4 (A1 ((n+4)::G) (2::T)) (A0 (n::G) (1::1::1::T)) := by
  apply exact_exec
  cases v <;> rfl

theorem a1_empty (v : Variant) (T : List Nat) :
    Exec v 4 (A1 [] (2::T)) (A0 [] (1::1::1::T)) := by
  cases v <;> exact ⟨_,rfl,⟨rfl,leq_nil_zero,leq_refl _⟩⟩

theorem a1_two (v : Variant) (G T : List Nat) :
    Exec v 4 (A1 (2::G) (2::T)) (B G (1::T)) := by
  apply exact_exec
  cases v <;> rfl

theorem a1_one (v : Variant) (G T : List Nat) :
    Exec v 3 (A1 (1::G) (2::T)) (F G T) := by
  apply exact_exec
  cases v <;> rfl

theorem b_one (v : Variant) (G T : List Nat) :
    Exec v 4 (B (1::G) T) (B G (1::T)) := by
  apply exact_exec
  cases v <;> rfl

theorem b_zero_zero (v : Variant) (G T : List Nat) :
    Exec v 5 (B (0::0::G) T) (A1 G (2::2::T)) := by
  apply exact_exec
  cases v <;> rfl

theorem b_zero_pos (v : Variant) (n : Nat) (G T : List Nat) :
    Exec v 5 (B (0::(n+1)::G) T) (A0 (n::G) (1::2::T)) := by
  apply exact_exec
  cases v <;> rfl

theorem b_zero_empty (v : Variant) (T : List Nat) :
    Exec v 5 (B [0] T) (A0 [] (1::2::T)) := by
  cases v <;> exact ⟨_,rfl,⟨rfl,leq_nil_zero,leq_refl _⟩⟩

theorem b_two (v : Variant) (G T : List Nat) :
    Exec v 4 (B (2::G) T) (A1 G (2::1::1::T)) := by
  apply exact_exec
  cases v <;> rfl

theorem b_large (v : Variant) (n : Nat) (G T : List Nat) :
    Exec v 4 (B ((n+3)::G) T) (A0 (n::G) (1::1::1::T)) := by
  apply exact_exec
  cases v <;> rfl

theorem b_empty (v : Variant) (T : List Nat) :
    Exec v 4 (B [] T) (A0 [] (1::1::1::T)) := by
  cases v <;> exact ⟨_,rfl,⟨rfl,leq_nil_zero,leq_refl _⟩⟩

theorem f_halt (v : Variant) (G T : List Nat) :
    step0 (table v) (F (0::G) T) = none := by
  cases v <;> rfl

theorem f_ra0 (n : Nat) (G T : List Nat) :
    Exec .ra0 1 (F ((n+1)::G) T) (A0 ((n+1)::G) (1::1::T)) := by
  apply exact_exec
  rfl

theorem f_ra1 (n : Nat) (G T : List Nat) :
    Exec .ra1 1 (F ((n+1)::G) T) (A0 (0::n::G) (1::1::T)) := by
  apply exact_exec
  rfl

theorem f_re0 (n : Nat) (G T : List Nat) :
    Exec .re0 2 (F ((n+1)::G) T) (A0 (n::G) (2::1::T)) := by
  apply exact_exec
  rfl

theorem f_rb0 (n : Nat) (G T : List Nat) :
    Exec .rb0 4 (F ((n+1)::G) T) (A0 ((n+2)::G) (2::T)) := by
  apply exact_exec
  rfl

theorem f_lb1_large (n : Nat) (G T : List Nat) :
    Exec .lb1 4 (F ((n+2)::G) T) (A0 ((n+1)::G) (2::1::T)) := by
  apply exact_exec
  rfl

theorem f_lb1_one (n : Nat) (G T : List Nat) :
    Exec .lb1 6 (F (1::n::G) T) (A0 ((n+3)::G) (2::T)) := by
  apply exact_exec
  rfl

theorem f_la1_one (G T : List Nat) :
    Exec .la1 1 (F (1::G) T) (A1 G (2::1::1::T)) := by
  apply exact_exec
  rfl

theorem f_la1_large (n : Nat) (G T : List Nat) :
    Exec .la1 1 (F ((n+2)::G) T) (A0 (n::G) (1::1::1::T)) := by
  apply exact_exec
  rfl


theorem f_ra0_empty (T : List Nat) :
    Exec .ra0 1 (F [] T) (A0 [] (1::1::T)) := by
  exact ⟨_,rfl,⟨rfl,leq_trans (leq_symm (leq_zeros 2)) leq_nil_zero,leq_refl _⟩⟩

theorem f_ra1_empty (T : List Nat) :
    Exec .ra1 1 (F [] T) (A0 [0] (1::1::T)) := by
  apply exact_exec
  rfl

theorem f_re0_empty (T : List Nat) :
    Exec .re0 2 (F [] T) (A0 [] (2::1::T)) := by
  apply exact_exec
  rfl

theorem f_rb0_empty (T : List Nat) :
    Exec .rb0 4 (F [] T) (A0 [] (2::T)) := by
  exact ⟨_,rfl,⟨rfl,leq_trans (leq_symm (leq_zeros 3)) leq_nil_zero,leq_refl _⟩⟩

theorem f_lb1_empty (T : List Nat) :
    Exec .lb1 4 (F [] T) (A0 [] (2::1::T)) := by
  exact ⟨_,rfl,⟨rfl,leq_trans (leq_symm (leq_zeros 2)) leq_nil_zero,leq_refl _⟩⟩

theorem f_lb1_one_empty (T : List Nat) :
    Exec .lb1 6 (F [1] T) (A0 [] (2::T)) := by
  exact ⟨_,rfl,⟨rfl,leq_trans (leq_symm (leq_zeros 4)) leq_nil_zero,leq_refl _⟩⟩

theorem f_la1_empty (T : List Nat) :
    Exec .la1 1 (F [] T) (A0 [] (1::1::1::T)) := by
  exact ⟨_,rfl,⟨rfl,leq_nil_zero,leq_refl _⟩⟩

inductive First where
  | one | two | three
  deriving DecidableEq, Repr
def First.val : First → Nat
  | .one => 1
  | .two => 2
  | .three => 3
def tailNat (T : List Bool) : List Nat := T.map fun b => if b then 2 else 1
def S0 (G : List Nat) (a : First) (T : List Bool) : Z0 :=
  A0 G (a.val::tailNat T)
def S1 (G : List Nat) (T : List Bool) : Z0 := A1 G (2::tailNat T)
def SB (G : List Nat) (T : List Bool) : Z0 := B G (tailNat T)
def SF (G : List Nat) (T : List Bool) : Z0 := F G (tailNat T)

inductive Phase where
  | a | b | f
  deriving DecidableEq, Repr
def Phase.cfg : Phase → List Nat → List Bool → Z0
  | .a => S1
  | .b => SB
  | .f => SF

inductive ScanEnd where
  | exit (G : List Nat) (a : First) (T : List Bool)
  | halt (G : List Nat) (T : List Bool)
  deriving Repr
def ScanEnd.cfg : ScanEnd → Z0
  | .exit G a T => S0 G a T
  | .halt G T => SF (0::G) T

structure ScanResult where
  cost : Nat
  stop : ScanEnd
  deriving Repr
def bump (n : Nat) (s : ScanResult) : ScanResult := ⟨n+s.cost,s.stop⟩

/-- Counted left sweep.  Recursion consumes at least one natural gap. -/
def scan (v : Variant) : Phase → List Nat → List Bool → ScanResult
  | .a, [], T => ⟨4,.exit [] .one (false::false::T)⟩
  | .a, 0::G, T => ⟨3,.exit G .two T⟩
  | .a, 1::G, T => bump 3 (scan v .f G T)
  | .a, 2::G, T => bump 4 (scan v .b G (false::T))
  | .a, 3::G, T => bump 4 (scan v .a G (false::false::T))
  | .a, (n+4)::G,T => ⟨4,.exit (n::G) .one (false::false::T)⟩
  | .b, [],T => ⟨4,.exit [] .one (false::false::T)⟩
  | .b, [0],T => ⟨5,.exit [] .one (true::T)⟩
  | .b, 0::0::G,T => bump 5 (scan v .a G (true::T))
  | .b, 0::(n+1)::G,T => ⟨5,.exit (n::G) .one (true::T)⟩
  | .b, 1::G,T => bump 4 (scan v .b G (false::T))
  | .b, 2::G,T => bump 4 (scan v .a G (false::false::T))
  | .b, (n+3)::G,T => ⟨4,.exit (n::G) .one (false::false::T)⟩
  | .f, 0::G,T => ⟨0,.halt G T⟩
  | .f, [],T => match v with
    | .ra0 => ⟨1,.exit [] .one (false::T)⟩
    | .ra1 => ⟨1,.exit [0] .one (false::T)⟩
    | .re0 => ⟨2,.exit [] .two (false::T)⟩
    | .rb0 => ⟨4,.exit [] .two T⟩
    | .lb1 => ⟨4,.exit [] .two (false::T)⟩
    | .la1 => ⟨1,.exit [] .one (false::false::T)⟩
  | .f, (n+1)::G,T => match v with
    | .ra0 => ⟨1,.exit ((n+1)::G) .one (false::T)⟩
    | .ra1 => ⟨1,.exit (0::n::G) .one (false::T)⟩
    | .re0 => ⟨2,.exit (n::G) .two (false::T)⟩
    | .rb0 => ⟨4,.exit ((n+2)::G) .two T⟩
    | .lb1 => match n,G with
      | 0, [] => ⟨6,.exit [] .two T⟩
      | 0, g::H => ⟨6,.exit ((g+3)::H) .two T⟩
      | k+1, _ => ⟨4,.exit ((k+1)::G) .two (false::T)⟩
    | .la1 => match n with
      | 0 => bump 1 (scan v .a G (false::false::T))
      | k+1 => ⟨1,.exit (k::G) .one (false::false::T)⟩
termination_by _ G _ => G.length
decreasing_by all_goals (simp_wf <;> omega)

theorem scan_sound (v : Variant) (p : Phase) (G : List Nat) (T : List Bool) :
    Exec v (scan v p G T).cost (p.cfg G T) (scan v p G T).stop.cfg := by
  fun_induction scan v p G T
  all_goals simp only [ScanEnd.cfg,Phase.cfg,S0,S1,SB,SF,bump,tailNat,List.map_cons,First.val] at *
  all_goals try subst v
  all_goals first
    | exact a1_empty _ _
    | exact a1_zero _ _ _
    | exact a1_large _ _ _ _
    | exact b_empty _ _
    | exact b_zero_empty _ _
    | exact b_zero_pos _ _ _ _
    | exact b_large _ _ _ _
    | exact exec_refl _ _
    | exact f_ra0_empty _
    | exact f_ra1_empty _
    | exact f_re0_empty _
    | exact f_rb0_empty _
    | exact f_lb1_empty _
    | exact f_la1_empty _
    | exact f_ra0 _ _ _
    | exact f_ra1 _ _ _
    | exact f_re0 _ _ _
    | exact f_rb0 _ _ _
    | exact f_lb1_one_empty _
    | exact f_lb1_one _ _ _
    | exact f_lb1_large _ _ _
    | exact f_la1_large _ _ _
    | exact exec_join (a1_one _ _ _) (by assumption)
    | exact exec_join (a1_two _ _ _) (by assumption)
    | exact exec_join (a1_three _ _ _) (by assumption)
    | exact exec_join (b_zero_zero _ _ _) (by assumption)
    | exact exec_join (b_one _ _ _) (by assumption)
    | exact exec_join (b_two _ _ _) (by assumption)
    | exact exec_join (f_la1_one _ _) (by assumption)


theorem a0_finish (v : Variant) (G : List Nat) :
    Exec v 6 (S0 G .one []) (C G) := by
  apply exact_exec
  cases v <;> rfl

theorem a0_last_two (v : Variant) (G : List Nat) :
    Exec v 7 (S0 G .two []) (S0 (0::G) .one [false]) := by
  apply exact_exec
  cases v <;> rfl

theorem a0_last_three (v : Variant) (G : List Nat) :
    Exec v 8 (S0 G .three []) (S0 (1::G) .one [false]) := by
  apply exact_exec
  cases v <;> rfl

theorem a0_pair_one_end (v : Variant) (a : First) (G : List Nat) :
    Exec v (a.val+4) (S0 G a [false]) (S0 ((a.val+1)::G) .one []) := by
  apply exact_exec
  cases v <;> cases a <;> rfl

def afterFirst (b : Bool) : First := if b then .three else .two

theorem a0_pair_one_more (v : Variant) (a : First) (b : Bool)
    (G : List Nat) (T : List Bool) :
    Exec v (a.val+4) (S0 G a (false::b::T))
      (S0 ((a.val+1)::G) (afterFirst b) T) := by
  apply exact_exec
  cases v <;> cases a <;> cases b <;> rfl

theorem a0_pair_two (v : Variant) (a : First) (G : List Nat) (T : List Bool) :
    Exec v (a.val+8) (S0 G a (true::T)) (S0 ((a.val-1)::G) .one (false::T)) := by
  apply exact_exec
  cases v <;> cases a <;> rfl

theorem a0_one_end (v : Variant) (a : First) (G : List Nat) :
    Exec v (a.val+10) (S0 G a [false]) (C ((a.val+1)::G)) := by
  have h := exec_join (a0_pair_one_end v a G) (a0_finish v ((a.val+1)::G))
  simpa only [show a.val+4+6 = a.val+10 by omega] using h

theorem a0_two_end (v : Variant) (a : First) (G : List Nat) :
    Exec v (a.val+19) (S0 G a [true]) (C (2::(a.val-1)::G)) := by
  have h := exec_join (a0_pair_two v a G []) (a0_one_end v .one ((a.val-1)::G))
  simpa only [First.val,show a.val+8+(1+10) = a.val+19 by omega] using h

theorem a0_two_more (v : Variant) (a : First) (b : Bool) (G : List Nat) (T : List Bool) :
    Exec v (a.val+13) (S0 G a (true::b::T))
      (S0 (2::(a.val-1)::G) (afterFirst b) T) := by
  have h := exec_join (a0_pair_two v a G (b::T)) (a0_pair_one_more v .one b ((a.val-1)::G) T)
  simpa only [First.val,show a.val+8+(1+4) = a.val+13 by omega] using h

/-- Counted right sweep, with first run length in 1..3 and all later
    lengths in 1..2. The pair reductions remove two runs at a time. -/
def decode : First → List Nat → List Bool → Nat × List Nat
  | .one,G,[] => (6,G)
  | .two,G,[] => (18,2::0::G)
  | .three,G,[] => (19,2::1::G)
  | a,G,[false] => (a.val+10,(a.val+1)::G)
  | a,G,[true] => (a.val+19,2::(a.val-1)::G)
  | a,G,false::b::T =>
    let d := decode (afterFirst b) ((a.val+1)::G) T
    (a.val+4+d.1,d.2)
  | a,G,true::b::T =>
    let d := decode (afterFirst b) (2::(a.val-1)::G) T
    (a.val+13+d.1,d.2)
termination_by _ _ T => T.length

theorem decode_sound (v : Variant) (a : First) (G : List Nat) (T : List Bool) :
    Exec v (decode a G T).1 (S0 G a T) (C (decode a G T).2) := by
  fun_induction decode a G T
  case case1 => exact a0_finish _ _
  case case2 => exact exec_join (a0_last_two _ _) (a0_one_end _ .one _)
  case case3 => exact exec_join (a0_last_three _ _) (a0_one_end _ .one _)
  case case4 => exact a0_one_end _ _ _
  case case5 => exact a0_two_end _ _ _
  case case6 => exact exec_join (a0_pair_one_more _ _ _ _ _) (by assumption)
  case case7 => exact exec_join (a0_two_more _ _ _ _ _) (by assumption)

inductive ReturnResult where
  | halted (cost : Nat)
  | live (cost : Nat) (G : List Nat)
  deriving DecidableEq, Repr

def canonical (v : Variant) (G : List Nat) : ReturnResult :=
  let s := scan v .a G [false]
  match s.stop with
  | .halt _ _ => .halted s.cost
  | .exit H a T =>
    let d := decode a H T
    .live (s.cost+d.1) d.2

theorem canonical_live (v : Variant) (G H : List Nat) (n : Nat)
    (h : canonical v G = .live n H) : Exec v n (C G) (C H) := by
  unfold canonical at h
  have hs := scan_sound v .a G [false]
  change Exec v _ (C G) _ at hs
  generalize he : scan v .a G [false] = s at hs h
  cases s with
  | mk k stop =>
    cases stop with
    | halt G T => simp at h
    | exit J a T =>
      simp only [ScanEnd.cfg] at hs
      have hd := decode_sound v a J T
      have hr := exec_join hs hd
      simp only [ReturnResult.live.injEq] at h
      rcases h with ⟨hn,hH⟩
      rw [← hn,← hH]
      exact hr

theorem step_none_congr (p : PartialMachine) {a b : Z0}
    (h : ZEq a b) (ha : step0 p a = none) : step0 p b = none := by
  have hh : (a.q,a.l.headD false)=(b.q,b.l.headD false) :=
    Prod.ext h.1 (leq_head h.2.1)
  unfold step0 at ha ⊢
  rw [hh] at ha
  cases ht : (p (b.q,b.l.headD false)).bind id with
  | none => rfl
  | some mv => rw [ht] at ha; contradiction

theorem canonical_halt (v : Variant) (G : List Nat) (n : Nat)
    (h : canonical v G = .halted n) :
    (run0 (table v) n (C G)).isSome = true ∧
    run0 (table v) (n+1) (C G) = none := by
  unfold canonical at h
  have hs := scan_sound v .a G [false]
  change Exec v _ (C G) _ at hs
  generalize he : scan v .a G [false] = s at hs h
  cases s with
  | mk k stop =>
    cases stop with
    | exit J a T => simp at h
    | halt J T =>
      simp only [ReturnResult.halted.injEq] at h
      subst n
      simp only [ScanEnd.cfg,SF] at hs
      obtain ⟨z,hz,hze⟩ := hs
      have hh := step_none_congr (table v) (zeq_symm hze) (f_halt v J (tailNat T))
      constructor
      · rw [hz]; rfl
      · rw [run0_add,hz]
        change (run0 (table v) 1 z) = none
        rw [run0,hh]; rfl

#print axioms root
#print axioms scan_sound
#print axioms decode_sound
#print axioms canonical_live
#print axioms canonical_halt

end BB6Coverage.Agent46Gap
