import H215Compressed
namespace H215.Compressed
open Q

structure Cfg where
  q : Q
  b : Bool
  l : Word
  r : Word
deriving Repr, DecidableEq

def sem (c : Cfg) : Config := ⟨c.q,read c.l,cons c.b (read c.r)⟩
def wp := [false,true]
def wv := [true,false]
def wj := [true,true,true]
def wz := [true,false,true]
def wk := [false,true,false,true]
def ws := [true,true,false,true,true,false]
def wo := [true]
def wf := [false]
def wzz := [false,false]
def w11 := [true,true]
def wmark := [true,false,true,false,false,true]

def cp := push wp
def cv := push wv
def cj := push wj
def cz := push wz
def ck := push wk 1
def cs := push ws
def co := push wo
def cf := push wf 1
def czz := push wzz 1
def c11 := push w11 1
def cmark := push wmark 1

@[simp] theorem read_cp (n : Nat) (t : Word) : read (cp n t) = P n (read t) := read_push _ _ _
@[simp] theorem read_cv (n : Nat) (t : Word) : read (cv n t) = V n (read t) := read_push _ _ _
@[simp] theorem read_cj (n : Nat) (t : Word) : read (cj n t) = J n (read t) := read_push _ _ _
@[simp] theorem read_cz (n : Nat) (t : Word) : read (cz n t) = Z n (read t) := read_push _ _ _
@[simp] theorem read_ck (t : Word) : read (ck t) = K (read t) := read_push _ _ _
@[simp] theorem read_cs (n : Nat) (t : Word) : read (cs n t) = S n (read t) := read_push _ _ _
@[simp] theorem read_co (n : Nat) (t : Word) : read (co n t) = Ones n (read t) := read_push _ _ _
@[simp] theorem read_cf (t : Word) : read (cf t) = cons false (read t) := read_push _ _ _
@[simp] theorem read_czz (t : Word) : read (czz t) = ZZ (read t) := read_push _ _ _
@[simp] theorem read_c11 (t : Word) : read (c11 t) = pre [true,true] (read t) := read_push _ _ _
@[simp] theorem read_cmark (t : Word) : read (cmark t) = pre [true,false,true,false,false,true] (read t) := read_push _ _ _
@[simp] theorem read_nil : read [] = blank := rfl
@[simp] theorem read_co_one (t : Word) : read (co 1 t) = cons true (read t) := by rw [read_co]; rfl

inductive Op where
  | bDrain (k a j : Nat)
  | c0Drain (k j : Nat)
  | c1Drain (k a j : Nat)
  | d0Drain (k a j : Nat)
  | bSweep (k : Nat)
  | cSweep (k : Nat)
  | dSweep (k : Nat)
  | aSweep (j : Nat)
  | defect (k a j : Nat)
  | critical (m : Nat)
  | nested (i t r : Nat)
deriving Repr, DecidableEq

structure Spec where
  cost : Nat
  src : Cfg
  dst : Cfg

def innerC (i r : Nat) (w : Word) : Cfg :=
  ⟨A,false,c11 (cp (6*i+9) (cj i (co 1 []))),cv r w⟩
theorem innerC_sem (i r : Nat) (w : Word) : sem (innerC i r w) = inner i r (read w) := by
  simp only [innerC,sem,inner,A0,read_cv,read_c11,read_cp,read_cj,read_co_one,read_nil]

def spec (op : Op) (l r : Word) : Spec :=
  match op with
  | .bDrain k a j => ⟨(6*(k+a)+9)*j,
      ⟨B,true,cp k (cj j l),cv a (cf r)⟩,
      ⟨B,true,cp k l,cv a (cf (cz j r))⟩⟩
  | .c0Drain k j => ⟨(6*k+9)*j,
      ⟨C,false,cv k (cj j l),r⟩,⟨C,false,cv k l,cz j r⟩⟩
  | .c1Drain k a j => ⟨(6*(k+a)+9)*j,
      ⟨C,true,cv k (cj j l),cv (a+1) (cf r)⟩,
      ⟨C,true,cv k l,cv (a+1) (cf (cz j r))⟩⟩
  | .d0Drain k a j => ⟨(6*(k+a)+15)*j,
      ⟨D,false,cv k (cj j l),cp a (czz r)⟩,
      ⟨D,false,cv k l,cp a (czz (cz j r))⟩⟩
  | .bSweep k => ⟨2*k,⟨B,true,cp k l,r⟩,⟨B,true,l,cv k r⟩⟩
  | .cSweep k => ⟨4*k,⟨C,true,l,co 1 (cp k r)⟩,⟨C,true,cv k l,co 1 r⟩⟩
  | .dSweep k => ⟨2*k,⟨D,false,cv k l,r⟩,⟨D,false,l,cp k r⟩⟩
  | .aSweep j => ⟨14*j,⟨A,false,c11 l,cs j r⟩,⟨A,false,c11 (cp (3*j) l),r⟩⟩
  | .defect k a j => ⟨j*(6*(k+a)+6*j+15),
      ⟨B,true,cp (k+2*j) (czz l),cv a (cf r)⟩,
      ⟨B,true,cp k (czz (co j l)),cv a (cf (cz j r))⟩⟩
  | .critical m =>
      let t := (9*m+1)/2
      let z := (9*m+1)%2
      ⟨criticalPrefixCost m+innerTotal t,
        ⟨A,false,c11 (cp (9*m+3) (cj (2*m) (cmark []))),co 1 []⟩,
        innerC t z (ck (cz (2*m) []))⟩
  | .nested i t z =>
      ⟨innerTotal (i+t)-innerTotal i,innerC i (z+2*t) r,innerC (i+t) z r⟩

theorem pre_single (b : Bool) (t : Tape) : pre [b] t = cons b t := rfl
theorem p_zero (t : Tape) : P 0 t = t := rfl

attribute [local irreducible] run
theorem spec_sound (op : Op) (l r : Word) :
    run (spec op l r).cost (sem (spec op l r).src) = some (sem (spec op l r).dst) := by
  cases op with
  | bDrain k a j =>
    simpa only [spec,sem,read_cp,read_cj,read_cv,read_cf,read_cz,B1] using b_drain_general_iter k a j (read l) (read r)
  | c0Drain k j =>
    simpa only [spec,sem,read_cv,read_cj,read_cz,C0] using c0_drain_iter k j (read l) (read r)
  | c1Drain k a j =>
    simpa only [spec,sem,read_cv,read_cj,read_cf,read_cz,C1] using c1_drain_general_iter k a j (read l) (read r)
  | d0Drain k a j =>
    simpa only [spec,sem,read_cv,read_cj,read_cp,read_czz,read_cz,D0] using d0_drain_general_iter k a j (read l) (read r)
  | bSweep k =>
    simpa only [spec,sem,read_cp,read_cv,B1] using b_sweep k (read l) (read r)
  | cSweep k =>
    simpa only [spec,sem,read_co_one,read_cp,read_cv,C1,pre_single] using c_sweep k (read l) (read r)
  | dSweep k =>
    simpa only [spec,sem,read_cv,read_cp,D0] using d_sweep k (read l) (read r)
  | aSweep j =>
    simpa only [spec,sem,read_c11,read_cp,read_cs,A0,p_zero,Nat.zero_add] using a_sweep 0 j (read l) (read r)
  | defect k a j =>
    simpa only [spec,sem,read_cp,read_czz,read_co,read_cv,read_cf,read_cz,B1] using defect_general_iter k a j (read l) (read r)
  | critical m =>
    have h : 9*m+1 = (9*m+1)%2+2*((9*m+1)/2) := (Nat.mod_add_div _ _).symm
    simp only [spec,innerC_sem,read_ck,read_cz,read_nil]
    simpa only [sem,read_c11,read_cp,read_cj,read_cmark,read_co_one,read_nil,critical,A0] using critical_nested m ((9*m+1)/2) ((9*m+1)%2) h
  | nested i t z =>
    simpa only [spec,innerC_sem] using inner_iter_from i t z (read r)

def sameCfg (a b : Cfg) : Bool :=
    decide (a.q=b.q) && (a.b==b.b) && same a.l b.l && same a.r b.r
theorem sameCfg_sound {a b : Cfg} (h : sameCfg a b = true) : sem a = sem b := by
  simp only [sameCfg,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  unfold sem
  rw [h.1.1.1,h.1.1.2,same_sound h.1.2,same_sound h.2]

def applySpec (c : Cfg) (s : Spec) : Option (Nat × Cfg) :=
  if sameCfg c s.src then some (s.cost,s.dst) else none

theorem apply_sound {c : Cfg} {op : Op} {l r : Word} {n : Nat} {d : Cfg}
  (h : applySpec c (spec op l r) = some (n,d)) : run n (sem c) = some (sem d) := by
  unfold applySpec at h
  split at h
  · rename_i hsame
    have he := sameCfg_sound hsame
    have hpair := Option.some.inj h
    cases hpair
    rw [he]
    exact spec_sound op l r
  · contradiction

def right (c : Cfg) (q : Q) (w : Bool) : Cfg :=
  ⟨q,read c.r 0,push [w] 1 c.l,drop c.r 1⟩
def left (c : Cfg) (q : Q) (w : Bool) : Cfg :=
  ⟨q,read c.l 0,drop c.l 1,push [w] 1 c.r⟩

theorem sem_right (c : Cfg) (q : Q) (w : Bool) :
    sem (right c q w) = moveR q w (sem c).l (sem c).r := by
  unfold sem right moveR
  rw [read_push]
  change (⟨q,cons w (read c.l),cons (read c.r 0) (read (drop c.r 1))⟩ : Config) = ⟨q,cons w (read c.l),read c.r⟩
  congr 1
  funext i; cases i with
  | zero => rfl
  | succ i => exact read_drop c.r 1 i |>.trans (by congr 1; omega)

theorem sem_left (c : Cfg) (q : Q) (w : Bool) :
    sem (left c q w) = moveL q w (sem c).l (sem c).r := by
  unfold sem left moveL
  rw [read_push]
  have h : read (drop c.l 1) = tail (read c.l) := by
    funext i; rw [read_drop]; congr 1; omega
  rw [h]
  rfl

def raw (c : Cfg) : Option Cfg :=
  match c.q,c.b with
  | A,false => some (right c B true)
  | A,true => none
  | B,false => some (right c C true)
  | B,true => some (left c D false)
  | C,false => some (left c B false)
  | C,true => some (right c E false)
  | D,false => some (left c B true)
  | D,true => some (left c C true)
  | E,false => some (right c D true)
  | E,true => some (right c F true)
  | F,false => some (right c D true)
  | F,true => some (right c A true)

theorem raw_sound (c : Cfg) : (raw c).map sem = step (sem c) := by
  cases hq : c.q <;> cases hb : c.b <;>
    simp only [raw,hq,hb,Option.map,sem_right,sem_left] <;>
    simp only [sem,step,hq,hb,cons]

#print axioms spec_sound
#print axioms apply_sound
#print axioms raw_sound
end H215.Compressed
