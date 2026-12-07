import SweepPumping
namespace BB6.Agent32PackedQuery
open BB6Coverage BB6Coverage.Agent31Pump

def push (b : Bool) (x : Nat) : Nat := 2*x + (if b then 1 else 0)
def encode : List Bool → Nat
  | [] => 1
  | b::w => push b (encode w)
def top (x : Nat) : Bool := x != 1 && x%2 == 1
def pop (x : Nat) : Nat := if x=1 then 1 else x/2

theorem encode_pos (w : List Bool) : 0 < encode w := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp [encode,push] <;> omega
theorem push_ne_one (b : Bool) {x : Nat} (h : 0 < x) : push b x ≠ 1 := by
  cases b <;> simp [push] <;> omega
theorem top_encode (w : List Bool) : top (encode w) = w.headD false := by
  cases w with
  | nil => rfl
  | cons b w =>
    have h := push_ne_one b (encode_pos w)
    cases b <;> simp [encode,top,push] at h ⊢ <;> omega
theorem pop_encode (w : List Bool) : pop (encode w) = encode w.tail := by
  cases w with
  | nil => rfl
  | cons b w =>
    have h := push_ne_one b (encode_pos w)
    simp only [encode,pop,h,ite_false,List.tail_cons]
    cases b <;> simp [push] <;> omega
theorem encode_ne_one (b : Bool) (w : List Bool) : encode (b::w) ≠ 1 :=
  push_ne_one b (encode_pos w)
theorem encode_inj {a b : List Bool} (h : encode a = encode b) : a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b w => exact False.elim (encode_ne_one b w h.symm)
  | cons a w ih =>
    cases b with
    | nil => exact False.elim (encode_ne_one a w h)
    | cons b v =>
      have hh := congrArg top h
      rw [top_encode,top_encode] at hh
      have ht := congrArg pop h
      rw [pop_encode,pop_encode] at ht
      simp only [List.headD_cons] at hh
      simp only [List.tail_cons] at ht
      rw [hh, ih ht]

structure PZ where
  q : Fin 6
  l : Nat
  r : Nat
  deriving DecidableEq, Repr
def pack (z : Z0) : PZ := ⟨z.q,encode z.l,encode z.r⟩
def pmove (mv : Move) (z : PZ) : PZ :=
  if mv.right then
    ⟨mv.next,push (top z.r) (push mv.write (pop z.l)),pop z.r⟩
  else ⟨mv.next,pop z.l,push mv.write z.r⟩
def pstep (p : PartialMachine) (z : PZ) : Option PZ :=
  ((p (z.q,top z.l)).bind id).map (fun mv => pmove mv z)
def prun (p : PartialMachine) : Nat → PZ → Option PZ
  | 0,z => some z
  | n+1,z => (pstep p z).bind (prun p n)
theorem pmove_pack (mv : Move) (z : Z0) : pmove mv (pack z) = pack (move0 mv z) := by
  cases h : mv.right <;> simp [pmove,pack,move0,h,top_encode,pop_encode,encode]
theorem pstep_pack (p : PartialMachine) (z : Z0) :
    pstep p (pack z) = (step0 p z).map pack := by
  simp only [pstep,pack,top_encode,step0]
  cases h : (p (z.q,z.l.headD false)).bind id with
  | none => rfl
  | some mv => exact congrArg some (pmove_pack mv z)
theorem prun_pack (p : PartialMachine) (n : Nat) (z : Z0) :
    prun p n (pack z) = (run0 p n z).map pack := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [prun,pstep_pack,run0]
    cases h : step0 p z with
    | none => rfl
    | some z' => exact ih z'
theorem pack_inj {x y : Z0} (h : pack x = pack y) : x=y := by
  have hq := congrArg PZ.q h
  have hl := congrArg PZ.l h
  have hr := congrArg PZ.r h
  cases x
  cases y
  simp only [pack] at hq hl hr
  congr 1 <;> first | exact hq | exact encode_inj hl | exact encode_inj hr
theorem unpackage {p : PartialMachine} {n : Nat} {a b : Z0}
    (h : prun p n (pack a) = some (pack b)) : run0 p n a = some b := by
  rw [prun_pack] at h
  cases hr : run0 p n a with
  | none => simp [hr] at h
  | some c =>
    rw [hr] at h
    have hc : pack c = pack b := Option.some.inj h
    rw [pack_inj hc]
theorem prun_add (p : PartialMachine) (n k : Nat) (z : PZ) :
    prun p (n+k) z = (prun p n z).bind (prun p k) := by
  induction n generalizing z with
  | zero => simp [prun]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [prun]
    cases pstep p z with
    | none => rfl
    | some t => exact ih t
theorem pjoin {p : PartialMachine} {n k : Nat} {a b c : PZ}
    (h : prun p n a = some b) (g : prun p k b = some c) :
    prun p (n+k) a = some c := by rw [prun_add,h]; exact g
#print axioms unpackage

theorem top_push (b : Bool) {x : Nat} (h : 0 < x) : top (push b x) = b := by
  have hn := push_ne_one b h
  cases b <;> simp [top,push] at hn ⊢ <;> omega
theorem pop_push (b : Bool) {x : Nat} (h : 0 < x) : pop (push b x) = x := by
  have hn := push_ne_one b h
  simp only [pop,hn,ite_false]
  cases b <;> simp [push] <;> omega

def pre : List Bool → Nat → Nat
  | [], x => x
  | b::w, x => push b (pre w x)
theorem pre_pos (w : List Bool) {x : Nat} (h : 0 < x) : 0 < pre w x := by
  induction w with
  | nil => exact h
  | cons b w ih => cases b <;> simp [pre,push] <;> omega

def rpt (w : List Bool) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => pre w (rpt w n x)
theorem rpt_pos (w : List Bool) (n : Nat) {x : Nat} (h : 0<x) : 0<rpt w n x := by
  induction n with
  | zero => exact h
  | succ n ih => exact pre_pos w ih
theorem rpt_snoc (w : List Bool) (n x : Nat) :
    rpt w n (pre w x) = pre w (rpt w n x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rpt,ih]

theorem psweepL (p : PartialMachine) (q : Fin 6) (lp rp I O : List Bool) (k : Nat)
    (one : ∀ L R, 0<L → 0<R →
      prun p k ⟨q,pre lp (pre I L),pre rp R⟩ =
        some ⟨q,pre lp L,pre rp (pre O R)⟩)
    (n L R : Nat) (hl : 0<L) (hr : 0<R) :
    prun p (k*n) ⟨q,pre lp (rpt I n L),pre rp R⟩ =
      some ⟨q,pre lp L,pre rp (rpt O n R)⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := one (rpt I n L) R (rpt_pos I n hl) hr
    have h2 := ih (pre O R) (pre_pos O hr)
    have h := pjoin h1 h2
    rw [Nat.mul_succ,Nat.add_comm (k*n) k]
    simpa only [rpt,rpt_snoc] using h

theorem psweepR (p : PartialMachine) (q : Fin 6) (lp rp I O : List Bool) (k : Nat)
    (one : ∀ L R, 0<L → 0<R →
      prun p k ⟨q,pre lp L,pre rp (pre I R)⟩ =
        some ⟨q,pre lp (pre O L),pre rp R⟩)
    (n L R : Nat) (hl : 0<L) (hr : 0<R) :
    prun p (k*n) ⟨q,pre lp L,pre rp (rpt I n R)⟩ =
      some ⟨q,pre lp (rpt O n L),pre rp R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := one L (rpt I n R) hl (rpt_pos I n hr)
    have h2 := ih (pre O L) (pre_pos O hl)
    have h := pjoin h1 h2
    rw [Nat.mul_succ,Nat.add_comm (k*n) k]
    simpa only [rpt,rpt_snoc] using h
#print axioms psweepL
#print axioms psweepR

def ones (n x : Nat) : Nat := 2^n*(x+1)-1
theorem rpt_ones (n x : Nat) : rpt [true] n x = ones n x := by
  have hh : rpt [true] n x + 1 = 2^n*(x+1) := by
    induction n with
    | zero => simp [rpt]
    | succ n ih =>
      rw [rpt,Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc,←ih]
      simp [pre,push]
      omega
  unfold ones
  omega

def triples (d n x : Nat) : Nat := (8^n*(7*x+d)-d)/7
theorem rpt_triples (w : List Bool) (d : Nat)
    (h : ∀ x, pre w x = 8*x+d) (n x : Nat) :
    rpt w n x = triples d n x := by
  have hh : 7*rpt w n x + d = 8^n*(7*x+d) := by
    induction n with
    | zero => simp [rpt]
    | succ n ih =>
      rw [rpt,h,Nat.pow_succ,Nat.mul_comm (8^n) 8,Nat.mul_assoc,←ih]
      omega
  unfold triples
  omega

theorem rpt111 (n x : Nat) : rpt [true,true,true] n x = triples 7 n x :=
  rpt_triples _ _ (by intro x; simp [pre,push]; omega) n x
theorem rpt101 (n x : Nat) : rpt [true,false,true] n x = triples 5 n x :=
  rpt_triples _ _ (by intro x; simp [pre,push]; omega) n x
theorem rpt011 (n x : Nat) : rpt [false,true,true] n x = triples 6 n x :=
  rpt_triples _ _ (by intro x; simp [pre,push]; omega) n x

theorem onesL (p : PartialMachine) (q : Fin 6)
    (one : ∀ L R, 0<L → 0<R →
      prun p 1 ⟨q,pre [] (pre [true] L),pre [] R⟩ =
        some ⟨q,pre [] L,pre [] (pre [true] R)⟩)
    (n L R : Nat) (hl : 0<L) (hr : 0<R) :
    prun p n ⟨q,ones n L,R⟩ = some ⟨q,L,ones n R⟩ := by
  simpa only [Nat.one_mul,pre,rpt_ones] using psweepL p q [] [] [true] [true] 1 one n L R hl hr

theorem onesR (p : PartialMachine) (q : Fin 6)
    (one : ∀ L R, 0<L → 0<R →
      prun p 1 ⟨q,pre [true] L,pre [] (pre [true] R)⟩ =
        some ⟨q,pre [true] (pre [true] L),pre [] R⟩)
    (n L R : Nat) (hl : 0<L) (hr : 0<R) :
    prun p n ⟨q,push true L,ones n R⟩ = some ⟨q,push true (ones n L),R⟩ := by
  simpa only [Nat.one_mul,pre,rpt_ones] using psweepR p q [true] [] [true] [true] 1 one n L R hl hr

theorem tripleR101 (p : PartialMachine) (q : Fin 6)
    (one : ∀ L R, 0<L → 0<R →
      prun p 3 ⟨q,pre [true] L,pre [] (pre [true,true,true] R)⟩ =
        some ⟨q,pre [true] (pre [true,false,true] L),pre [] R⟩)
    (n L R : Nat) (hl : 0<L) (hr : 0<R) :
    prun p (3*n) ⟨q,push true L,triples 7 n R⟩ = some ⟨q,push true (triples 5 n L),R⟩ := by
  simpa only [pre,rpt111,rpt101] using psweepR p q [true] [] [true,true,true] [true,false,true] 3 one n L R hl hr

theorem tripleR011 (p : PartialMachine) (q : Fin 6)
    (one : ∀ L R, 0<L → 0<R →
      prun p 3 ⟨q,pre [true] L,pre [] (pre [true,true,true] R)⟩ =
        some ⟨q,pre [true] (pre [false,true,true] L),pre [] R⟩)
    (n L R : Nat) (hl : 0<L) (hr : 0<R) :
    prun p (3*n) ⟨q,push true L,triples 7 n R⟩ = some ⟨q,push true (triples 6 n L),R⟩ := by
  simpa only [pre,rpt111,rpt011] using psweepR p q [true] [] [true,true,true] [false,true,true] 3 one n L R hl hr
#print axioms onesL
#print axioms onesR
#print axioms tripleR101
#print axioms tripleR011
end BB6.Agent32PackedQuery
