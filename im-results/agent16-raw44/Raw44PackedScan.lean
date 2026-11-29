import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6Coverage.Agent35.PackedScan
open BB6Coverage Agent31Pump
abbrev Bits := List Bool

def cat : Bits → Nat → Nat
  | [], n => n
  | b::w, n => b.toNat + 2 * cat w n

def bits (w : Bits) : Nat := cat w 0

theorem cat_append (a b : Bits) (n : Nat) : cat (a++b) n = cat a (cat b n) := by
  induction a with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,cat,ih]

theorem cat_eq (w : Bits) (n : Nat) : cat w n = bits w + 2^w.length * n := by
  induction w with
  | nil => simp [cat,bits]
  | cons a as ih =>
    simp only [cat,bits,List.length_cons,Nat.pow_succ] at *
    rw [ih]
    simp only [Nat.mul_add,Nat.mul_assoc]
    rw [Nat.mul_left_comm 2 (2^as.length) n]
    omega

theorem bits_cons (b : Bool) (w : Bits) : bits (b::w) = b.toNat + 2 * bits w := rfl

theorem bits_head (w : Bits) : bits w % 2 = (w.headD false).toNat := by
  cases w with
  | nil => rfl
  | cons b bs => cases b <;> simp [bits,cat,Nat.add_mul_mod_self_left]

theorem bits_tail (w : Bits) : bits w / 2 = bits w.tail := by
  cases w with
  | nil => rfl
  | cons b bs => cases b <;> simp [bits,cat,Nat.add_mul_div_left]

theorem bits_surj (n : Nat) : ∃ w : Bits, bits w = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · exact ⟨[], by simpa [hn] using (show bits [] = 0 from rfl)⟩
    obtain ⟨w,hw⟩ := ih (n/2) (Nat.div_lt_self (by omega) (by decide))
    refine ⟨(n%2 == 1)::w,?_⟩
    change (n%2 == 1).toNat + 2 * bits w = n
    rw [hw]
    have h := Nat.mod_add_div n 2
    by_cases hb : n % 2 = 1
    · simp [hb]; omega
    · have hz : n % 2 = 0 := by omega
      simp [hz]; omega

structure P where
  q : Fin 6
  l : Nat
  r : Nat
  deriving DecidableEq, Repr

def pack (z : Z0) : P := ⟨z.q,bits z.l,bits z.r⟩

def read (z : P) : Slot := (z.q,z.l % 2 == 1)

theorem read_pack (z : Z0) : read (pack z) = (z.q,z.l.headD false) := by
  simp only [read,pack,bits_head]
  cases z.l.headD false <;> rfl

def moveP (mv : Move) (z : P) : P :=
  if mv.right then ⟨mv.next,z.r%2+2*mv.write.toNat+4*(z.l/2),z.r/2⟩
  else ⟨mv.next,z.l/2,mv.write.toNat+2*z.r⟩

theorem pack_move (mv : Move) (z : Z0) : moveP mv (pack z) = pack (move0 mv z) := by
  cases hr : mv.right <;> simp [moveP,pack,move0,hr,bits_head,bits_tail,bits_cons] <;> omega

def stepP (p : PartialMachine) (z : P) : Option P :=
  ((p (read z)).bind id).map (fun mv => moveP mv z)

theorem pack_step (p : PartialMachine) (z : Z0) : stepP p (pack z) = (step0 p z).map pack := by
  rw [stepP,read_pack,step0]
  cases h : (p (z.q,z.l.headD false)).bind id with
  | none => rfl
  | some mv => simp [pack_move]

def runP (p : PartialMachine) : Nat → P → Option P
  | 0,z => some z
  | n+1,z => (stepP p z).bind (runP p n)

theorem pack_run (p : PartialMachine) (n : Nat) (z : Z0) : runP p n (pack z) = (run0 p n z).map pack := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [runP,pack_step,run0]
    cases hz : step0 p z with
    | none => rfl
    | some t => exact ih t

theorem runP_add (p : PartialMachine) (a b : Nat) (z : P) :
    runP p (a+b) z = (runP p a z).bind (runP p b) := by
  induction a generalizing z with
  | zero => simp [runP]
  | succ a ih =>
    rw [Nat.succ_add,runP,runP]
    cases h : stepP p z with
    | none => rfl
    | some t => exact ih t

theorem joinP {p : PartialMachine} {a b : Nat} {x y z : P}
    (ha : runP p a x = some y) (hb : runP p b y = some z) :
    runP p (a+b) x = some z := by
  rw [runP_add,ha]; exact hb

/-- A literal local rewrite valid for arbitrary untouched list tails lifts
    to every zero-padded numeric stack. -/
theorem lift (p : PartialMachine) (q q' : Fin 6) (l r l' r' : Bits) (k : Nat)
    (h : ∀ L R, run0 p k ⟨q,l++L,r++R⟩ = some ⟨q',l'++L,r'++R⟩)
    (L R : Nat) : runP p k ⟨q,cat l L,cat r R⟩ = some ⟨q',cat l' L,cat r' R⟩ := by
  obtain ⟨a,ha⟩ := bits_surj L
  obtain ⟨b,hb⟩ := bits_surj R
  have he := pack_run p k ⟨q,l++a,r++b⟩
  rw [h a b] at he
  simpa only [pack,Option.map_some,bits,cat_append,show cat a 0 = L from ha,show cat b 0 = R from hb] using he

def Returns (p : PartialMachine) (r v n : Nat) : Prop :=
  ∀ L : Nat, runP p n ⟨1,2*L,r⟩ = some ⟨1,L,v⟩

def Queries (p : PartialMachine) (r n : Nat) : Prop :=
  ∀ L : Nat, ∃ c, runP p n ⟨1,2*L,r⟩ = some c ∧ read c = (5,true)

structure RecRule where
  x : Bits
  z : Bits
  y : Bits
  frame : Bits
  prep : Nat
  post : Nat
  deriving Repr

def RecRule.Valid (p : PartialMachine) (a : RecRule) : Prop :=
  (∀ L R : Bits, run0 p a.prep ⟨1,false::L,a.x++R⟩ = some ⟨1,false::(a.frame++L),a.z++R⟩) ∧
  (∀ L R : Bits, run0 p a.post ⟨1,a.frame++L,R⟩ = some ⟨1,L,a.y++R⟩)

theorem RecRule.prepare {p : PartialMachine} {a : RecRule} (h : a.Valid p) (L R : Nat) :
    runP p a.prep ⟨1,2*L,cat a.x R⟩ = some ⟨1,2*cat a.frame L,cat a.z R⟩ := by
  have H := lift p 1 1 [false] a.x (false::a.frame) a.z a.prep h.1 L R
  simpa only [cat,Bool.toNat_false,Nat.zero_add] using H

theorem RecRule.unwind {p : PartialMachine} {a : RecRule} (h : a.Valid p) (L R : Nat) :
    runP p a.post ⟨1,cat a.frame L,R⟩ = some ⟨1,L,cat a.y R⟩ :=
  lift p 1 1 a.frame [] [] a.y a.post h.2 L R

theorem RecRule.returns {p : PartialMachine} {a : RecRule} (h : a.Valid p)
    {r v n : Nat} (hs : Returns p (cat a.z r) v n) :
    Returns p (cat a.x r) (cat a.y v) (a.prep+n+a.post) := by
  intro L
  exact joinP (joinP (RecRule.prepare h L r) (hs (cat a.frame L))) (RecRule.unwind h L v)

theorem RecRule.queries {p : PartialMachine} {a : RecRule} (h : a.Valid p)
    {r n : Nat} (hs : Queries p (cat a.z r) n) :
    Queries p (cat a.x r) (a.prep+n) := by
  intro L
  obtain ⟨c,hc,hr⟩ := hs (cat a.frame L)
  exact ⟨c,joinP (RecRule.prepare h L r) hc,hr⟩

structure StopRule where
  x : Bits
  y : Bits
  cost : Nat
  deriving Repr

def StopRule.Valid (p : PartialMachine) (a : StopRule) : Prop :=
  ∀ L R : Bits, run0 p a.cost ⟨1,false::L,a.x++R⟩ = some ⟨1,L,a.y++R⟩

theorem StopRule.returns {p : PartialMachine} {a : StopRule} (h : a.Valid p) (r : Nat) :
    Returns p (cat a.x r) (cat a.y r) a.cost := by
  intro L
  have H := lift p 1 1 [false] a.x [] a.y a.cost h L r
  simpa only [cat,Bool.toNat_false,Nat.zero_add] using H

/-- Repeat any recursive scan rule whose recursive input is the untouched tail. -/
theorem RecRule.repeatReturns {p : PartialMachine} {a : RecRule} (ha : a.Valid p)
    (hz : a.z = []) (n : Nat) {r v k : Nat} (hs : Returns p r v k) :
    Returns p (cat (rep a.x n) r) (cat (rep a.y n) v) ((a.prep+a.post)*n+k) := by
  induction n with
  | zero => simpa [rep,cat] using hs
  | succ n ih =>
    have hh := RecRule.returns ha (r := cat (rep a.x n) r) (v := cat (rep a.y n) v)
      (n := (a.prep+a.post)*n+k) (by simpa [hz,cat] using ih)
    rw [rep,rep,cat_append,cat_append]
    rw [Nat.mul_succ]
    rw [show (a.prep+a.post)*n+(a.prep+a.post)+k = a.prep+((a.prep+a.post)*n+k)+a.post by omega]
    exact hh

theorem RecRule.repeatQueries {p : PartialMachine} {a : RecRule} (ha : a.Valid p)
    (hz : a.z = []) (n : Nat) {r k : Nat} (hs : Queries p r k) :
    Queries p (cat (rep a.x n) r) (a.prep*n+k) := by
  induction n with
  | zero => simpa [rep,cat] using hs
  | succ n ih =>
    have hh := RecRule.queries ha (r := cat (rep a.x n) r) (n := a.prep*n+k)
      (by simpa [hz,cat] using ih)
    rw [rep,cat_append,Nat.mul_succ]
    rw [show a.prep*n+a.prep+k = a.prep+(a.prep*n+k) by omega]
    exact hh

/-- Prefix test and deletion in a packed stack.  Trailing zeroes are implicit. -/
def strip (x : Bits) (r : Nat) : Option Nat :=
  if r % 2^x.length == bits x then some (r / 2^x.length) else none

theorem strip_sound {x : Bits} {r R : Nat} (h : strip x r = some R) : r = cat x R := by
  unfold strip at h
  split at h
  next hbit =>
    have hr := Option.some.inj h
    have hh := Nat.mod_add_div r (2^x.length)
    rw [cat_eq,←hr,←(beq_iff_eq.mp hbit)]
    exact hh.symm
  next => contradiction

/-- Closed form of the geometric prefix 1 + 128 + ... + 128^(n-1). -/
def geom (n : Nat) : Nat := (128^n-1)/127

theorem pow_geom (n : Nat) : 128^n = 127 * geom n + 1 := by
  have H : ∃ g : Nat, 128^n = 127*g+1 := by
    induction n with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      obtain ⟨g,hg⟩ := ih
      refine ⟨128*g+1,?_⟩
      rw [Nat.pow_succ,hg]
      omega
  obtain ⟨g,hg⟩ := H
  unfold geom
  rw [hg]
  omega

theorem geom_succ (n : Nat) : geom (n+1) = 1+128*geom n := by
  have h := pow_geom n
  have h' := pow_geom (n+1)
  rw [Nat.pow_succ,h] at h'
  omega

theorem cat_rep7 (x : Bits) (hx : x.length = 7) (n r : Nat) :
    cat (rep x n) r = bits x * geom n + 128^n*r := by
  induction n with
  | zero => simp [rep,cat,geom]
  | succ n ih =>
    rw [rep,cat_append,cat_eq x,hx,ih,geom_succ]
    change bits x + 128 * (bits x * geom n + 128^n*r) = bits x * (1+128*geom n)+128^(n+1)*r
    rw [Nat.pow_succ 128 n]
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    rw [Nat.mul_left_comm (bits x) 128 (geom n),Nat.mul_left_comm (128^n) 128 r]
    omega

def catFast (x : Nat) (n r : Nat) : Nat := x * geom n + 128^n*r

def stripFast (x : Nat) (n r : Nat) : Option Nat :=
  if r % 128^n == x * geom n then some (r / 128^n) else none

theorem stripFast_sound {x n r R : Nat} (h : stripFast x n r = some R) : r = catFast x n R := by
  unfold stripFast at h
  split at h
  next hbit =>
    have hr := Option.some.inj h
    have hh := Nat.mod_add_div r (128^n)
    rw [catFast,←hr,←(beq_iff_eq.mp hbit)]
    exact hh.symm
  next => contradiction

#print axioms lift
#print axioms RecRule.returns
#print axioms RecRule.queries
#print axioms StopRule.returns
end BB6Coverage.Agent35.PackedScan
