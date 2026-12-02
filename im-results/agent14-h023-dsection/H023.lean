import Std
set_option linter.unusedSimpArgs false
namespace H023
inductive Q where | A | B | C | D | E | F deriving DecidableEq, Repr
abbrev Stream := Nat → Bool
def cons (b : Bool) (s : Stream) : Stream
  | 0 => b
  | n+1 => s n
def hd (s : Stream) : Bool := s 0
def tl (s : Stream) : Stream := fun n => s (n+1)
@[simp] theorem hd_cons (b : Bool) (s : Stream) : hd (cons b s) = b := rfl
@[simp] theorem tl_cons (b : Bool) (s : Stream) : tl (cons b s) = s := rfl
@[simp] theorem cons_hd_tl (s : Stream) : cons (hd s) (tl s) = s := by
  funext n; cases n <;> rfl
def zero : Stream := fun _ => false
@[simp] theorem zero_cons : cons false zero = zero := by funext n; cases n <;> rfl
@[simp] theorem zero_hd : hd zero = false := rfl
@[simp] theorem zero_tl : tl zero = zero := rfl
structure Cfg where
  q : Q
  l : Stream
  a : Bool
  r : Stream

def left (p : Q) (b : Bool) (c : Cfg) : Cfg := ⟨p,tl c.l,hd c.l,cons b c.r⟩
def right (p : Q) (b : Bool) (c : Cfg) : Cfg := ⟨p,cons b c.l,hd c.r,tl c.r⟩
/-- Reflection of 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB. -/
def step (c : Cfg) : Option Cfg :=
  match c.q,c.a with
  | .A,false => some (left .B true c)
  | .A,true => some (left .E true c)
  | .B,false => some (left .C false c)
  | .B,true => none
  | .C,false => some (left .D true c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E true c)
  | .D,true => some (right .F false c)
  | .E,false => some (left .A true c)
  | .E,true => some (right .D false c)
  | .F,false => some (right .C true c)
  | .F,true => some (left .B true c)
def run : Nat → Cfg → Option Cfg
  | 0,c => some c
  | n+1,c => (step c).bind (run n)
theorem run_add (m n : Nat) (c : Cfg) : run (m+n) c = (run m c).bind (run n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [run]
    cases h : step c <;> simp [ih]
def D (l : Stream) (a : Bool) (r : Stream) : Cfg := ⟨.D,l,a,r⟩
def E (l r : Stream) : Cfg := ⟨.E,tl l,hd l,r⟩

theorem d01 (l r : Stream) (b : Bool) :
    run 2 (D l false (cons true (cons b r))) = some (D (cons false (cons true l)) b r) := rfl

theorem d11 (l r : Stream) (b d : Bool) :
    run 4 (D (cons b (cons d l)) true (cons true r)) = some (D l d (cons (!b) (cons false (cons true r)))) := by
  cases b <;> rfl

theorem d10 (l r : Stream) (b : Bool) :
    run 3 (D l true (cons false (cons b r))) = some (D (cons false l) true (cons (!b) r)) := by
  cases b <;> rfl

theorem d00 (l r : Stream) :
    run 3 (D l false (cons false r)) = some (E l (cons true (cons true r))) := rfl

theorem e01 (l r : Stream) :
    run 2 (E (cons false (cons true l)) r) = some (E l (cons true (cons true r))) := rfl

theorem e1 (l r : Stream) (b : Bool) :
    run 1 (E (cons true l) (cons b r)) = some (D (cons false l) b r) := rfl

theorem e000 (l r : Stream) (b d : Bool) :
    run 4 (E (cons false (cons false (cons false (cons b (cons d l))))) r) =
      some (D l d (cons (!b) (cons false (cons true (cons true r))))) := by
  cases b <;> rfl

theorem e001 (l r : Stream) :
    run 3 (E (cons false (cons false (cons true l))) r) = none := rfl

-- Repeated cell pairs in either orientation, no boundary assumptions on tails.
def pair (a b : Bool) : Nat → Stream → Stream
  | 0,s => s
  | k+1,s => cons a (cons b (pair a b k s))
@[simp] theorem pair_zero (a b : Bool) (s : Stream) : pair a b 0 s = s := rfl
@[simp] theorem pair_succ (a b : Bool) (k : Nat) (s : Stream) : pair a b (k+1) s = cons a (cons b (pair a b k s)) := rfl
theorem pair_append (a b : Bool) (m n : Nat) (s : Stream) : pair a b m (pair a b n s) = pair a b (m+n) s := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add]; simp [ih]

theorem sweepE (k : Nat) (l r : Stream) :
    run (2*k) (E (pair false true k l) r) = some (E l (pair true true k r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2+2*k by omega,run_add,pair_succ,e01]
    simp only [Option.bind_some,ih]
    congr 2
    exact pair_append true true k 1 r

theorem sweepRight (k : Nat) (l r : Stream) :
    run (2*k) (D l false (pair true false k r)) = some (D (pair false true k l) false r) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2+2*k by omega,run_add,pair_succ,d01]
    simp only [Option.bind_some,ih]
    congr 2
    exact pair_append false true k 1 l

theorem sweepLeft (k : Nat) (l r : Stream) :
    run (4*k) (D (pair false true k l) true (cons true r)) =
      some (D l true (cons true (pair false true k r))) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show 4*(k+1)=4+4*k by omega,run_add,pair_succ,d11]
    simp only [Bool.not_false,Option.bind_some,ih]
    congr 2
    exact congrArg (cons true) (pair_append false true k 1 r)

def rep (b : Bool) : Nat → Stream → Stream
  | 0,s => s
  | k+1,s => cons b (rep b k s)
@[simp] theorem rep_zero (b : Bool) (s : Stream) : rep b 0 s = s := rfl
@[simp] theorem rep_succ (b : Bool) (k : Nat) (s : Stream) : rep b (k+1) s = cons b (rep b k s) := rfl
theorem rep_append (b : Bool) (m n : Nat) (s : Stream) : rep b m (rep b n s) = rep b (m+n) s := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add]; simp [ih]
theorem sweepD10 (k : Nat) (l r : Stream) :
    run (3*k) (D l true (cons false (rep true k r))) =
      some (D (rep false k l) true (cons false r)) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1)=3+3*k by omega,run_add,rep_succ,d10]
    simp only [Bool.not_true,Option.bind_some,ih]
    congr 2
    exact rep_append false k 1 l

def blank : Cfg := ⟨.A,zero,false,zero⟩
def seed : Cfg := D zero false (cons true (cons false (cons true zero)))
theorem entry : run 3 blank = some seed := by
  simp [run,step,blank,seed,D,left,right]

def reflect (c : Cfg) : Cfg := ⟨c.q,c.r,c.a,c.l⟩
/-- The unreflected literal table, in ordinary state order. -/
def originalStep (c : Cfg) : Option Cfg :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .E true c)
  | .B,false => some (right .C false c)
  | .B,true => none
  | .C,false => some (right .D true c)
  | .C,true => some (right .D false c)
  | .D,false => some (left .E true c)
  | .D,true => some (left .F false c)
  | .E,false => some (right .A true c)
  | .E,true => some (left .D false c)
  | .F,false => some (left .C true c)
  | .F,true => some (right .B true c)
def originalRun : Nat → Cfg → Option Cfg
  | 0,c => some c
  | n+1,c => (originalStep c).bind (originalRun n)
theorem reflection_step (c : Cfg) : (originalStep c).map reflect = step (reflect c) := by
  rcases c with ⟨q,l,a,r⟩
  cases q <;> cases a <;> rfl
theorem reflection_run (n : Nat) (c : Cfg) : (originalRun n c).map reflect = run n (reflect c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [originalRun,run,← reflection_step]
    cases h : originalStep c <;> simp [ih]

/-- Executable finite-stack macro model with implicit infinite zero padding. -/
def bits : List Bool → Stream
  | [] => zero
  | b::w => cons b (bits w)
def get (w : List Bool) : Bool := w.headD false
@[simp] theorem bits_cons (b : Bool) (w : List Bool) : bits (b::w) = cons b (bits w) := rfl
@[simp] theorem bits_nil : bits [] = zero := rfl
@[simp] theorem bits_get (w : List Bool) : hd (bits w) = get w := by cases w <;> rfl
@[simp] theorem bits_tail (w : List Bool) : tl (bits w) = bits w.tail := by cases w <;> rfl
theorem bits_split (w : List Bool) : bits w = cons (get w) (bits w.tail) := by
  cases w <;> simp [get]
structure DCfg where
  l : List Bool
  a : Bool
  r : List Bool
  deriving Repr, DecidableEq
def embed (c : DCfg) : Cfg := D (bits c.l) c.a (bits c.r)
abbrev Ret := Nat × Option DCfg
def scan : List Bool → List Bool → Ret
  | true::l,r => (1,some ⟨false::l,get r,r.tail⟩)
  | false::true::l,r => let (n,o) := scan l (true::true::r); (n+2,o)
  | false::false::true::_,_ => (3,none)
  | l,r => (4,some ⟨l.drop 5,get (l.drop 4),(!(get (l.drop 3)))::false::true::true::r⟩)

def next (c : DCfg) : Ret :=
  match c.a,get c.r with
  | false,true => (2,some ⟨false::true::c.l,get c.r.tail,c.r.tail.tail⟩)
  | true,true => (4,some ⟨c.l.tail.tail,get c.l.tail,(!(get c.l))::false::c.r⟩)
  | true,false => (3,some ⟨false::c.l,true,(!(get c.r.tail))::c.r.tail.tail⟩)
  | false,false => let (n,o) := scan c.l (true::true::c.r.tail); (3+n,o)

theorem twoStep {P : List Bool → Prop} (empty : P []) (single : ∀ a, P [a])
    (step : ∀ a b l, P (b::l) → P l → P (a::b::l)) : ∀ l, P l
  | [] => empty
  | [a] => single a
  | a::b::l => step a b l (twoStep empty single step (b::l)) (twoStep empty single step l)

theorem scan_sound (l r : List Bool) :
    0 < (scan l r).1 ∧ run (scan l r).1 (E (bits l) (bits r)) = (scan l r).2.map embed := by
  -- Structural recursion on the finite left word, dropping alternating pairs.
  induction l using twoStep generalizing r with
  | empty => simp [scan,embed,get,E,D,run,step,left,right]
  | single a =>
    cases a <;> simp [scan,embed,get,E,D,run,step,left,right]
  | step a b l ih1 ih2 =>
    cases a <;> cases b
    · cases l with
      | nil => simp [scan,embed,get,E,D,run,step,left,right]
      | cons c l =>
        cases c
        · -- E reads 0, A reads 0, B reads 0, and C toggles the next bit.
          simp only [scan,Prod.fst,Prod.snd,Option.map_some,embed,List.drop_succ_cons,List.drop_zero]
          constructor
          · decide
          · simp only [bits_cons]
            rw [bits_split l,bits_split l.tail]
            have h : l.drop 2 = l.tail.tail := by cases l with
              | nil => rfl
              | cons b l => cases l <;> rfl
            simpa [h,List.drop_one] using e000 (bits l.tail.tail) (bits r) (get l) (get l.tail)
        · simp [scan,embed,e001]
    · have h := ih2 (true::true::r)
      simp only [scan,Prod.fst,Prod.snd] at *
      constructor
      · omega
      · rw [Nat.add_comm (scan l (true::true::r)).1 2,run_add]
        simp only [bits_cons,e01,Option.bind_some]
        exact h.2
    · simp [scan,embed,get,E,D,run,step,left,right]
    · simp [scan,embed,get,E,D,run,step,left,right]

theorem next_sound (c : DCfg) :
    0 < (next c).1 ∧ run (next c).1 (embed c) = (next c).2.map embed := by
  rcases c with ⟨l,a,r⟩
  cases a <;> cases hr : get r
  · have h := scan_sound l (true::true::r.tail)
    simp only [next,hr,Prod.fst,Prod.snd,embed]
    constructor
    · omega
    · rw [run_add,bits_split r,hr,d00]
      simpa using h.2
  · simp only [next,hr,Prod.fst,Prod.snd,Option.map_some,embed]
    constructor
    · decide
    · rw [bits_split r,hr,bits_split r.tail]
      exact d01 (bits l) (bits r.tail.tail) (get r.tail)
  · simp only [next,hr,Prod.fst,Prod.snd,Option.map_some,embed]
    constructor
    · decide
    · rw [bits_split r,hr,bits_split r.tail]
      exact d10 (bits l) (bits r.tail.tail) (get r.tail)
  · simp only [next,hr,Prod.fst,Prod.snd,Option.map_some,embed]
    constructor
    · decide
    · rw [bits_split r,hr,bits_split l,bits_split l.tail]
      simp only [bits_cons]
      have h : bits r = cons true (bits r.tail) := by rw [bits_split r,hr]
      rw [h]
      exact d11 (bits l.tail.tail) (bits r.tail) (get l) (get l.tail)

def start : DCfg := ⟨[],false,[true,false,true]⟩
theorem embed_start : embed start = seed := rfl
/-- A finite macro path ending in a halt query. No time bound is assumed. -/
inductive Stops : DCfg → Prop
  | halt {c} : (next c).2 = none → Stops c
  | advance {c d} : (next c).2 = some d → Stops d → Stops c

theorem Stops.sound {c : DCfg} (h : Stops c) : ∃ n, run n (embed c) = none := by
  induction h with
  | halt he => exact ⟨_,by rw [(next_sound _).2,he]; rfl⟩
  | @advance c d he hs ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨(next c).1+n,?_⟩
    rw [run_add,(next_sound _).2,he]
    exact hn

theorem stops_of_run (n : Nat) (c : DCfg) (h : run n (embed c) = none) : Stops c := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    cases he : (next c).2 with
    | none => exact .halt he
    | some d =>
      have hp := (next_sound c).1
      have hs := (next_sound c).2
      rw [he] at hs
      by_cases hl : n < (next c).1
      · have hb := run_add n ((next c).1-n) (embed c)
        rw [show n+((next c).1-n)=(next c).1 by omega,hs,h] at hb
        contradiction
      · have hb := run_add (next c).1 (n-(next c).1) (embed c)
        rw [show (next c).1+(n-(next c).1)=n by omega,h,hs] at hb
        exact .advance he (ih (n-(next c).1) (by omega) d hb.symm)

theorem halts_iff_stops : (∃ n, originalRun n blank = none) ↔ Stops start := by
  constructor
  · intro ⟨n,hn⟩
    have h := reflection_run n blank
    rw [hn] at h
    have hb : reflect blank = blank := rfl
    rw [hb] at h
    by_cases hl : n < 3
    · have z := run_add n (3-n) blank
      rw [show n+(3-n)=3 by omega,entry,←h] at z
      contradiction
    · have z := run_add 3 (n-3) blank
      rw [show 3+(n-3)=n by omega,←h,entry] at z
      exact stops_of_run (n-3) start z.symm
  · intro h
    obtain ⟨n,hn⟩ := h.sound
    refine ⟨3+n,?_⟩
    have z := run_add 3 n blank
    rw [entry,←embed_start] at z
    simp only [Option.bind_some,hn] at z
    have hr := reflection_run (3+n) blank
    have hb : reflect blank = blank := rfl
    rw [hb,z] at hr
    cases ho : originalRun (3+n) blank <;> simp [ho] at hr ⊢

/-- The sole macro hazard is an odd/odd mismatch after the maximal (01) sweep. -/
def hazard : List Bool → Bool
  | false::true::l => hazard l
  | false::false::true::_ => true
  | _ => false

theorem scan_hazard (l r : List Bool) : (scan l r).2 = none ↔ hazard l = true := by
  induction l using twoStep generalizing r with
  | empty => simp [scan,hazard]
  | single a => cases a <;> simp [scan,hazard]
  | step a b l ih1 ih2 =>
    cases a <;> cases b
    · cases l with
      | nil => simp [scan,hazard]
      | cons c l => cases c <;> simp [scan,hazard]
    · simpa [scan,hazard] using ih2 (true::true::r)
    · simp [scan,hazard]
    · simp [scan,hazard]

theorem next_hazard (c : DCfg) : (next c).2 = none ↔ c.a = false ∧ get c.r = false ∧ hazard c.l = true := by
  rcases c with ⟨l,a,r⟩
  cases a <;> cases hr : get r <;> simp [next,hr,scan_hazard]

theorem join {n m : Nat} {a b c : Cfg} (h : run n a = some b) (k : run m b = some c) :
    run (n+m) a = some c := by rw [run_add,h]; exact k

def root (w : Stream) : Cfg := D zero false w

theorem pair_slide (k : Nat) (r : Stream) :
    cons true (pair false true k r) = pair true false k (cons true r) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pair_succ]; rw [ih]

theorem root_consume (k : Nat) (v : Stream) :
    run (6*k+10) (root (pair true false k (cons true (cons true (cons true v))))) =
      some (root (pair true false (k+2) (cons true v))) := by
  have h1 := sweepRight k zero (cons true (cons true (cons true v)))
  have h2 := d01 (pair false true k zero) (cons true v) true
  have h3 := sweepLeft (k+1) zero v
  have h4 : run 4 (D zero true (cons true (pair false true (k+1) v))) =
      some (D zero false (cons true (cons false (cons true (pair false true (k+1) v))))) := by
    simpa using d11 zero (pair false true (k+1) v) false false
  have h := join h1 (join h2 (join h3 h4))
  rw [pair_slide] at h
  have ht : 2*k+(2+(4*(k+1)+4)) = 6*k+10 := by omega
  rw [ht] at h
  simpa only [root,pair_succ,Nat.add_assoc] using h

theorem pair_ones (k : Nat) (r : Stream) : pair true true k r = rep true (2*k) r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 2*(k+1)=2*k+1+1 by omega]; simp [ih]

theorem root_expand (k : Nat) :
    run (4*k+11) (root (pair true false k (cons true zero))) =
      some (root (cons true (cons false (rep true (2*k+6) zero)))) := by
  have h1 := sweepRight k zero (cons true zero)
  have h2 : run 2 (D (pair false true k zero) false (cons true zero)) =
      some (D (pair false true (k+1) zero) false zero) := by
    simpa only [pair_succ,zero_cons] using d01 (pair false true k zero) zero false
  have h3 : run 3 (D (pair false true (k+1) zero) false zero) =
      some (E (pair false true (k+1) zero) (cons true (cons true zero))) := by
    simpa only [zero_cons] using d00 (pair false true (k+1) zero) zero
  have h4 := sweepE (k+1) zero (cons true (cons true zero))
  have h5 : run 4 (E zero (pair true true (k+1) (cons true (cons true zero)))) =
      some (D zero false (cons true (cons false (cons true (cons true (pair true true (k+1) (cons true (cons true zero)))))))) := by
    simpa only [zero_cons,Bool.not_false,rep_succ,rep_zero] using e000 zero (pair true true (k+1) (cons true (cons true zero))) false false
  have h := join h1 (join h2 (join h3 (join h4 h5)))
  rw [show 2*k+(2+(3+(2*(k+1)+4)))=4*k+11 by omega] at h
  rw [pair_ones] at h
  have hrep : rep true (2*(k+1)) (cons true (cons true zero)) = rep true (2*(k+1)+2) zero := rep_append true (2*(k+1)) 2 zero
  rw [hrep] at h
  simpa only [root,show 2*k+6=2*(k+1)+2+1+1 by omega,rep_succ] using h

theorem root_zero (v : Stream) : run 7 (root (cons false v)) =
    some (root (cons true (cons false (rep true 4 v)))) := by
  have h1 := d00 zero v
  have h2 : run 4 (E zero (cons true (cons true v))) =
      some (D zero false (cons true (cons false (rep true 4 v)))) := by
    simpa only [zero_cons,Bool.not_false,rep_succ,rep_zero] using e000 zero (cons true (cons true v)) false false
  exact join h1 h2

#print axioms next_hazard
#print axioms root_consume
#print axioms root_expand
#print axioms root_zero
#print axioms halts_iff_stops
#print axioms sweepLeft
#print axioms sweepRight
#print axioms sweepD10
#print axioms sweepE
end H023
