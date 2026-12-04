import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent1Raw134LdLate
open BB6Coverage.Agent31Pump
def table (a d e f : Move) : PartialMachine
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some a)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,1⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (3,false) => some (some ⟨true,true,4⟩)
  | (3,true) => some (some d)
  | (4,false) => some (some ⟨false,true,5⟩)
  | (4,true) => some (some e)
  | (5,false) => some (some ⟨true,false,3⟩)
  | (5,true) => some (some f)
  | _ => none
def bits : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, x => x.testBit 0 :: bits n (x / 2)
def z (q : Fin 6) (nl l nr r : Nat) : Z0 := ⟨q,bits nl l,bits nr r⟩

structure Sec where
  l : List Bool
  r : List Bool
  deriving DecidableEq, Repr
def cfg (s : Sec) : Z0 := ⟨2,false::s.l,s.r⟩

structure Kit (p : PartialMachine) (b z f : Nat) : Prop where
  preB : ∀ L V, run0 p b (cfg ⟨true::true::L,true::true::V⟩) =
    some ⟨1,true::true::true::L,false::true::V⟩
  preZ : ∀ L V, run0 p z (cfg ⟨L,false::false::false::V⟩) =
    some ⟨1,true::L,false::true::true::V⟩
  sweep : ∀ n U R, run0 p (n+2) ⟨1,true::(rep [true] n ++ false::U),R⟩ =
    some (cfg ⟨true::U,rep [false] n ++ R⟩)
  r11 : ∀ L V, run0 p (11+f) (cfg ⟨L,false::false::true::true::V⟩) =
    some (cfg ⟨true::L,false::false::true::V⟩)
  r101 : ∀ L V, run0 p (9+f) (cfg ⟨L,false::false::true::false::true::V⟩) =
    some (cfg ⟨true::true::false::L,false::false::V⟩)
  r1000 : ∀ L V, run0 p (6+f) (cfg ⟨L,false::false::true::false::false::false::V⟩) =
    some (cfg ⟨true::true::true::false::true::false::L,V⟩)
  gate : ∀ L V, run0 p (6+f) (cfg ⟨L,false::false::true::false::false::true::V⟩) =
    some ⟨2,true::true::true::true::false::true::false::L,V⟩

theorem sweepTable (a d e f : Move) (n : Nat) (U R : List Bool) :
    run0 (table a d e f) (n+2) ⟨1,true::(rep [true] n ++ false::U),R⟩ =
      some (cfg ⟨true::U,rep [false] n ++ R⟩) := by
  have h := sweepL (table a d e f) 1 [true] [] [true] [false] 1 (by intro L R; rfl) n (false::U) R
  have h' : run0 (table a d e f) n ⟨1,true::(rep [true] n ++ false::U),R⟩ =
      some ⟨1,true::false::U,rep [false] n ++ R⟩ := by simpa using h
  have g : run0 (table a d e f) 2 ⟨1,true::false::U,rep [false] n ++ R⟩ =
      some (cfg ⟨true::U,rep [false] n ++ R⟩) := rfl
  exact join0 h' g

/-- Four-component clock: fixed ticks plus one coefficient for each of the
    table-dependent B/Z/F detours. -/
structure Ticks where
  fixed : Nat
  nb : Nat
  nz : Nat
  nf : Nat
  deriving DecidableEq, Repr
def zero : Ticks := ⟨0,0,0,0⟩
def plus (u v : Ticks) : Ticks :=
  ⟨u.fixed+v.fixed,u.nb+v.nb,u.nz+v.nz,u.nf+v.nf⟩
def ticks (u : Ticks) (b z f : Nat) : Nat :=
  u.fixed + u.nb*b + u.nz*z + u.nf*f
theorem ticks_plus (u v : Ticks) (b z f : Nat) :
    ticks (plus u v) b z f = ticks u b z f + ticks v b z f := by
  simp only [ticks,plus,Nat.add_mul]
  omega

inductive Tag where
  | b | z (n : Nat) | r11 | r101 | r1000
  deriving DecidableEq, Repr

structure Rule where
  lp : List Bool
  rp : List Bool
  lo : List Bool
  ro : List Bool
  cost : Ticks

def rule : Tag → Rule
  | .b => ⟨[true,true,true,false],[true,true],[true],
            [false,false,false,false,true],⟨5,1,0,0⟩⟩
  | .z n => ⟨rep [true] n ++ [false],[false,false,false],[true],
              rep [false] n ++ [false,true,true],⟨n+2,0,1,0⟩⟩
  | .r11 => ⟨[],[false,false,true,true],[true],[false,false,true],⟨11,0,0,1⟩⟩
  | .r101 => ⟨[],[false,false,true,false,true],[true,true,false],[false,false],⟨9,0,0,1⟩⟩
  | .r1000 => ⟨[],[false,false,true,false,false,false],[true,true,true,false,true,false],[],⟨6,0,0,1⟩⟩

theorem rule_sound {p : PartialMachine} {b z f : Nat} (kit : Kit p b z f)
    (t : Tag) (L R : List Bool) :
    run0 p (ticks (rule t).cost b z f) (cfg ⟨(rule t).lp++L,(rule t).rp++R⟩) =
      some (cfg ⟨(rule t).lo++L,(rule t).ro++R⟩) := by
  cases t with
  | b =>
    have h := join0 (kit.preB (true::false::L) R) (kit.sweep 3 L (false::true::R))
    simpa [rule,ticks,rep,Nat.add_comm] using h
  | z n =>
    have h := join0 (kit.preZ (rep [true] n ++ false::L) R)
      (kit.sweep n L (false::true::true::R))
    simpa [rule,ticks,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  | r11 => simpa [rule,ticks] using kit.r11 L R
  | r101 => simpa [rule,ticks] using kit.r101 L R
  | r1000 => simpa [rule,ticks] using kit.r1000 L R

/-- Exact prefix removal, never padding a missing symbol silently. -/
def strip : List Bool → List Bool → Option (List Bool)
  | [], s => some s
  | a::p, b::s => if a=b then strip p s else none
  | _::_, [] => none

theorem strip_sound (p s u : List Bool) (h : strip p s = some u) : s=p++u := by
  induction p generalizing s with
  | nil => simpa [strip] using h
  | cons a p ih =>
    cases s with
    | nil => simp [strip] at h
    | cons b s =>
      simp only [strip] at h
      split at h
      · next he =>
        subst b
        simp only [List.cons_append,List.cons.injEq,true_and]
        exact ih s h
      · contradiction

def step (t : Tag) (s : Sec) : Option (Ticks × Sec) := do
  let L ← strip (rule t).lp s.l
  let R ← strip (rule t).rp s.r
  pure ((rule t).cost,⟨(rule t).lo++L,(rule t).ro++R⟩)

theorem step_sound {p : PartialMachine} {b z f : Nat} (kit : Kit p b z f)
    (t : Tag) (s u : Sec) (v : Ticks) (h : step t s = some (v,u)) :
    run0 p (ticks v b z f) (cfg s) = some (cfg u) := by
  rcases s with ⟨sl,sr⟩
  unfold step at h
  cases hl : strip (rule t).lp sl with
  | none => simp [hl] at h
  | some L =>
    cases hr : strip (rule t).rp sr with
    | none => simp [hl,hr] at h
    | some R =>
      simp [hl,hr] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [strip_sound _ _ _ hl,strip_sound _ _ _ hr]
      exact rule_sound kit t L R

def trace : List Tag → Sec → Option (Ticks × Sec)
  | [], s => some (zero,s)
  | t::ts, s => do
    let (a,m) ← step t s
    let (b,e) ← trace ts m
    pure (plus a b,e)

theorem trace_sound {p : PartialMachine} {b z f : Nat} (kit : Kit p b z f)
    (ts : List Tag) (s e : Sec) (u : Ticks) (h : trace ts s = some (u,e)) :
    run0 p (ticks u b z f) (cfg s) = some (cfg e) := by
  induction ts generalizing s u with
  | nil =>
    simp [trace] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [ticks,zero,run0]
  | cons t ts ih =>
    simp only [trace] at h
    cases hs : step t s with
    | none => simp [hs] at h
    | some v =>
      rcases v with ⟨v,m⟩
      cases ht : trace ts m with
      | none => simp [hs,ht] at h
      | some v' =>
        rcases v' with ⟨v',e'⟩
        simp [hs,ht] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [ticks_plus]
        exact join0 (step_sound kit t s m v hs) (ih m v' ht)

/-- A shared proof chain of small checked trace blocks.  The chain carries
    no machine identity and can be consumed with any certified Kit. -/
inductive Chain : Sec → Ticks → Sec → Prop where
  | nil (s : Sec) : Chain s zero s
  | snoc {s m e : Sec} {a b : Ticks}
      (pre : Chain s a m) (ts : List Tag) (h : trace ts m = some (b,e)) :
      Chain s (plus a b) e

theorem chain_sound {p : PartialMachine} {b z f : Nat} (kit : Kit p b z f)
    {s e : Sec} {u : Ticks} (h : Chain s u e) :
    run0 p (ticks u b z f) (cfg s) = some (cfg e) := by
  induction h with
  | nil => simp [ticks,zero,run0]
  | snoc pre ts h ih =>
    rw [ticks_plus]
    exact join0 ih (trace_sound kit _ _ _ _ h)
end BB6Coverage.Agent1Raw134LdLate
