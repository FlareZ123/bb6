import Raw55X0LE0LACommon
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent25Raw55X0LE0LA1325
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := BB6.Agent25Raw55X0LE0LACommon.table1325

/-- A return core stops in E exactly one cell left of the original A
    head, without reading the arbitrary left tail. Both section words
    have an initial zero, which is omitted from the parameters. -/
def Ret (x y : List Bool) : Prop :=
  ∃ k : Nat, 0 < k ∧ ∀ L : List Bool,
    run0 table k ⟨0,false::L,false::x⟩ = some ⟨4,L,y⟩

/-- Insert one gap of length two before a section word. -/
def p (x : List Bool) : List Bool := false::true::false::x

def a (x : List Bool) : List Bool := false::false::false::false::false::false::false::false::false::false::false::true::false::x
def b (x : List Bool) : List Bool := true::false::false::true::false::false::false::false::false::false::false::false::false::true::false::x
def c (x : List Bool) : List Bool := false::false::false::false::true::false::false::true::false::false::false::false::true::false::x
def d (x : List Bool) : List Bool := true::false::false::true::false::false::true::false::false::true::false::false::false::false::true::false::x

theorem liftP {x y : List Bool} (hxy : Ret x y) : Ret (p x) (p y) := by
  obtain ⟨k,hk,h⟩ := hxy
  refine ⟨5+k+3,by omega,?_⟩
  intro L
  have h1 : run0 table 5 ⟨0,false::L,false::p x⟩ =
      some ⟨0,false::false::true::true::L,false::x⟩ := by rfl
  have h2 := h (false::true::true::L)
  have h3 : run0 table 3 ⟨4,false::true::true::L,y⟩ =
      some ⟨4,L,p y⟩ := by rfl
  exact join0 (join0 h1 h2) h3

theorem phaseA (x : List Bool) : Ret (a x) (b x) :=
  ⟨9,by decide,by intro L; rfl⟩

theorem phaseB (x : List Bool) : Ret (b x) (p (c x)) :=
  ⟨23,by decide,by intro L; rfl⟩

theorem phaseC (x : List Bool) : Ret (c x) (d x) :=
  ⟨9,by decide,by intro L; rfl⟩

/-- Fourth phase delegates the remaining suffix to one complete core
    return, then transfers its result back through a fixed packet. -/
theorem phaseD {x y : List Bool} (hxy : Ret x y) :
    Ret (d x) (p (a y)) := by
  obtain ⟨k,hk,h⟩ := hxy
  refine ⟨18+k+16,by omega,?_⟩
  intro L
  have h1 : run0 table 18 ⟨0,false::L,false::d x⟩ =
      some ⟨0,false::false::true::true::true::true::true::true::true::true::true::true::true::true::false::true::true::L,false::x⟩ := by rfl
  have h2 := h (false::true::true::true::true::true::true::true::true::true::true::true::true::false::true::true::L)
  have h3 : run0 table 16 ⟨4,false::true::true::true::true::true::true::true::true::true::true::true::true::false::true::true::L,y⟩ =
      some ⟨4,L,p (a y)⟩ := by rfl
  exact join0 (join0 h1 h2) h3

/-- A finite sequence of positive-cost returns, with no bound on
    primitive time or section-word length. -/
def Safe : Nat → List Bool → Prop
  | 0,_ => True
  | n+1,x => ∃ y, Ret x y ∧ Safe n y

theorem safe_prefix (n : Nat) (x : List Bool) (h : Safe n x) :
    Safe n (p x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨y,hxy,hy⟩ := h
    exact ⟨p y,liftP hxy,ih y hy⟩

theorem safe_mono (m n : Nat) (x : List Bool)
    (hle : n ≤ m) (h : Safe m x) : Safe n x := by
  induction m generalizing n x with
  | zero =>
    cases n with
    | zero => trivial
    | succ n => omega
  | succ m ih =>
    cases n with
    | zero => trivial
    | succ n =>
      obtain ⟨y,hxy,hy⟩ := h
      exact ⟨y,hxy,ih n y (by omega) hy⟩

/-- Each suffix return licenses four outer returns. Two new gap-two
    packets are accumulated before the next cycle. This is a
    finite-path amplification, not an assumed infinite invariant. -/
theorem safe_cycles (n : Nat) (x : List Bool) (h : Safe n x) :
    Safe (4*n) (a x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨y,hxy,hy⟩ := h
    have hh := safe_prefix (4*n) (p (a y))
      (safe_prefix (4*n) (a y) (ih y hy))
    rw [show 4*(n+1)=4*n+4 by omega]
    refine ⟨b x,phaseA x,?_⟩
    refine ⟨p (c x),phaseB x,?_⟩
    refine ⟨p (d x),liftP (phaseC x),?_⟩
    exact ⟨p (p (a y)),liftP (phaseD hxy),hh⟩

def r0 : List Bool := [false,false,false,false,true,false,false,true]
def r1 : List Bool := [true,false,false,true,false,false,true,false,false,true]
def r2 : List Bool := [false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true]
def r3 : List Bool := [false,true,false,true,false,false,true,false,false,false,false,false,false,false,false,true,false,false,true]
def r4 : List Bool := [false,true,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true]
def r5 : List Bool := [false,true,false,false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true]
theorem base0 : Ret r0 r1 := ⟨9,by decide,by intro L; rfl⟩
theorem base1 : Ret r1 r2 := ⟨35,by decide,by intro L; rfl⟩
theorem base2 : Ret r2 r3 := ⟨17,by decide,by intro L; rfl⟩
theorem base3 : Ret r3 r4 := ⟨31,by decide,by intro L; rfl⟩
theorem base4 : Ret r4 r5 := ⟨25,by decide,by intro L; rfl⟩
theorem base5 : Ret r5 (p (p (p (a r0)))) :=
  ⟨65,by decide,by intro L; rfl⟩

/-- The six-return seed reaches its own nested copy. Induction
    amplifies a finite n-return witness to 4*n+6 returns. -/
theorem safe_r0 (n : Nat) : Safe n r0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have h3 : Safe (4*n) (p (p (p (a r0)))) :=
      safe_prefix _ _ (safe_prefix _ _ (safe_prefix _ _ (safe_cycles n r0 ih)))
    have h6 : Safe (4*n+6) r0 :=
      ⟨r1,base0,r2,base1,r3,base2,r4,base3,r5,base4,
        p (p (p (a r0))),base5,h3⟩
    exact safe_mono _ _ _ (by omega) h6

def seedWord : List Bool := [true,false,false,true]
def frame (x : List Bool) : Z0 := ⟨0,[],false::x⟩

theorem seed : run0 table 10 ⟨0,[],[]⟩ = some (frame seedWord) := by rfl

theorem seed_ret : Ret seedWord (p r0) :=
  ⟨23,by decide,by intro L; rfl⟩

theorem safe_seed (n : Nat) : Safe (n+1) seedWord :=
  ⟨p r0,seed_ret,safe_prefix n r0 (safe_r0 n)⟩

theorem ret_run {x y : List Bool} (hxy : Ret x y) :
    ∃ k, 0 < k ∧ run0 table k (frame x) = some (frame y) := by
  obtain ⟨k,hk,h⟩ := hxy
  have h1 : run0 table k (frame x) = some ⟨4,[],y⟩ := by
    cases k with
    | zero => omega
    | succ k => exact h []
  have h2 : run0 table 1 ⟨4,[],y⟩ = some (frame y) := by rfl
  exact ⟨k+1,by omega,join0 h1 h2⟩

theorem safe_run (n : Nat) (x : List Bool) (h : Safe n x) :
    ∃ t, n ≤ t ∧ ∃ y, run0 table t (frame x) = some (frame y) := by
  induction n generalizing x with
  | zero => exact ⟨0,by omega,x,rfl⟩
  | succ n ih =>
    obtain ⟨y,hxy,hy⟩ := h
    obtain ⟨k,hk,hr⟩ := ret_run hxy
    obtain ⟨t,ht,z,hz⟩ := ih y hy
    exact ⟨k+t,by omega,z,join0 hr hz⟩

open BB6Coverage.Agent50Zipper

/-- Every completion of the exact one-hole table is nonhalting. -/
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,ht,y,hr⟩ := safe_run (n+1) seedWord (safe_seed n)
  have hh := join0 seed hr
  have hz : (zrun table (10+t) BB6Coverage.Agent31Pump.start).map project =
      some (frame y) :=
    (run_project table (10+t) BB6Coverage.Agent31Pump.start).trans hh
  cases h : zrun table (10+t) BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm (10+t) BB6Coverage.Agent31Pump.start z h
    rw [start_embed] at H
    rw [show 10+t=n+(10+t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none =>
      change (run m n blank).bind (run m (10+t-n)) = some (embed z) at H
      rw [he] at H
      contradiction
    | some c => rfl

#print axioms safe_cycles
#print axioms safe_r0
#print axioms never
end BB6.Agent25Raw55X0LE0LA1325
