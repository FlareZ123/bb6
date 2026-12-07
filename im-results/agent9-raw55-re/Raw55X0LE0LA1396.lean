import Raw55X0LE0LASection
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55X0LE0LA1396
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent25Raw55Section

def table : PartialMachine := BB6.Agent25Raw55X0LE0LACommon.table1396
abbrev R := Ret table

/-- Stable gap-two prefix: a protected inner return transports through
    the arbitrary left tail and preserves the prefix. -/
theorem liftP {x y : List Bool} (hxy : R x y) : R (p x) (p y) := by
  obtain ⟨k,hk,h⟩ := hxy
  refine ⟨5+k+3,by omega,?_⟩
  intro L
  have h1 : run0 table 5 ⟨0,false::L,false::p x⟩ =
      some ⟨0,false::false::true::true::L,false::x⟩ := by rfl
  have h2 := h (false::true::true::L)
  have h3 : run0 table 3 ⟨4,false::true::true::L,y⟩ =
      some ⟨4,L,p y⟩ := by rfl
  exact join0 (join0 h1 h2) h3

theorem safe_p (n : Nat) (x : List Bool) (h : Safe R n x) :
    Safe R n (p x) :=
  safe_map R R p (fun _ _ hxy => liftP hxy) n x h

/-- Four outer frames of the recursive section. -/
def w0 (x : List Bool) : List Bool := [false,false,true,false,false,false,true,false,true,false,false,true,true,false,false] ++ x
def w1 (x : List Bool) : List Bool := [true,false,false,true,true,false,false,false,true,false,true,false,false,true,true,false,false] ++ x
def w2 (x : List Bool) : List Bool := [false,false,true,false,true,false,false,false,true,false,false,true,true,false,false,true,true,false,false] ++ x
def w3 (x : List Bool) : List Bool := [true,false,false,true,true,false,true,false,false,false,true,false,false,true,true,false,false,true,true,false,false] ++ x
def leftFrame : List Bool := [false,true,true,false,true,true,true,false,true,true,true,false,true,true,false,false,true,false,true,true,true]

theorem phase1 (x : List Bool) : R (w0 x) (w1 x) :=
  ⟨9,by decide,by intro L; rfl⟩

theorem phase2 (x : List Bool) : R (w1 x) (w2 x) :=
  ⟨37,by decide,by intro L; rfl⟩

theorem phase3 (x : List Bool) : R (w2 x) (w3 x) :=
  ⟨9,by decide,by intro L; rfl⟩

/-- The fourth outer return executes one arbitrary inner return.
    Its prefix and suffix are 43 and 37 primitive moves respectively.
    The opaque left tail is never inspected. -/
theorem phase4 {x y : List Bool} (hxy : R x y) :
    R (w3 x) (w0 (p (p y))) := by
  obtain ⟨k,hk,h⟩ := hxy
  refine ⟨43+k+37,by omega,?_⟩
  intro L
  have h1 : run0 table 43 ⟨0,false::L,false::w3 x⟩ =
      some ⟨0,false::(leftFrame++L),false::x⟩ := by rfl
  have h2 := h (leftFrame++L)
  have h3 : run0 table 37 ⟨4,leftFrame++L,y⟩ =
      some ⟨4,L,w0 (p (p y))⟩ := by rfl
  exact join0 (join0 h1 h2) h3

/-- A finite inner path of length n certifies 4*n outer returns. -/
theorem safe_w (n : Nat) (x : List Bool) (h : Safe R n x) :
    Safe R (4*n) (w0 x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨y,hxy,hy⟩ := h
    have hh := safe_p n _ (safe_p n _ hy)
    have hnext := ih (p (p y)) hh
    rw [show 4*(n+1)=4*n+4 by omega]
    exact ⟨w1 x,phase1 x,w2 x,phase2 x,w3 x,phase3 x,
      w0 (p (p y)),phase4 hxy,hnext⟩

/-- Finite entry paths connecting five seed words. The four non-root
    seeds form a cycle through the exact four-return wrapper. -/
def Path : Nat → List Bool → List Bool → Prop
  | 0,x,y => x=y
  | n+1,x,z => ∃ y, R x y ∧ Path n y z

theorem path_safe (a n : Nat) (x y : List Bool)
    (h : Path a x y) (hs : Safe R n y) : Safe R (a+n) x := by
  induction a generalizing x with
  | zero =>
    change x=y at h
    subst x
    simpa only [Nat.zero_add] using hs
  | succ a ih =>
    obtain ⟨z,hxz,hzy⟩ := h
    rw [show (a+1)+n=a+n+1 by omega]
    exact ⟨z,hxz,ih z hzy⟩

def s0 : List Bool := [true,false,false,true]
def s1 : List Bool := [false,false,true,false,true,false,false,true]
def s2 : List Bool := [false,false,true,false,false,true,false,true]
def s3 : List Bool := [false,false,true,false,false,false,true,false,true,false,true,false,false,false,true,false,false,false,true,false,true,false,false,true]
def s4 : List Bool := [true,false,false,true,true,false,false,false,true,false,true,false,false,true]

def e0_1 : List Bool := [false,false,true,false,false,false,true,false,true,false,false,true]
def e0_2 : List Bool := [true,false,false,true,true,false,false,false,true,false,true,false,false,true]
def e0_3 : List Bool := [false,false,true,false,true,false,false,false,true,false,false,true,true,false,false,true]
def e0_4 : List Bool := [true,false,false,true,true,false,true,false,false,false,true,false,false,true,true,false,false,true]
theorem entry0 : Path 5 s0 (w0 s1) :=
  ⟨e0_1,⟨35,by decide,by intro L; rfl⟩,
    e0_2,⟨9,by decide,by intro L; rfl⟩,
    e0_3,⟨37,by decide,by intro L; rfl⟩,
    e0_4,⟨9,by decide,by intro L; rfl⟩,
    (w0 s1),⟨73,by decide,by intro L; rfl⟩,rfl⟩

def e1_1 : List Bool := [true,false,false,true,true,false,true,false,false,true]
def e1_2 : List Bool := [false,false,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true]
def e1_3 : List Bool := [true,false,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true]
def e1_4 : List Bool := [false,false,true,false,true,false,false,false,true,false,false,true,true,false,false,true,true,false,true,false,false,true]
def e1_5 : List Bool := [true,false,false,true,true,false,true,false,false,false,true,false,false,true,true,false,false,true,true,false,true,false,false,true]
theorem entry1 : Path 6 s1 (w0 (p (s2))) :=
  ⟨e1_1,⟨9,by decide,by intro L; rfl⟩,
    e1_2,⟨63,by decide,by intro L; rfl⟩,
    e1_3,⟨9,by decide,by intro L; rfl⟩,
    e1_4,⟨37,by decide,by intro L; rfl⟩,
    e1_5,⟨9,by decide,by intro L; rfl⟩,
    (w0 (p (s2))),⟨89,by decide,by intro L; rfl⟩,rfl⟩

def e2_1 : List Bool := [true,false,false,true,true,false,false,true,false,true]
def e2_2 : List Bool := [false,false,true,false,false,false,false,true,false,false,false,true,false,true,false,false,true]
def e2_3 : List Bool := [true,false,false,true,true,false,false,false,false,true,false,false,false,true,false,true,false,false,true]
def e2_4 : List Bool := [false,false,true,false,true,false,false,true,false,false,false,true,false,false,false,true,false,true,false,false,true]
def e2_5 : List Bool := [true,false,false,true,true,false,true,false,false,true,false,false,false,true,false,false,false,true,false,true,false,false,true]
def e2_6 : List Bool := [false,false,true,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,false,true,false,true,false,false,true]
def e2_7 : List Bool := [true,false,false,true,true,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,false,true,false,true,false,false,true]
def e2_8 : List Bool := [false,false,true,false,true,false,false,false,true,false,false,true,true,false,false,true,false,true,false,false,true,false,false,true,false,true,false,false,true]
def e2_9 : List Bool := [true,false,false,true,true,false,true,false,false,false,true,false,false,true,true,false,false,true,false,true,false,false,true,false,false,true,false,true,false,false,true]
theorem entry2 : Path 10 s2 (w0 (s3)) :=
  ⟨e2_1,⟨9,by decide,by intro L; rfl⟩,
    e2_2,⟨53,by decide,by intro L; rfl⟩,
    e2_3,⟨9,by decide,by intro L; rfl⟩,
    e2_4,⟨45,by decide,by intro L; rfl⟩,
    e2_5,⟨9,by decide,by intro L; rfl⟩,
    e2_6,⟨63,by decide,by intro L; rfl⟩,
    e2_7,⟨9,by decide,by intro L; rfl⟩,
    e2_8,⟨37,by decide,by intro L; rfl⟩,
    e2_9,⟨9,by decide,by intro L; rfl⟩,
    (w0 (s3)),⟨125,by decide,by intro L; rfl⟩,rfl⟩

def e3_1 : List Bool := [true,false,false,true,true,false,false,false,true,false,true,false,true,false,false,false,true,false,false,false,true,false,true,false,false,true]
def e3_2 : List Bool := [false,false,true,false,true,false,false,false,true,false,false,true,true,false,true,false,false,false,true,false,false,false,true,false,true,false,false,true]
def e3_3 : List Bool := [true,false,false,true,true,false,true,false,false,false,true,false,false,true,true,false,true,false,false,false,true,false,false,false,true,false,true,false,false,true]
theorem entry3 : Path 4 s3 (w0 (p (s4))) :=
  ⟨e3_1,⟨9,by decide,by intro L; rfl⟩,
    e3_2,⟨37,by decide,by intro L; rfl⟩,
    e3_3,⟨9,by decide,by intro L; rfl⟩,
    (w0 (p (s4))),⟨89,by decide,by intro L; rfl⟩,rfl⟩

def e4_1 : List Bool := [false,false,true,false,true,false,false,false,true,false,false,true,true,false,false,true]
def e4_2 : List Bool := [true,false,false,true,true,false,true,false,false,false,true,false,false,true,true,false,false,true]
theorem entry4 : Path 3 s4 (w0 (s1)) :=
  ⟨e4_1,⟨37,by decide,by intro L; rfl⟩,
    e4_2,⟨9,by decide,by intro L; rfl⟩,
    (w0 (s1)),⟨73,by decide,by intro L; rfl⟩,rfl⟩

/-- Simultaneous induction on requested path length. Every dependency
    is at the smaller induction index, so the seed cycle is not a
    circular proof. No trajectory sampling is used for this theorem. -/
theorem all_seeds (n : Nat) :
    Safe R n s0 ∧ Safe R n s1 ∧ Safe R n s2 ∧ Safe R n s3 ∧ Safe R n s4 := by
  induction n with
  | zero => exact ⟨trivial,trivial,trivial,trivial,trivial⟩
  | succ n ih =>
    rcases ih with ⟨h0,h1,h2,h3,h4⟩
    have h0w := safe_w n _ h1
    have h1w := safe_w n _ (safe_p n _ h2)
    have h2w := safe_w n _ h3
    have h3w := safe_w n _ (safe_p n _ h4)
    have h4w := safe_w n _ h1
    have h0' := path_safe 5 (4*n) _ _ entry0 h0w
    have h1' := path_safe 6 (4*n) _ _ entry1 h1w
    have h2' := path_safe 10 (4*n) _ _ entry2 h2w
    have h3' := path_safe 4 (4*n) _ _ entry3 h3w
    have h4' := path_safe 3 (4*n) _ _ entry4 h4w
    exact ⟨safe_mono R _ _ _ (by omega) h0',
      safe_mono R _ _ _ (by omega) h1',
      safe_mono R _ _ _ (by omega) h2',
      safe_mono R _ _ _ (by omega) h3',
      safe_mono R _ _ _ (by omega) h4'⟩

theorem seed : run0 table 10 ⟨0,[],[]⟩ = some (frame s0) := by rfl

theorem safe_seed (n : Nat) : Safe R n s0 := (all_seeds n).1

#print axioms phase4
#print axioms safe_w
#print axioms all_seeds
#print axioms seed

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_safe table (by rfl) (by rfl) 10 s0 seed safe_seed m hm

open BB6.Agent13BlankDelay

theorem weighted_codes : Cover (WeightedBound 0) table :=
  Cover.leaf _ (fun m hm => weighted_never 0 m (never m hm))

#print axioms never
#print axioms weighted_codes
end BB6.Agent9Raw55X0LE0LA1396
