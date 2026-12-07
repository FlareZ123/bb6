import Raw55X0LE0LASection
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent25Raw55X0LE0LA1333
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent25Raw55Section

def table : PartialMachine := BB6.Agent25Raw55X0LE0LACommon.table1333
abbrev R := Ret table

/-- F begins at the first zero of the suffix word, and returns E
    onto its untouched left tail. This is a second exact core. -/
def F (x y : List Bool) : Prop :=
  ∃ k : Nat, 0 < k ∧ ∀ L : List Bool,
    run0 table k ⟨5,false::L,x⟩ = some ⟨4,L,y⟩

def oo (x : List Bool) := one (one x)
def po (x : List Bool) := p (one x)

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

theorem fromF {x y : List Bool} (hxy : F x y) : R (one x) (p y) := by
  obtain ⟨k,hk,h⟩ := hxy
  refine ⟨3+k+3,by omega,?_⟩
  intro L
  have h1 : run0 table 3 ⟨0,false::L,false::one x⟩ =
      some ⟨5,false::false::true::true::L,x⟩ := by rfl
  have h2 := h (false::true::true::L)
  have h3 : run0 table 3 ⟨4,false::true::true::L,y⟩ =
      some ⟨4,L,p y⟩ := by rfl
  exact join0 (join0 h1 h2) h3

theorem liftOO {x y : List Bool} (hxy : F x y) : F (oo x) (oo y) := by
  obtain ⟨k,hk,h⟩ := hxy
  refine ⟨4+k+4,by omega,?_⟩
  intro L
  have h1 : run0 table 4 ⟨5,false::L,oo x⟩ =
      some ⟨5,false::false::true::false::true::L,x⟩ := by rfl
  have h2 := h (false::true::false::true::L)
  have h3 : run0 table 4 ⟨4,false::true::false::true::L,y⟩ =
      some ⟨4,L,oo y⟩ := by rfl
  exact join0 (join0 h1 h2) h3

theorem liftPO {x y : List Bool} (hxy : F x y) : F (po x) (po y) := by
  obtain ⟨k,hk,h⟩ := hxy
  refine ⟨5+k+5,by omega,?_⟩
  intro L
  have h1 : run0 table 5 ⟨5,false::L,po x⟩ =
      some ⟨5,false::false::true::false::true::true::L,x⟩ := by rfl
  have h2 := h (false::true::false::true::true::L)
  have h3 : run0 table 5 ⟨4,false::true::false::true::true::L,y⟩ =
      some ⟨4,L,po y⟩ := by rfl
  exact join0 (join0 h1 h2) h3

theorem lift14 {x y : List Bool} (hxy : F x y) :
    F (one (four x)) (three (p y)) := by
  obtain ⟨k,hk,h⟩ := hxy
  refine ⟨17+k+7,by omega,?_⟩
  intro L
  have h1 : run0 table 17 ⟨5,false::L,one (four x)⟩ =
      some ⟨5,false::false::true::true::false::true::true::true::L,x⟩ := by rfl
  have h2 := h (false::true::true::false::true::true::true::L)
  have h3 : run0 table 7 ⟨4,false::true::true::false::true::true::true::L,y⟩ =
      some ⟨4,L,three (p y)⟩ := by rfl
  exact join0 (join0 h1 h2) h3

theorem term132 (x : List Bool) :
    F (one (three (p x))) (four (p (one x))) :=
  ⟨27,by decide,by intro L; rfl⟩

theorem term4 (x : List Bool) :
    R (four x) (one (p (one x))) :=
  ⟨9,by decide,by intro L; rfl⟩

def endWord : List Bool := [false,true]

theorem f_end : F endWord (four (one endWord)) :=
  ⟨29,by decide,by intro L; rfl⟩

theorem f_one_end : F (one endWord) (oo (one endWord)) :=
  ⟨19,by decide,by intro L; rfl⟩

def wrap (f : List Bool → List Bool) : Nat → List Bool → List Bool
  | 0,x => x
  | n+1,x => f (wrap f n x)

theorem wrap_snoc (f : List Bool → List Bool) (n : Nat) (x : List Bool) :
    wrap f n (f x) = wrap f (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wrap,ih]

theorem one_wrap (n : Nat) (x : List Bool) :
    one (wrap oo n x) = wrap oo n (one x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change one (one (one (wrap oo n x))) =
      one (one (wrap oo n (one x)))
    rw [ih]

theorem f_oo (n : Nat) {x y : List Bool} (h : F x y) :
    F (wrap oo n x) (wrap oo n y) := by
  induction n with
  | zero => exact h
  | succ n ih => exact liftOO ih

theorem f_po (n : Nat) {x y : List Bool} (h : F x y) :
    F (wrap po n x) (wrap po n y) := by
  induction n with
  | zero => exact h
  | succ n ih => exact liftPO ih

theorem f_odd (j : Nat) :
    F (wrap oo j (one endWord)) (wrap oo (j+1) (one endWord)) := by
  have h := f_oo j f_one_end
  rw [wrap_snoc] at h
  exact h

theorem ret_even (n : Nat) {x y : List Bool} (h : F (one x) y) :
    R (wrap oo (n+1) x) (p (wrap oo n y)) := by
  have hR := fromF (f_oo n h)
  rw [one_wrap] at hR
  change R (wrap oo n (oo x)) (p (wrap oo n y)) at hR
  rw [wrap_snoc] at hR
  exact hR

theorem ret_odd (n : Nat) {x y : List Bool} (h : F x y) :
    R (wrap oo n (one x)) (p (wrap oo n y)) := by
  have hR := fromF (f_oo n h)
  rw [one_wrap] at hR
  exact hR

/-- Each abstract edge drops a certified gap-two prefix. The
    prefix is restored through liftP in the original run. -/
def Jump : Nat → List Bool → List Bool → Prop
  | 0,x,y => x=y
  | n+1,x,z => ∃ k y, R x (wrap p k y) ∧ Jump n y z

theorem jump_append (a b : Nat) (x y z : List Bool)
    (hx : Jump a x y) (hy : Jump b y z) : Jump (a+b) x z := by
  induction a generalizing x with
  | zero =>
    change x=y at hx
    subst x
    simpa only [Nat.zero_add] using hy
  | succ a ih =>
    obtain ⟨k,u,hu,hrest⟩ := hx
    rw [show (a+1)+b=a+b+1 by omega]
    exact ⟨k,u,hu,ih u hrest⟩

theorem safe_p (n : Nat) (x : List Bool) (h : Safe R n x) :
    Safe R n (p x) :=
  safe_map R R p (fun _ _ hxy => liftP hxy) n x h

theorem safe_wrap_p (k n : Nat) (x : List Bool) (h : Safe R n x) :
    Safe R n (wrap p k x) := by
  induction k with
  | zero => exact h
  | succ k ih => exact safe_p n _ ih

theorem safe_jump (a n : Nat) (x y : List Bool)
    (h : Jump a x y) (hs : Safe R n y) : Safe R (a+n) x := by
  induction a generalizing x with
  | zero =>
    change x=y at h
    subst x
    simpa only [Nat.zero_add] using hs
  | succ a ih =>
    obtain ⟨k,u,hu,hrest⟩ := h
    have hh := safe_wrap_p k (a+n) u (ih u hrest)
    rw [show (a+1)+n=a+n+1 by omega]
    exact ⟨wrap p k u,hu,hh⟩

def V (j : Nat) := wrap po j (wrap oo j (one endWord))
def W (j : Nat) := wrap po j (wrap oo (j+1) (one endWord))

theorem fV (j : Nat) : F (V j) (W j) := f_po j (f_odd j)

theorem init_pair (n : Nat) :
    Jump 2 (wrap oo (n+1) endWord)
      (wrap oo (n+1) (four (one endWord))) := by
  have h1 := ret_even n f_one_end
  rw [wrap_snoc] at h1
  have h2 := ret_odd (n+1) f_end
  exact ⟨1,wrap oo (n+1) (one endWord),h1,
    1,wrap oo (n+1) (four (one endWord)),h2,rfl⟩

/-- Four leading gap-one symbols are consumed while the structured
    suffix index increases by one. -/
theorem pair_step (a j : Nat) :
    Jump 2 (wrap oo (a+2) (four (V j)))
      (wrap oo a (four (V (j+1)))) := by
  have h1 := ret_even (a+1) (lift14 (fV j))
  have h2 := ret_even a (term132 (W j))
  exact ⟨1,wrap oo (a+1) (three (p (W j))),h1,
    1,wrap oo a (four (V (j+1))),h2,rfl⟩

theorem pair_sweep (k j : Nat) :
    Jump (2*k) (wrap oo (2*k) (four (V j))) (four (V (j+k))) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have h1 := pair_step (2*k) j
    have h2 := ih (j+1)
    rw [show j+1+k=j+(k+1) by omega] at h2
    have hh := jump_append _ _ _ _ _ h1 h2
    rw [show 2*(k+1)=2*k+2 by omega]
    rw [Nat.add_comm 2 (2*k)] at hh
    exact hh

theorem post_pair (j : Nat) : Jump 2 (four (V j)) (one (W j)) :=
  ⟨0,one (p (one (V j))),term4 (V j),
    2,one (W j),fromF (liftPO (fV j)),rfl⟩

/-- Removing one PO packet adds two gap-one symbols. -/
theorem reduce_packets (k j : Nat) :
    Jump k (one (wrap po k (wrap oo j (one endWord))))
      (wrap oo (j+k+1) endWord) := by
  induction k generalizing j with
  | zero =>
    change one (wrap oo j (one endWord)) = wrap oo (j+1) endWord
    rw [one_wrap]
    exact wrap_snoc oo j endWord
  | succ k ih =>
    have hR := fromF (f_po (k+1) (f_odd j))
    have h2 := ih (j+1)
    rw [show j+1+k+1=j+(k+1)+1 by omega] at h2
    exact ⟨2,one (wrap po k (wrap oo (j+1) (one endWord))),hR,h2⟩

def epochWord (k : Nat) := wrap oo (2*k) endWord

/-- One complete epoch advances the number of gap-one symbols by
    four, for every positive k. It has exactly 3*k+4 section returns. -/
theorem epoch (k : Nat) (hk : 0<k) :
    Jump (3*k+4) (epochWord k) (epochWord (k+1)) := by
  have h1 := init_pair (2*k-1)
  rw [show 2*k-1+1=2*k by omega] at h1
  have h2 : Jump (2*k) (wrap oo (2*k) (four (V 0))) (four (V k)) := by
    simpa only [Nat.zero_add] using pair_sweep k 0
  have h12 := jump_append _ _ _ _ _ h1 h2
  have h123 := jump_append _ _ _ _ _ h12 (post_pair k)
  have h4 := reduce_packets k (k+1)
  have hh := jump_append _ _ _ _ _ h123 h4
  rw [show 2+2*k+2+k=3*k+4 by omega,
      show k+1+k+1=2*(k+1) by omega] at hh
  exact hh

theorem safe_epoch (n k : Nat) (hk : 0<k) : Safe R n (epochWord k) := by
  induction n generalizing k with
  | zero => trivial
  | succ n ih =>
    have hh := safe_jump _ n _ _ (epoch k hk) (ih (k+1) (by omega))
    exact safe_mono R _ _ _ (by omega) hh

def seedWord : List Bool := wrap p 3 (epochWord 1)

theorem seed : run0 table 108 ⟨0,[],[]⟩ = some (frame seedWord) := by rfl

theorem safe_seed (n : Nat) : Safe R n seedWord :=
  safe_wrap_p 3 n _ (safe_epoch n 1 (by decide))

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_safe table (by rfl) (by rfl) 108 seedWord seed safe_seed m hm

#print axioms epoch
#print axioms safe_epoch
#print axioms never
end BB6.Agent25Raw55X0LE0LA1333
