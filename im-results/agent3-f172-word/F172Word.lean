import Std

namespace BB6.Agent3F172
abbrev Ray := Nat → Bool
def blank : Ray := fun _ => false
def cons (b : Bool) (r : Ray) : Ray
  | 0 => b
  | n+1 => r n
def tail (r : Ray) : Ray := fun n => r (n+1)
def pair (a b : Bool) (r : Ray) : Ray := cons a (cons b r)
@[simp] theorem cons_blank : cons false blank = blank := by funext n; cases n <;> rfl
structure C where
  q : Fin 6
  l : Ray
  r : Ray

def table (q : Fin 6) (b : Bool) : Option (Bool × Bool × Fin 6) :=
  match q.val,b with
  | 0,false => some (true,true,1)
  | 0,true => some (true,false,3)
  | 1,false => some (true,true,2)
  | 1,true => some (false,true,2)
  | 2,false => some (true,false,3)
  | 2,true => some (true,true,1)
  | 3,false => some (true,false,5)
  | 3,true => some (false,false,4)
  | 4,false => some (false,false,0)
  | 4,true => some (true,false,4)
  | 5,false => none
  | 5,true => some (true,false,1)
  | _,_ => none

def step (c : C) : Option C :=
  (table c.q (c.r 0)).map fun (w,d,q) =>
    if d then ⟨q,cons w c.l,tail c.r⟩
    else ⟨q,tail c.l,cons (c.l 0) (cons w (tail c.r))⟩
def run : Nat → C → Option C
  | 0,c => some c
  | n+1,c => (step c).bind (run n)
theorem run_add (n k : Nat) (c : C) : run (n+k) c = (run n c).bind (run k) := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [run]
    cases step c with
    | none => rfl
    | some t => exact ih t

def Reach (c d : C) : Prop := ∃ n, run n c = some d
def Plus (c d : C) : Prop := ∃ n, 0 < n ∧ run n c = some d
theorem Reach.refl (c : C) : Reach c c := ⟨0,rfl⟩
theorem Reach.trans {c d e : C} (h : Reach c d) (g : Reach d e) : Reach c e := by
  obtain ⟨n,hn⟩ := h; obtain ⟨k,hk⟩ := g
  exact ⟨n+k, by rw [run_add,hn]; exact hk⟩
theorem Plus.reach {c d : C} (h : Plus c d) : Reach c d := by
  obtain ⟨n,_,hn⟩ := h; exact ⟨n,hn⟩
theorem Plus.thenReach {c d e : C} (h : Plus c d) (g : Reach d e) : Plus c e := by
  obtain ⟨n,hn,h⟩ := h; obtain ⟨k,hk⟩ := g
  exact ⟨n+k, by omega, by rw [run_add,h]; exact hk⟩

def encR : List Bool → Ray → Ray
  | [], r => r
  | b::bs, r => pair b true (encR bs r)
def encL : List Bool → Ray → Ray
  | [], l => l
  | b::bs, l => pair true b (encL bs l)
def E (l : Ray) (b : Bool) (r : Ray) : C := ⟨4,l,pair b true r⟩
def B (l r : Ray) : C := ⟨1,l,r⟩
def Phase (z : Ray) : C := ⟨4,blank,cons false z⟩

-- Arbitrary hidden rays are preserved; these are primitive identities.
theorem e_one (a : Bool) (l r : Ray) :
    run 2 (E (pair true a l) true r) = some (E l a (pair true true r)) := rfl

theorem e_clear (a : Bool) (l r : Ray) :
    run 4 (E (pair true true (pair true a l)) false r) =
      some (E l a (pair false true (pair false true r))) := rfl

theorem e_turn (a : Bool) (l r : Ray) :
    run 4 (E (pair true false (pair true a l)) false r) =
      some (B l (pair a true (pair true true (pair false true r)))) := rfl

theorem e_left0 (r : Ray) : run 2 (E blank false r) =
    some (B (pair true false blank) (pair false true r)) := by
  change some (B (cons true blank) (pair false true r)) = _
  simp only [pair,cons_blank]

theorem e_left1 (r : Ray) : run 1 (E blank true r) =
    some (Phase (pair true true r)) := rfl

theorem e_leftclear (r : Ray) : run 3 (E (pair true true blank) false r) =
    some (Phase (pair false true (pair false true r))) := rfl

theorem e_halt (r : Ray) : run 3 (E (pair true false blank) false r) =
    some ⟨5,blank,cons false (pair true true (pair false true r))⟩ := rfl

theorem halt_step (r : Ray) : step ⟨5,blank,cons false r⟩ = none := rfl

theorem b_pair (b : Bool) (l r : Ray) :
    run 2 (B l (pair b true r)) = some (B (pair true (!b) l) r) := by cases b <;> rfl

theorem b_end (a : Bool) (l : Ray) :
    run 4 (B (pair true a l) blank) = some (E l a (pair false true blank)) := rfl

-- A sweep of arbitrary length. Accumulator list is reversed in physical order.
def flipPush : List Bool → List Bool → List Bool
  | l, [] => l
  | l, b::bs => flipPush ((!b)::l) bs

theorem sweep (l bs : List Bool) (lt rt : Ray) :
    run (2*bs.length) (B (encL l lt) (encR bs rt)) =
      some (B (encL (flipPush l bs) lt) rt) := by
  induction bs generalizing l with
  | nil => rfl
  | cons b bs ih =>
    rw [show 2*(b::bs).length=2+2*bs.length by simp; omega,run_add]
    change (run 2 (B (encL l lt) (pair b true (encR bs rt)))).bind (run (2*bs.length)) = _
    rw [b_pair]
    exact ih ((!b)::l)

-- After changing parity, one previous odd bit is pending: the next zero
-- toggles it. The remaining left ray is unconstrained.
def PC (l : Ray) (c : Bool) (r : Ray) : C :=
  ⟨2,pair false true (pair c true l),r⟩

theorem phase_one (c : Bool) (l r : Ray) :
    run 2 (PC l c (pair true true r)) = some (PC (pair c true l) false r) := rfl

theorem phase_zero (c : Bool) (l r : Ray) :
    run 8 (PC l c (pair false true r)) = some (PC (pair (!c) true l) false r) := by cases c <;> rfl

theorem phase_start1 (r : Ray) :
    run 5 (Phase (pair true true r)) = some (PC blank true r) := rfl

theorem phase_start0 (r : Ray) :
    run 13 (Phase (pair false true r)) = some (PC (pair true true blank) true r) := rfl

theorem phase_end (c : Bool) (l : Ray) :
    run 11 (PC l c blank) = some (E (cons true (pair (!c) true l)) false (pair false true blank)) := by
  cases c <;> rfl

-- A list of variable bits left of the head, in nearest-first order.
def secCfg (l : List Bool) (b : Bool) (r : List Bool) : C :=
  E (encL l blank) b (encR r blank)
inductive Exit where
  | turn (l : List Bool) (b : Bool) (r : List Bool)
  | phase (b : Bool) (r : List Bool)
  | halt (r : List Bool)
  deriving Repr, DecidableEq

def exitConfig : Exit → C
  | .turn l b r => B (encL l blank) (encR (b::r) blank)
  | .phase b r => Phase (encR (b::r) blank)
  | .halt r => ⟨5,blank,cons false (pair true true (pair false true (encR r blank)))⟩

def scan : List Bool → Bool → List Bool → Exit
  | [],false,r => .turn [false] false r
  | [],true,r => .phase true r
  | a::as,true,r => scan as a (true::r)
  | [a],false,r => if a then .phase false (false::r) else .halt r
  | a::c::as,false,r => if a then scan as c (false::false::r) else .turn as c (true::false::r)

theorem scan_correct (l : List Bool) (b : Bool) (r : List Bool) :
    Plus (secCfg l b r) (exitConfig (scan l b r)) := by
  cases l with
  | nil =>
    cases b
    · exact ⟨2,by decide,e_left0 _⟩
    · exact ⟨1,by decide,e_left1 _⟩
  | cons a as =>
    cases b with
    | true =>
      simp only [scan]
      exact Plus.thenReach ⟨2,by decide,e_one a _ _⟩ (scan_correct as a (true::r)).reach
    | false =>
      cases as with
      | nil =>
        cases a
        · exact ⟨3,by decide,e_halt _⟩
        · exact ⟨3,by decide,e_leftclear _⟩
      | cons c cs =>
        cases a
        · exact ⟨4,by decide,e_turn c _ _⟩
        · simp only [scan,ite_true]
          exact Plus.thenReach ⟨4,by decide,e_clear c _ _⟩ (scan_correct cs c (false::false::r)).reach
termination_by l.length

def finishRight (l : List Bool) (b : Bool) : List Bool → List Bool × Bool
  | [] => (l,!b)
  | c::cs => finishRight ((!b)::l) c cs

theorem returnRight (l : List Bool) (b : Bool) (r : List Bool) :
    Plus (exitConfig (.turn l b r))
      (secCfg (finishRight l b r).1 (finishRight l b r).2 [false]) := by
  induction r generalizing l b with
  | nil =>
    exact Plus.thenReach ⟨2,by decide,b_pair b _ _⟩ ⟨4,b_end (!b) _⟩
  | cons c cs ih =>
    exact Plus.thenReach ⟨2,by decide,b_pair b _ _⟩ (ih ((!b)::l) c).reach

theorem cons_encR (l : List Bool) : cons true (encR l blank) = encL (l ++ [false]) blank := by
  induction l with
  | nil => simp [encR,encL,pair]
  | cons b bs ih =>
    change pair true b (cons true (encR bs blank)) = pair true b (encL (bs ++ [false]) blank)
    rw [ih]

def finishPhase (l : List Bool) (c : Bool) : List Bool → List Bool × Bool
  | [] => ((!c)::l ++ [false],false)
  | b::bs => finishPhase ((if b then c else !c)::l) false bs

theorem drainPhase (l : List Bool) (c : Bool) (r : List Bool) :
    Plus (PC (encR l blank) c (encR r blank))
      (secCfg (finishPhase l c r).1 (finishPhase l c r).2 [false]) := by
  induction r generalizing l c with
  | nil =>
    refine ⟨11,by decide,?_⟩
    change run 11 (PC (encR l blank) c blank) = _
    rw [phase_end]
    change some (E (pair true (!c) (cons true (encR l blank))) false (pair false true blank)) =
      some (E (pair true (!c) (encL (l ++ [false]) blank)) false (pair false true blank))
    rw [cons_encR]
  | cons b bs ih =>
    cases b with
    | false =>
      exact Plus.thenReach ⟨8,by decide,phase_zero c _ _⟩ (ih ((!c)::l) false).reach
    | true =>
      exact Plus.thenReach ⟨2,by decide,phase_one c _ _⟩ (ih (c::l) false).reach

def phaseResult (b : Bool) (r : List Bool) := finishPhase (if b then [] else [true]) true r

theorem returnPhase (b : Bool) (r : List Bool) :
    Plus (exitConfig (.phase b r))
      (secCfg (phaseResult b r).1 (phaseResult b r).2 [false]) := by
  cases b
  · exact Plus.thenReach ⟨13,by decide,phase_start0 _⟩ (drainPhase [true] true r).reach
  · exact Plus.thenReach ⟨5,by decide,phase_start1 _⟩ (drainPhase [] true r).reach

-- Complete return map, including the parity-change case. none means
-- the primitive execution reaches exactly the only absent transition F0.
abbrev Word := List Bool × Bool
def stateOf (w : Word) := secCfg w.1 w.2 [false]
def next (w : Word) : Option Word :=
  match scan w.1 w.2 [false] with
  | .turn l b r => some (finishRight l b r)
  | .phase b r => some (phaseResult b r)
  | .halt _ => none

theorem next_sound (w : Word) :
    match next w with
    | some w' => Plus (stateOf w) (stateOf w')
    | none => ∃ n, run n (stateOf w) = none := by
  unfold next
  have h := scan_correct w.1 w.2 [false]
  cases he : scan w.1 w.2 [false] with
  | turn l b r =>
    rw [he] at h
    exact h.thenReach (returnRight l b r).reach
  | phase b r =>
    rw [he] at h
    exact h.thenReach (returnPhase b r).reach
  | halt r =>
    rw [he] at h
    obtain ⟨n,_,hn⟩ := h
    refine ⟨n+1,?_⟩
    change run (n+1) (secCfg w.1 w.2 [false]) = none
    rw [run_add,hn]
    rfl

def initial : C := ⟨0,blank,blank⟩
def seed : Word := ([],false)
theorem seed_sound : run 5 initial = some (stateOf seed) := rfl

def orbit : Nat → Option Word
  | 0 => some seed
  | n+1 => (orbit n).bind next

theorem orbit_reached (n : Nat) (w : Word) (h : orbit n = some w) :
    ∃ k, n ≤ k ∧ run k initial = some (stateOf w) := by
  induction n generalizing w with
  | zero =>
    have hw : seed = w := Option.some.inj h
    subst w
    exact ⟨5,by decide,seed_sound⟩
  | succ n ih =>
    cases ho : orbit n with
    | none => simp [orbit,ho] at h
    | some u =>
      have hu : next u = some w := by simpa [orbit,ho] using h
      obtain ⟨k,hk,hr⟩ := ih u ho
      have hn := next_sound u
      rw [hu] at hn
      obtain ⟨j,hj,hs⟩ := hn
      exact ⟨k+j,by omega,by rw [run_add,hr]; exact hs⟩

theorem orbit_none (n : Nat) (h : orbit n = none) :
    ∃ k, run k initial = none := by
  induction n with
  | zero => simp [orbit] at h
  | succ n ih =>
    cases ho : orbit n with
    | none => exact ih ho
    | some u =>
      have hu : next u = none := by simpa [orbit,ho] using h
      obtain ⟨k,_,hr⟩ := orbit_reached n u ho
      have hn := next_sound u
      rw [hu] at hn
      obtain ⟨j,hs⟩ := hn
      exact ⟨k+j,by rw [run_add,hr]; exact hs⟩

theorem nonhalt_iff_word : (∀ n, ∃ c, run n initial = some c) ↔
    (∀ n, ∃ w, orbit n = some w) := by
  constructor
  · intro h n
    cases ho : orbit n with
    | some w => exact ⟨w,rfl⟩
    | none =>
      obtain ⟨k,hk⟩ := orbit_none n ho
      obtain ⟨c,hc⟩ := h k
      rw [hk] at hc
      contradiction
  · intro h n
    obtain ⟨w,hw⟩ := h n
    obtain ⟨k,hk,hr⟩ := orbit_reached n w hw
    cases hn : run n initial with
    | some c => exact ⟨c,rfl⟩
    | none =>
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
      rw [hj,run_add,hn] at hr
      contradiction

#print axioms next_sound
#print axioms nonhalt_iff_word
end BB6.Agent3F172
