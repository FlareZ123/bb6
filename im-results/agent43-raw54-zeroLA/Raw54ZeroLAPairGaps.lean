import Std

/-! Four-phase growth on a pair-token gap representation. A right gap g
encodes g zeros followed by 11; a left count k encodes k copies of 11
followed by one zero. Both tails are implicitly blank. This file is purely
combinatorial; the original-table semantics is checked in the companion. -/
namespace BB6.Agent43Raw54PairGaps

structure G where
  l : List Nat
  r : List Nat
  deriving DecidableEq, Repr

inductive Edge : G → G → Prop where
  | d (k g : Nat) (L R : List Nat) :
      Edge ⟨k::L,(g+4)::R⟩ ⟨L,(2*k+3)::g::R⟩
  | de (g : Nat) (R : List Nat) :
      Edge ⟨[],(g+4)::R⟩ ⟨[],3::g::R⟩
  | a (k g : Nat) (L R : List Nat) :
      Edge ⟨k::L,1::g::R⟩ ⟨0::L,(2*k+3+g)::R⟩
  | b (k g : Nat) (L R : List Nat) :
      Edge ⟨k::L,2::(g+1)::R⟩ ⟨(k+2)::L,(g+1)::R⟩
  | c (k g : Nat) (L R : List Nat) :
      Edge ⟨k::L,3::(g+1)::R⟩ ⟨1::(k+1)::L,(g+1)::R⟩
  | ce (g : Nat) (R : List Nat) :
      Edge ⟨[],3::(g+1)::R⟩ ⟨[1,1],(g+1)::R⟩

inductive Path : G → G → Prop where
  | one {a b : G} : Edge a b → Path a b
  | cons {a b c : G} : Edge a b → Path b c → Path a c

theorem Path.trans {a b c : G} (h : Path a b) (j : Path b c) : Path a c := by
  induction h with
  | one e => exact .cons e j
  | cons e _ ih => exact .cons e (ih j)

instance : Trans Path Path Path where trans := Path.trans
infix:50 " ~> " => Path
abbrev twos (n : Nat) : List Nat := List.replicate n 2
abbrev threes (n : Nat) : List Nat := List.replicate n 3

macro "oneedge" : tactic => `(tactic| (apply Path.one; first | exact Edge.d _ _ _ _ | exact Edge.de _ _ | exact Edge.a _ _ _ _ | exact Edge.b _ _ _ _ | exact Edge.c _ _ _ _ | exact Edge.ce _ _))

-- The first nine primitive gap rules of each section have a fixed shape.
theorem entryPrefix (R : List Nat) : (⟨[],5::5::R⟩ : G) ~> ⟨[],3::3::1::2::R⟩ := by
  calc
    (⟨[],5::5::R⟩ : G) ~> ⟨[],3::1::5::R⟩ := by oneedge
    _ ~> ⟨[1,1],1::5::R⟩ := by oneedge
    _ ~> ⟨[0,1],10::R⟩ := by oneedge
    _ ~> ⟨[1],3::6::R⟩ := by oneedge
    _ ~> ⟨[1,2],6::R⟩ := by oneedge
    _ ~> ⟨[2],5::2::R⟩ := by oneedge
    _ ~> ⟨[],7::1::2::R⟩ := by oneedge
    _ ~> ⟨[],3::3::1::2::R⟩ := by oneedge

-- Turn the fixed 3,3,1,2 entryPrefix into a stack of counters, leaving a
-- leading positive gap g (which may be the start of the 3-run).
theorem load (g : Nat) (R : List Nat) :
    (⟨[],3::3::1::2::(g+1)::R⟩ : G) ~> ⟨[1,2,3,1],(g+1)::R⟩ := by
  calc
    (⟨[],3::3::1::2::(g+1)::R⟩ : G) ~> ⟨[1,1],3::1::2::(g+1)::R⟩ := by oneedge
    _ ~> ⟨[1,2,1],1::2::(g+1)::R⟩ := by oneedge
    _ ~> ⟨[0,2,1],7::(g+1)::R⟩ := by oneedge
    _ ~> ⟨[2,1],3::3::(g+1)::R⟩ := by oneedge
    _ ~> ⟨[1,3,1],3::(g+1)::R⟩ := by oneedge
    _ ~> ⟨[1,2,3,1],(g+1)::R⟩ := by oneedge

-- Sweep m copies of gap 3, accumulating m additional 2-counters. We
-- express the zero case using a disjunction, so no zero-cost path is added.
theorem load_scan (m g : Nat) (R : List Nat) :
    (⟨[],5::5::(threes m ++ (g+1)::R)⟩ : G) ~>
      ⟨1::(twos (m+1) ++ [3,1]),(g+1)::R⟩ := by
  have aux : ∀ m j : Nat, ∀ g : Nat, ∀ R : List Nat,
      (⟨1::(twos j ++ [3,1]), threes (m+1) ++ (g+1)::R⟩ : G) ~>
        ⟨1::(twos (m+j+1) ++ [3,1]), (g+1)::R⟩ := by
    intro m
    induction m with
    | zero =>
      intro j g R
      simpa [List.replicate_succ, Nat.zero_add] using
        (Path.one (Edge.c 1 g (twos j ++ [3,1]) R))
    | succ m ih =>
      intro j g R
      have h : (⟨1::(twos j ++ [3,1]), threes (m+2) ++ (g+1)::R⟩ : G) ~>
          ⟨1::(twos (j+1) ++ [3,1]), threes (m+1) ++ (g+1)::R⟩ := by
        simpa [List.replicate_succ] using
          (Path.one (Edge.c 1 2 (twos j ++ [3,1]) (threes m ++ (g+1)::R)))
      have jh := ih (j+1) g R
      rw [show m+(j+1)+1=m+1+j+1 by omega] at jh
      exact h.trans jh
  cases m with
  | zero =>
    exact (entryPrefix ((g+1)::R)).trans (load g R)
  | succ m =>
    have h := (entryPrefix (threes (m+1) ++ (g+1)::R)).trans (load 2 (threes m ++ (g+1)::R))
    -- Loading the fixed entryPrefix did not consume the first of the m+1 3s.
    have h' : (⟨[],5::5::(threes (m+1) ++ (g+1)::R)⟩ : G) ~>
        ⟨1::(twos 1 ++ [3,1]),threes (m+1) ++ (g+1)::R⟩ := by
      exact h
    have jh := aux m 1 g R
    simpa only [show m+1+1=m+1+1 by rfl] using h'.trans jh

-- Pop a stack of 2-counters. Each removes one 7 gap and emits a new 3
-- behind the new 7. We absorb the base case into the final two pops.
theorem unwind7 (m : Nat) (R : List Nat) :
    (⟨twos m ++ [3,1],7::R⟩ : G) ~> ⟨[],5::5::(threes (m+1) ++ R)⟩ := by
  induction m generalizing R with
  | zero =>
    calc
      (⟨twos 0 ++ [3,1],7::R⟩ : G) ~> ⟨[1],9::3::R⟩ := by oneedge
      _ ~> ⟨[],5::5::3::R⟩ := by oneedge
  | succ m ih =>
    have h : (⟨twos (m+1) ++ [3,1],7::R⟩ : G) ~> ⟨twos m ++ [3,1],7::3::R⟩ := by oneedge
    have j := ih (3::R)
    -- replicate m+1 appended with one 3 = replicate m+2.
    have aux (n : Nat) : threes n ++ 3::R = threes (n+1) ++ R := by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (3 :: ·) ih
    have eq := aux (m+1)
    exact h.trans (by simpa only [eq] using j)

-- Variant with a first large gap 9 or 11, and then the same unwind.
theorem unwind9 (m : Nat) (R : List Nat) :
    (⟨twos m ++ [3,1],9::R⟩ : G) ~> ⟨[],5::5::(threes m ++ 5::R)⟩ := by
  cases m with
  | zero =>
    calc
      (⟨twos 0 ++ [3,1],9::R⟩ : G) ~> ⟨[1],9::5::R⟩ := by oneedge
      _ ~> ⟨[],5::5::5::R⟩ := by oneedge
  | succ m =>
    have h : (⟨twos (m+1) ++ [3,1],9::R⟩ : G) ~> ⟨twos m ++ [3,1],7::5::R⟩ := by oneedge
    exact h.trans (unwind7 m (5::R))

theorem unwind11 (m : Nat) (R : List Nat) :
    (⟨twos m ++ [3,1],11::R⟩ : G) ~> ⟨[],5::5::(threes m ++ 7::R)⟩ := by
  cases m with
  | zero =>
    calc
      (⟨twos 0 ++ [3,1],11::R⟩ : G) ~> ⟨[1],9::7::R⟩ := by oneedge
      _ ~> ⟨[],5::5::7::R⟩ := by oneedge
  | succ m =>
    have h : (⟨twos (m+1) ++ [3,1],11::R⟩ : G) ~> ⟨twos m ++ [3,1],7::7::R⟩ := by oneedge
    exact h.trans (unwind7 m (7::R))

-- Four arbitrary-tail sections. R is allowed to be any suffix; no
-- hypotheses on its gaps are used, since the path never consults it.
theorem phase0 (m : Nat) (R : List Nat) :
    (⟨[],5::5::(threes m ++ 5::1::0::R)⟩ : G) ~>
      ⟨[],5::5::(threes (m+1) ++ 1::1::1::0::R)⟩ := by
  let U := twos m ++ [3,1]
  have h : (⟨[],5::5::(threes m ++ 5::1::0::R)⟩ : G) ~> ⟨1::2::U,5::1::0::R⟩ := by
    simpa [U,List.replicate_succ] using load_scan m 4 (1::0::R)
  calc
    (⟨[],5::5::(threes m ++ 5::1::0::R)⟩ : G) ~> ⟨1::2::U,5::1::0::R⟩ := h
    _ ~> ⟨2::U,5::1::1::0::R⟩ := by oneedge
    _ ~> ⟨U,7::1::1::1::0::R⟩ := by oneedge
    _ ~> ⟨[],5::5::(threes (m+1) ++ 1::1::1::0::R)⟩ := unwind7 m _

theorem phase1 (m : Nat) (R : List Nat) :
    (⟨[],5::5::(threes m ++ 1::1::1::0::R)⟩ : G) ~>
      ⟨[],5::5::(threes m ++ 7::1::1::R)⟩ := by
  let U := twos m ++ [3,1]
  have h : (⟨[],5::5::(threes m ++ 1::1::1::0::R)⟩ : G) ~> ⟨1::2::U,1::1::1::0::R⟩ := by
    simpa [U,List.replicate_succ] using load_scan m 0 (1::1::0::R)
  calc
    (⟨[],5::5::(threes m ++ 1::1::1::0::R)⟩ : G) ~> ⟨1::2::U,1::1::1::0::R⟩ := h
    _ ~> ⟨0::2::U,6::1::0::R⟩ := by oneedge
    _ ~> ⟨2::U,3::2::1::0::R⟩ := by oneedge
    _ ~> ⟨1::3::U,2::1::0::R⟩ := by oneedge
    _ ~> ⟨3::3::U,1::0::R⟩ := by oneedge
    _ ~> ⟨0::3::U,9::R⟩ := by oneedge
    _ ~> ⟨3::U,3::5::R⟩ := by oneedge
    _ ~> ⟨1::4::U,5::R⟩ := by oneedge
    _ ~> ⟨4::U,5::1::R⟩ := by oneedge
    _ ~> ⟨U,11::1::1::R⟩ := by oneedge
    _ ~> ⟨[],5::5::(threes m ++ 7::1::1::R)⟩ := unwind11 m _

theorem phase2 (m : Nat) (R : List Nat) :
    (⟨[],5::5::(threes m ++ 7::1::1::R)⟩ : G) ~>
      ⟨[],5::5::(threes (m+1) ++ 1::3::1::1::R)⟩ := by
  let U := twos m ++ [3,1]
  have h : (⟨[],5::5::(threes m ++ 7::1::1::R)⟩ : G) ~> ⟨1::2::U,7::1::1::R⟩ := by
    simpa [U,List.replicate_succ] using load_scan m 6 (1::1::R)
  calc
    (⟨[],5::5::(threes m ++ 7::1::1::R)⟩ : G) ~> ⟨1::2::U,7::1::1::R⟩ := h
    _ ~> ⟨2::U,5::3::1::1::R⟩ := by oneedge
    _ ~> ⟨U,7::1::3::1::1::R⟩ := by oneedge
    _ ~> ⟨[],5::5::(threes (m+1) ++ 1::3::1::1::R)⟩ := unwind7 m _

theorem phase3 (m : Nat) (R : List Nat) :
    (⟨[],5::5::(threes m ++ 1::3::R)⟩ : G) ~>
      ⟨[],5::5::(threes m ++ 5::1::0::R)⟩ := by
  let U := twos m ++ [3,1]
  have h : (⟨[],5::5::(threes m ++ 1::3::R)⟩ : G) ~> ⟨1::2::U,1::3::R⟩ := by
    simpa [U,List.replicate_succ] using load_scan m 0 (3::R)
  calc
    (⟨[],5::5::(threes m ++ 1::3::R)⟩ : G) ~> ⟨1::2::U,1::3::R⟩ := h
    _ ~> ⟨0::2::U,8::R⟩ := by oneedge
    _ ~> ⟨2::U,3::4::R⟩ := by oneedge
    _ ~> ⟨1::3::U,4::R⟩ := by oneedge
    _ ~> ⟨3::U,5::0::R⟩ := by oneedge
    _ ~> ⟨U,9::1::0::R⟩ := by oneedge
    _ ~> ⟨[],5::5::(threes m ++ 5::1::0::R)⟩ := unwind9 m _

def family (m : Nat) (R : List Nat) : G := ⟨[],5::5::(threes m ++ 5::1::0::R)⟩

theorem growth (m : Nat) (R : List Nat) : family m R ~> family (m+2) (1::1::R) := by
  exact (phase0 m R).trans ((phase1 (m+1) R).trans ((phase2 (m+1) R).trans (phase3 (m+2) (1::1::R))))

#print axioms growth
end BB6.Agent43Raw54PairGaps
