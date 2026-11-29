import Std

/-! Four-phase growth on a pair-token gap representation. A right gap g
encodes g zeros followed by 11; a left count k encodes k copies of 11
followed by one zero. Both tails are implicitly blank. This file is purely
combinatorial; the original-table semantics is checked in the companion. -/
namespace BB6.Agent43Raw54Pair2Gaps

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
  | b1 (k : Nat) (L R : List Nat) :
      Edge ⟨k::L,2::1::R⟩ ⟨1::(k+2)::L,R⟩
  | b2 (k g : Nat) (L R : List Nat) :
      Edge ⟨k::L,2::(g+2)::R⟩ ⟨0::(k+2)::L,(g+1)::R⟩
  | c0 (k g : Nat) (L R : List Nat) :
      Edge ⟨k::L,3::0::(g+1)::R⟩ ⟨0::1::(k+1)::L,(g+2)::R⟩
  | aend (k : Nat) (L : List Nat) : Edge ⟨k::L,[1]⟩ ⟨0::L,[]⟩
  | dend (k : Nat) (L : List Nat) : Edge ⟨k::L,[]⟩ ⟨L,[2*k+3]⟩
  | cend (k : Nat) (L : List Nat) : Edge ⟨k::L,[3]⟩ ⟨1::(k+1)::L,[]⟩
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

macro "oneedge" : tactic => `(tactic| (apply Path.one; first | exact Edge.d _ _ _ _ | exact Edge.de _ _ | exact Edge.a _ _ _ _ | exact Edge.b1 _ _ _ | exact Edge.b2 _ _ _ _ | exact Edge.c0 _ _ _ _ | exact Edge.aend _ _ | exact Edge.dend _ _ | exact Edge.cend _ _ | exact Edge.c _ _ _ _ | exact Edge.ce _ _))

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

abbrev fours (n : Nat) : List Nat := List.replicate n 4
abbrev sevens (n : Nat) : List Nat := List.replicate n 7

theorem phaseA (m : Nat) (R : List Nat) :
    (⟨[],5::5::(threes m ++ 5::R)⟩ : G) ~>
      ⟨[],5::5::(threes (m+1) ++ 1::1::R)⟩ := by
  let U := twos m ++ [3,1]
  calc
    (⟨[],5::5::(threes m ++ 5::R)⟩ : G) ~> ⟨1::2::U,5::R⟩ := by
      simpa [U,List.replicate_succ] using load_scan m 4 R
    _ ~> ⟨2::U,5::1::R⟩ := by oneedge
    _ ~> ⟨U,7::1::1::R⟩ := by oneedge
    _ ~> ⟨[],5::5::(threes (m+1) ++ 1::1::R)⟩ := unwind7 m _

theorem pre7 (m : Nat) (R : List Nat) :
    (⟨[],5::5::(threes m ++ 1::1::R)⟩ : G) ~> ⟨1::3::(twos m ++ [3,1]),2::R⟩ := by
  let U := twos m ++ [3,1]
  calc
    (⟨[],5::5::(threes m ++ 1::1::R)⟩ : G) ~> ⟨1::2::U,1::1::R⟩ := by
      simpa [U,List.replicate_succ] using load_scan m 0 (1::R)
    _ ~> ⟨0::2::U,6::R⟩ := by oneedge
    _ ~> ⟨2::U,3::2::R⟩ := by oneedge
    _ ~> ⟨1::3::U,2::R⟩ := by oneedge

theorem scan7one (L R : List Nat) :
    (⟨1::L,2::7::R⟩ : G) ~> ⟨1::4::L,2::R⟩ := by
  calc
    (⟨1::L,2::7::R⟩ : G) ~> ⟨0::3::L,6::R⟩ := by oneedge
    _ ~> ⟨3::L,3::2::R⟩ := by oneedge
    _ ~> ⟨1::4::L,2::R⟩ := by oneedge

theorem scan7 (n j : Nat) (L R : List Nat) :
    (⟨1::(fours j ++ L),2::(sevens (n+1) ++ R)⟩ : G) ~>
      ⟨1::(fours (n+j+1) ++ L),2::R⟩ := by
  induction n generalizing j with
  | zero =>
    simpa only [Nat.zero_add,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append] using scan7one (fours j ++ L) R
  | succ n ih =>
    have h := scan7one (fours j ++ L) (sevens (n+1) ++ R)
    have hh := ih (j+1)
    rw [show n+(j+1)+1=n+1+j+1 by omega] at hh
    exact h.trans hh

theorem load7 (m n : Nat) (R : List Nat) :
    (⟨[],5::5::(threes m ++ 1::1::(sevens n ++ R))⟩ : G) ~>
      ⟨1::(fours n ++ 3::(twos m ++ [3,1])),2::R⟩ := by
  cases n with
  | zero => exact pre7 m R
  | succ n =>
    exact (pre7 m (sevens (n+1) ++ R)).trans (by simpa only [Nat.add_zero,List.replicate_zero,List.nil_append] using scan7 n 0 (3::(twos m ++ [3,1])) R)

theorem snoc7 (n : Nat) (R : List Nat) : sevens n ++ 7::R = sevens (n+1) ++ R := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (7::·) ih

theorem unwind11four (n : Nat) (L R : List Nat) :
    (⟨fours n ++ 3::L,11::R⟩ : G) ~> ⟨L,9::(sevens (n+1) ++ R)⟩ := by
  induction n generalizing R with
  | zero => oneedge
  | succ n ih =>
    have h : (⟨fours (n+1) ++ 3::L,11::R⟩ : G) ~> ⟨fours n ++ 3::L,11::7::R⟩ := by oneedge
    have j := ih (7::R)
    rw [snoc7] at j
    exact h.trans j

theorem unwind9four (n : Nat) (L R : List Nat) :
    (⟨fours n ++ 3::L,9::R⟩ : G) ~> ⟨L,9::(sevens n ++ 5::R)⟩ := by
  cases n with
  | zero => oneedge
  | succ n =>
    have h : (⟨fours (n+1) ++ 3::L,9::R⟩ : G) ~> ⟨fours n ++ 3::L,11::5::R⟩ := by oneedge
    exact h.trans (unwind11four n L (5::R))

theorem phaseB (m n : Nat) :
    (⟨[],5::5::(threes m ++ 1::1::(sevens n ++ [3,1,5,1]))⟩ : G) ~>
      ⟨[],5::5::(threes m ++ 5::(sevens n ++ [5,3,1,1,1]))⟩ := by
  let U := fours n ++ 3::(twos m ++ [3,1])
  calc
    (⟨[],5::5::(threes m ++ 1::1::(sevens n ++ [3,1,5,1]))⟩ : G) ~> ⟨1::U,[2,3,1,5,1]⟩ := load7 m n _
    _ ~> ⟨0::3::U,[2,1,5,1]⟩ := by oneedge
    _ ~> ⟨1::2::3::U,[5,1]⟩ := by oneedge
    _ ~> ⟨2::3::U,[5,1,1]⟩ := by oneedge
    _ ~> ⟨3::U,[7,1,1,1]⟩ := by oneedge
    _ ~> ⟨U,[9,3,1,1,1]⟩ := by oneedge
    _ ~> ⟨twos m ++ [3,1],9::(sevens n ++ [5,3,1,1,1])⟩ := unwind9four n _ _
    _ ~> ⟨[],5::5::(threes m ++ 5::(sevens n ++ [5,3,1,1,1]))⟩ := unwind9 m _

theorem phaseD (m n : Nat) :
    (⟨[],5::5::(threes m ++ 1::1::(sevens n ++ [5,3,1,1,1]))⟩ : G) ~>
      ⟨[],5::5::(threes m ++ 5::(sevens (n+1) ++ [3,1,5,1]))⟩ := by
  let U := fours n ++ 3::(twos m ++ [3,1])
  calc
    (⟨[],5::5::(threes m ++ 1::1::(sevens n ++ [5,3,1,1,1]))⟩ : G) ~> ⟨1::U,[2,5,3,1,1,1]⟩ := load7 m n _
    _ ~> ⟨0::3::U,[4,3,1,1,1]⟩ := by oneedge
    _ ~> ⟨3::U,[3,0,3,1,1,1]⟩ := by oneedge
    _ ~> ⟨0::1::4::U,[4,1,1,1]⟩ := by oneedge
    _ ~> ⟨1::4::U,[3,0,1,1,1]⟩ := by oneedge
    _ ~> ⟨0::1::2::4::U,[2,1,1]⟩ := by oneedge
    _ ~> ⟨1::2::1::2::4::U,[1]⟩ := by oneedge
    _ ~> ⟨0::2::1::2::4::U,[]⟩ := by oneedge
    _ ~> ⟨2::1::2::4::U,[3]⟩ := by oneedge
    _ ~> ⟨1::3::1::2::4::U,[]⟩ := by oneedge
    _ ~> ⟨3::1::2::4::U,[5]⟩ := by oneedge
    _ ~> ⟨1::2::4::U,[9,1]⟩ := by oneedge
    _ ~> ⟨2::4::U,[5,5,1]⟩ := by oneedge
    _ ~> ⟨4::U,[7,1,5,1]⟩ := by oneedge
    _ ~> ⟨U,[11,3,1,5,1]⟩ := by oneedge
    _ ~> ⟨twos m ++ [3,1],9::(sevens (n+1) ++ [3,1,5,1])⟩ := unwind11four n _ _
    _ ~> ⟨[],5::5::(threes m ++ 5::(sevens (n+1) ++ [3,1,5,1]))⟩ := unwind9 m _

def family (m n : Nat) : G := ⟨[],5::5::(threes m ++ 5::(sevens n ++ [3,1,5,1]))⟩
theorem growth (m n : Nat) : family m n ~> family (m+2) (n+1) := by
  exact (phaseA m (sevens n ++ [3,1,5,1])).trans ((phaseB (m+1) n).trans
    ((phaseA (m+1) (sevens n ++ [5,3,1,1,1])).trans (phaseD (m+2) n)))
#print axioms growth
end BB6.Agent43Raw54Pair2Gaps
