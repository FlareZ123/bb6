import Raw56LEStutter

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent4Raw56.LE23941
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨true,true,3⟩)
  | _,_ => none

abbrev T := rep [true]
abbrev Zs := rep [false]
abbrev E (L R : List Bool) : Z0 := ⟨4,false::L,R⟩
abbrev rootE (R : List Bool) : Z0 := ⟨4,[],R⟩

theorem rep_add (w : List Bool) (a b : Nat) : rep w (a+b) = rep w a ++ rep w b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [show a+1+b=a+b+1 by omega]; simp only [rep,ih,List.append_assoc]

theorem Tadd (a b : Nat) : T (a+b) = T a ++ T b := rep_add [true] a b
theorem Zadd (a b : Nat) : Zs (a+b) = Zs a ++ Zs b := rep_add [false] a b

-- Four-zero transfer.
theorem sweep4 (n : Nat) (L R : List Bool) :
    run0 table (7*n) (E L (Zs 3 ++ T n ++ R)) =
      some (E (T n ++ L) (Zs 3 ++ R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h : run0 table 7 (E L (Zs 3 ++ T (n+1) ++ R)) =
        some (E (true::L) (Zs 3 ++ T n ++ R)) := rfl
    have h' := join0 h (ih (true::L))
    rw [show 7+7*n=7*(n+1) by omega] at h'
    have he : T n ++ true::L = T (n+1) ++ L := by
      change rep [true] n ++ ([true]++L) = rep [true] (n+1)++L
      rw [← List.append_assoc,rep_snoc]; rfl
    rw [he] at h'; exact h'

-- Two-zero transfer of a pair of ones.
theorem sweep2 (n : Nat) (L R : List Bool) :
    run0 table (4*n) (E L (false::(T (2*n) ++ R))) =
      some (E (rep [false,true] n ++ L) (false::R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h : run0 table 4 (E L (false::(T (2*(n+1)) ++ R))) =
        some (E (false::true::L) (false::(T (2*n) ++ R))) := by
      rw [show 2*(n+1)=2+2*n by omega,Tadd]; rfl
    have h' := join0 h (ih (false::true::L))
    rw [show 4+4*n=4*(n+1) by omega] at h'
    have he : rep [false,true] n ++ false::true::L = rep [false,true] (n+1) ++ L := by
      change rep [false,true] n ++ ([false,true]++L) = rep [false,true] (n+1)++L
      rw [← List.append_assoc,rep_snoc]; rfl
    rw [he] at h'; exact h'

-- Erase leftward ones in E.
theorem erase (n : Nat) (L R : List Bool) :
    run0 table n ⟨4,T n ++ L,R⟩ = some ⟨4,L,Zs n ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h : run0 table 1 ⟨4,T (n+1)++L,R⟩ = some ⟨4,T n++L,false::R⟩ := rfl
    have h' := join0 h (ih (false::R))
    rw [show 1+n=n+1 by omega] at h'
    have he : Zs n ++ false::R = Zs (n+1) ++ R := by
      change rep [false] n ++ ([false]++R) = rep [false] (n+1)++R
      rw [← List.append_assoc,rep_snoc]; rfl
    rw [he] at h'; exact h'

-- A six-zero turn, creating three ones; input suffix starts in a run.
theorem six (L R : List Bool) :
    run0 table 9 (E L (Zs 5 ++ R)) =
      some (E (true::L) (false::(T 3 ++ R))) := rfl

-- Return from the last singleton, consuming two following zeros.
theorem singleton (L R : List Bool) :
    run0 table 9 (E (false::L) (false::true::false::false::R)) =
      some (E L (T 5 ++ R)) := rfl

theorem singletonEnd (L : List Bool) :
    run0 table 9 (E (false::L) [false,true]) = some (E L (T 5)) := rfl

-- Large-gap pop preparation, including the implicit blank case.
theorem large (L R : List Bool) :
    run0 table 22 (E L (Zs 7 ++ R)) =
      some (E (true::true::L) (T 5 ++ R)) := rfl

theorem largeEnd (L : List Bool) :
    run0 table 22 (E L (Zs 3)) = some (E (true::true::L) (T 5)) := rfl

-- Two-step extra F1/D detour preserves the same pop endpoint.
theorem startPop (L R : List Bool) :
    run0 table 5 (E L (true::true::R)) = some ⟨4,L,false::false::true::R⟩ := rfl

-- Root to even-gap boundary in a single constant macro.
theorem rootStep (R : List Bool) :
    run0 table 95 (rootE (Zs 10 ++ R)) =
      some (E (T 6) (Zs 5 ++ R)) := rfl

-- Every nonterminal left run has odd positive size; the bottom is even >=6.
inductive Stack where
  | last (n : Nat)
  | more (n : Nat) (tail : Stack)
  deriving Repr

def Stack.bits : Stack → List Bool
  | .last n => T (2*(n+3))
  | .more n s => T (2*n+1) ++ false::s.bits

def Stack.addEven (k : Nat) : Stack → Stack
  | .last n => .last (n+k)
  | .more n s => .more (n+k) s

theorem Stack.addEven_bits (k : Nat) (s : Stack) :
    (s.addEven k).bits = T (2*k) ++ s.bits := by
  cases s with
  | last n =>
    simp only [Stack.addEven,Stack.bits]
    rw [show 2*(n+k+3)=2*k+2*(n+3) by omega,Tadd]
  | more n s =>
    simp only [Stack.addEven,Stack.bits]
    rw [show 2*(n+k)+1=2*k+(2*n+1) by omega,Tadd,List.append_assoc]

def Stack.push (k : Nat) (s : Stack) : Stack :=
  match k with
  | 0 => s
  | k+1 => .more 0 (s.push k)

theorem Stack.push_bits (k : Nat) (s : Stack) :
    (s.push k).bits = rep [true,false] k ++ s.bits := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Stack.push,Stack.bits,ih,rep]; rfl

-- Right runs are positive multiples of four; all gaps are positive even.
inductive Word where
  | last (n : Nat)
  | more (n g : Nat) (tail : Word)
  deriving Repr

def Word.bits : Word → List Bool
  | .last n => T (4*(n+1))
  | .more n g w => T (4*(n+1)) ++ Zs (2*(g+1)) ++ w.bits

def Word.prepend (g : Nat) (w : Word) : Word :=
  match g,w with
  | 0,.last n => .last (n+1)
  | 0,.more n h w => .more (n+1) h w
  | g+1,w => .more 0 g w

theorem Word.prepend_bits (g : Nat) (w : Word) :
    (w.prepend g).bits = T 4 ++ Zs (2*g) ++ w.bits := by
  cases g with
  | zero =>
    cases w with
    | last n =>
      simp only [Word.prepend,Word.bits,rep,Nat.mul_zero,List.nil_append,List.append_nil]
      rw [show 4*(n+1+1)=4+4*(n+1) by omega,Tadd]; rfl
    | more n h w =>
      simp only [Word.prepend,Word.bits,Nat.mul_zero,rep,List.nil_append,List.append_nil]
      rw [show 4*(n+1+1)=4+4*(n+1) by omega,Tadd]; simp only [List.append_assoc]; rfl
  | succ g => rfl


-- Paired exact boundary families. Even boundaries have a nonempty stack;
-- odd boundaries are at the implicit left blank and start with >=11 zeros.
def even (s : Stack) (g : Nat) (w : Word) : Z0 := E s.bits (Zs (2*g+3) ++ w.bits)
def odd (g : Nat) (w : Word) : Z0 := rootE (Zs (2*g+10) ++ w.bits)
inductive Good : Z0 → Prop where
  | even (s : Stack) (g : Nat) (w : Word) : Good (even s g w)
  | odd (g : Nat) (w : Word) : Good (odd g w)

theorem popErase (a : Nat) (L R : List Bool) :
    run0 table (5+a) (E (T a++L) (T 5++R)) =
      some ⟨4,L,Zs (a+2)++T 4++R⟩ := by
  have h : run0 table 5 (E (T a++L) (T 5++R)) = some ⟨4,T a++L,false::false::(T 4++R)⟩ := startPop (T a++L) (T 3++R)
  have h' := erase a L (false::false::(T 4++R))
  have H := join0 h h'
  rw [Zadd a 2, List.append_assoc, List.append_assoc]
  exact H

-- A prepared large-gap turn prepends two ones. Popping the first stack
-- run returns to the even family, or to the odd blank-left family.
theorem finishPop (s : Stack) (w : Word) (R : List Bool)
    (hw : T 4++R = w.bits) :
    ∃ t z, 0<t ∧ run0 table t (E (true::true::s.bits) (T 5++R)) = some z ∧ Good z := by
  cases s with
  | last n =>
    have h := popErase (2*n+8) [] R
    have he : T (2*n+8) = true::true::(Stack.last n).bits := by
      rw [show 2*n+8=2+2*(n+3) by omega,Tadd]; rfl
    rw [he,List.append_nil,show 2*n+8+2=2*n+10 by omega,List.append_assoc,hw] at h
    exact ⟨5+(2*n+8),odd n w,by omega,h,Good.odd n w⟩
  | more n s =>
    have h := popErase (2*n+3) (false::s.bits) R
    have he : T (2*n+3) = true::true::T (2*n+1) := by
      rw [show 2*n+3=2+(2*n+1) by omega,Tadd]; rfl
    rw [he,show 2*n+3+2=2*(n+1)+3 by omega,List.append_assoc,hw] at h
    exact ⟨5+(2*n+3),even s (n+1) w,by omega,h,Good.even s (n+1) w⟩

-- The six-gap branch pushes an alternating stack, by sweeping an odd
-- 4m+3 run in pairs until a single one remains.
theorem pushPrep (n : Nat) (L R : List Bool) :
    run0 table (9+4*(2*n+3)) (E L (Zs 5++T (4*(n+1))++R)) =
      some (E (rep [false,true] (2*n+3)++true::L) (false::true::R)) := by
  have h := six L (T (4*(n+1))++R)
  have hh : T 3++(T (4*(n+1))++R) = T (2*(2*n+3))++true::R := by
    rw [← List.append_assoc,← Tadd,show 3+4*(n+1)=2*(2*n+3)+1 by omega,Tadd]
    simp only [List.append_assoc]; rfl
  rw [hh] at h
  have h' := sweep2 (2*n+3) (true::L) (true::R)
  have H := join0 h h'
  simpa only [List.append_assoc] using H

theorem flipPair (k : Nat) : true::rep [false,true] k = rep [true,false] k ++ [true] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change true::false::true::rep [false,true] k = true::false::(rep [true,false] k ++ [true])
    rw [← ih]

-- Final six raw moves of the six-gap push branch, after the singleton.
theorem finishPush (k : Nat) (L R : List Bool) :
    run0 table 6 (E (true::false::true::(rep [false,true] k++true::L)) (T 5++R)) =
      some (E (rep [true,false] k++true::true::L) (Zs 3++T 4++R)) := by
  have h : run0 table 6 (E (true::false::true::(rep [false,true] k++true::L)) (T 5++R)) =
      some (E (true::(rep [false,true] k++true::L)) (Zs 3++T 4++R)) := rfl
  have he : true::(rep [false,true] k++true::L) = rep [true,false] k++true::true::L := by
    change (true::rep [false,true] k)++true::L = _
    rw [flipPair,List.append_assoc]; rfl
  exact h.trans (congrArg (fun l => some (E l (Zs 3++T 4++R))) he)

theorem pushStep (n : Nat) (L R : List Bool) :
    run0 table (9+4*(2*n+3)+9+6) (E L (Zs 5++T (4*(n+1))++false::false::R)) =
      some (E (rep [true,false] (2*n+1)++true::true::L) (Zs 3++T 4++R)) := by
  have h := pushPrep n L (false::false::R)
  have h' := singleton (true::false::true::(rep [false,true] (2*n+1)++true::L)) R
  have hh : rep [false,true] (2*n+3)++true::L = false::true::false::true::(rep [false,true] (2*n+1)++true::L) := by
    rw [show 2*n+3=2*n+1+1+1 by omega]; rfl
  rw [hh] at h
  exact join0 (join0 h h') (finishPush (2*n+1) L R)

theorem pushStepEnd (n : Nat) (L : List Bool) :
    run0 table (9+4*(2*n+3)+9+6) (E L (Zs 5++T (4*(n+1)))) =
      some (E (rep [true,false] (2*n+1)++true::true::L) (Zs 3++T 4)) := by
  have h := pushPrep n L []
  have h' := singletonEnd (true::false::true::(rep [false,true] (2*n+1)++true::L))
  have hh : rep [false,true] (2*n+3)++true::L = false::true::false::true::(rep [false,true] (2*n+1)++true::L) := by
    rw [show 2*n+3=2*n+1+1+1 by omega]; rfl
  rw [hh,List.append_nil] at h
  have H := join0 (join0 h h') (finishPush (2*n+1) L [])
  simpa only [List.append_nil] using H


-- All four boundary branches close the same invariant.
theorem advance (z : Z0) (hz : Good z) :
    ∃ t z', 0<t ∧ run0 table t z = some z' ∧ Good z' := by
  cases hz with
  | odd g w =>
    have h := rootStep (Zs (2*g)++w.bits)
    have hi : Zs (2*g+10) = Zs 10++Zs (2*g) := by rw [show 2*g+10=10+2*g by omega,Zadd]
    have ho : Zs (2*(g+1)+3) = Zs 5++Zs (2*g) := by rw [show 2*(g+1)+3=5+2*g by omega,Zadd]
    refine ⟨95,even (.last 0) (g+1) w,by decide,?_,Good.even _ _ _⟩
    unfold odd even Stack.bits
    rw [hi,ho]
    simpa only [List.append_assoc] using h
  | even s g w =>
    cases g with
    | zero =>
      cases w with
      | last n =>
        let s' := s.addEven (2*(n+1))
        have h := sweep4 (4*(n+1)) s.bits []
        have hs : s'.bits = T (4*(n+1))++s.bits := by
          rw [Stack.addEven_bits,show 2*(2*(n+1))=4*(n+1) by omega]
        rw [← hs,List.append_nil,List.append_nil] at h
        have h' := largeEnd s'.bits
        obtain ⟨u,z',hu,hp,hgood⟩ := finishPop s' (.last 0) [] rfl
        refine ⟨7*(4*(n+1))+22+u,z',by omega,?_,hgood⟩
        exact join0 (join0 h h') hp
      | more n k w =>
        let s' := s.addEven (2*(n+1))
        have h := sweep4 (4*(n+1)) s.bits (Zs (2*(k+1))++w.bits)
        have hs : s'.bits = T (4*(n+1))++s.bits := by
          rw [Stack.addEven_bits,show 2*(2*(n+1))=4*(n+1) by omega]
        rw [← hs] at h
        have ho : Zs (2*(k+1)+3) = Zs 3++Zs (2*(k+1)) := by rw [show 2*(k+1)+3=3+2*(k+1) by omega,Zadd]
        refine ⟨7*(4*(n+1)),even s' (k+1) w,by omega,?_,Good.even _ _ _⟩
        simp only [even,Word.bits]
        rw [ho]
        simpa only [List.append_assoc] using h
    | succ g =>
      cases g with
      | zero =>
        cases w with
        | last n =>
          let s' := (s.addEven 1).push (2*n+1)
          have h := pushStepEnd n s.bits
          have hs : s'.bits = rep [true,false] (2*n+1)++true::true::s.bits := by
            rw [Stack.push_bits,Stack.addEven_bits]; rfl
          rw [← hs] at h
          exact ⟨9+4*(2*n+3)+9+6,even s' 0 (.last 0),by omega,h,Good.even _ _ _⟩
        | more n k w =>
          let s' := (s.addEven 1).push (2*n+1)
          have h := pushStep n s.bits (Zs (2*k)++w.bits)
          have hs : s'.bits = rep [true,false] (2*n+1)++true::true::s.bits := by
            rw [Stack.push_bits,Stack.addEven_bits]; rfl
          rw [← hs] at h
          have hi : Zs (2*(k+1)) = false::false::Zs (2*k) := by rw [show 2*(k+1)=2+2*k by omega,Zadd]; rfl
          refine ⟨9+4*(2*n+3)+9+6,even s' 0 (w.prepend k),by omega,?_,Good.even _ _ _⟩
          simp only [even,Word.bits]
          rw [hi,Word.prepend_bits]
          simpa only [List.append_assoc,List.cons_append] using h
      | succ k =>
        have h := large s.bits (Zs (2*k)++w.bits)
        have hi : Zs (2*(k+1+1)+3) = Zs 7++Zs (2*k) := by rw [show 2*(k+1+1)+3=7+2*k by omega,Zadd]
        have hw : T 4++(Zs (2*k)++w.bits) = (w.prepend k).bits := by
          rw [Word.prepend_bits,List.append_assoc]
        obtain ⟨u,z',hu,hp,hgood⟩ := finishPop s (w.prepend k) _ hw
        refine ⟨22+u,z',by omega,?_,hgood⟩
        have hh := join0 h hp
        unfold even
        rw [hi,List.append_assoc]
        exact hh

theorem entry : run0 table 379 ⟨0,[],[]⟩ = some (odd 0 (.more 0 0 (.last 0))) := rfl

theorem arbitraryLive (k : Nat) : ∃ t z, k ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some z ∧ Good z := by
  induction k with
  | zero => exact ⟨379,odd 0 (.more 0 0 (.last 0)),by decide,entry,Good.odd _ _⟩
  | succ k ih =>
    obtain ⟨t,z,ht,hz,hgood⟩ := ih
    obtain ⟨u,z',hu,hr,hgood'⟩ := advance z hgood
    exact ⟨t+u,z',by omega,join0 hz hr,hgood'⟩

theorem live : LEStutter.Live table := by
  apply LEStutter.live_of_long
  intro k
  obtain ⟨t,z,ht,hr,_⟩ := arbitraryLive k
  exact ⟨t,z,ht,hr⟩

/-- All B1 completions of the exact 23941 table diverge. -/
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  LEStutter.live_never table live m hm

#print axioms never
#print axioms advance
#print axioms arbitraryLive
end BB6.Agent4Raw56.LE23941
