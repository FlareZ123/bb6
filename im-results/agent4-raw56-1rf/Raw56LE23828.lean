import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent4Raw56.LE23828
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- Frozen index 23828; the only undefined slot is A1. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,false,3⟩)
  | 5,true => some (some ⟨true,false,1⟩)
  | _,_ => none

abbrev T := rep [true]
abbrev Zs := rep [false]

theorem rep_add (w : List Bool) (a b : Nat) : rep w (a+b) = rep w a ++ rep w b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [show a+1+b=a+b+1 by omega]; simp only [rep,ih,List.append_assoc]

theorem Tadd (a b : Nat) : T (a+b) = T a ++ T b := rep_add [true] a b
theorem Zadd (a b : Nat) : Zs (a+b) = Zs a ++ Zs b := rep_add [false] a b

/-- At C the left argument excludes the currently scanned bit, while the
    right word includes it. Empty right word means an implicit blank. -/
def C (L W : List Bool) : Z0 := ⟨2,W.headD false::L,W.tail⟩

/-- Unbounded rightward C1 sweep. -/
theorem scan (n : Nat) (L R : List Bool) :
    run0 table n (C L (T n++R)) = some (C (Zs n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h : run0 table 1 (C L (T (n+1)++R)) = some (C (false::L) (T n++R)) := rfl
    have h' := join0 h (ih (false::L))
    rw [show 1+n=n+1 by omega] at h'
    have he : Zs n++false::L = Zs (n+1)++L := by
      change rep [false] n ++ ([false]++L) = rep [false] (n+1)++L
      rw [← List.append_assoc,rep_snoc]; rfl
    rw [he] at h'; exact h'

/-- Unbounded leftward D0 sweep. -/
theorem fill (n : Nat) (L R : List Bool) :
    run0 table n ⟨3,Zs n++L,R⟩ = some ⟨3,L,T n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h : run0 table 1 ⟨3,Zs (n+1)++L,R⟩ = some ⟨3,Zs n++L,true::R⟩ := rfl
    have h' := join0 h (ih (true::R))
    rw [show 1+n=n+1 by omega] at h'
    have he : T n++true::R = T (n+1)++R := by
      change rep [true] n ++ ([true]++R) = rep [true] (n+1)++R
      rw [← List.append_assoc,rep_snoc]; rfl
    rw [he] at h'; exact h'

/-- One-zero separator: C0 D1 E0 F1 B1 A0 B0. This consumes a
    scanned zero on the left and writes the next pair of ones. -/
theorem carryTurn (L R : List Bool) :
    run0 table 7 (C (false::L) (false::true::R)) =
      some (C (true::true::L) (true::R)) := rfl

/-- D0 return after a C sweep, with two explicit zero cells. -/
theorem turn (n : Nat) (L R : List Bool) :
    run0 table (1+(n+2)+1) (C (Zs n++true::true::L) (false::false::R)) =
      some ⟨4,true::L,T (n+3)++R⟩ := by
  have h : run0 table 1 (C (Zs n++true::true::L) (false::false::R)) =
      some ⟨3,Zs (n+2)++true::true::L,R⟩ := rfl
  have h' := join0 h (fill (n+2) (true::true::L) R)
  have h'' : run0 table 1 ⟨3,true::true::L,T (n+2)++R⟩ =
      some ⟨4,true::L,T (n+3)++R⟩ := rfl
  exact join0 h' h''

/-- Identical return at the implicit all-zero right end. -/
theorem turnEnd (n : Nat) (L : List Bool) :
    run0 table (1+(n+2)+1) (C (Zs n++true::true::L) []) =
      some ⟨4,true::L,T (n+3)⟩ := by
  have h : run0 table 1 (C (Zs n++true::true::L) []) =
      some ⟨3,Zs (n+2)++true::true::L,[]⟩ := rfl
  have h' := join0 h (fill (n+2) (true::true::L) [])
  have h'' : run0 table 1 ⟨3,true::true::L,T (n+2)++[]⟩ =
      some ⟨4,true::L,T (n+3)⟩ := by simp only [List.append_nil]; rfl
  exact join0 h' h''

/-- Left stack alphabet: pairs of ones and triples of zeros. The fixed
    two ones immediately left of C are maintained separately. -/
inductive Stack where
  | empty
  | pair (s : Stack)
  | triple (s : Stack)
  deriving Repr

def Stack.bits : Stack → List Bool
  | .empty => []
  | .pair s => true::true::s.bits
  | .triple s => false::false::false::s.bits

def Stack.zeros : Nat → Stack → Stack
  | 0,s => s
  | n+1,s => .triple (zeros n s)

theorem Stack.zeros_bits (n : Nat) (s : Stack) :
    (Stack.zeros n s).bits = Zs (3*n)++s.bits := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1)=3+3*n by omega,Zadd]
    simp only [Stack.zeros,Stack.bits,ih,rep,List.cons_append,List.nil_append]

/-- Each nonterminal right run has length 1 modulo 3 and is followed by
    an odd positive zero gap. The final one-run has arbitrary positive length. -/
inductive Word where
  | last (n : Nat)
  | more (k g : Nat) (w : Word)
  deriving Repr

def Word.bits : Word → List Bool
  | .last n => true::T n
  | .more k g w => true::(T (3*k)++Zs (2*g+1)++w.bits)

theorem Word.bits_cons (w : Word) : w.bits = true::w.bits.tail := by cases w <;> rfl

def boundary (s : Stack) (w : Word) : Z0 := C (true::true::s.bits) w.bits

/-- Return from E: erase the current one and any complete pair blocks
    to its left, then use a triple of zeros (or the infinite blank end)
    for the E00/E01 excursion back to C. The newly created right gap is odd. -/
theorem reset (s : Stack) (R : List Bool) :
    ∃ (t : Nat) (s' : Stack) (g : Nat), 0<t ∧
      run0 table t ⟨4,true::s.bits,R⟩ =
        some (C (true::true::s'.bits) (true::(Zs (2*g+1)++R))) := by
  induction s generalizing R with
  | empty => exact ⟨9,.empty,0,by decide,rfl⟩
  | triple s => exact ⟨9,s,0,by decide,rfl⟩
  | pair s ih =>
    have h : run0 table 2 ⟨4,true::(Stack.pair s).bits,R⟩ =
        some ⟨4,true::s.bits,false::false::R⟩ := rfl
    obtain ⟨t,s',g,ht,h'⟩ := ih (false::false::R)
    have H := join0 h h'
    refine ⟨2+t,s',g+1,by omega,?_⟩
    have he : Zs (2*(g+1)+1)++R = Zs (2*g+1)++false::false::R := by
      rw [show 2*(g+1)+1=(2*g+1)+2 by omega,Zadd,List.append_assoc]
      rfl
    rw [he]; exact H

/-- Every grammar boundary has a positive-length successor in the same
    grammar, in the exact primitive projected machine semantics. -/
theorem advance (s : Stack) (w : Word) :
    ∃ (t : Nat) (s' : Stack) (w' : Word), 0<t ∧
      run0 table t (boundary s w) = some (boundary s' w') := by
  cases w with
  | last n =>
    have h := scan (n+1) (true::true::s.bits) []
    have h' := turnEnd (n+1) s.bits
    have H := join0 h h'
    obtain ⟨t,s',g,ht,h''⟩ := reset s (T (n+4))
    have hEq : T (n+1+3) = T (n+4) := by congr 1 <;> omega
    rw [hEq] at H
    have HH := join0 H h''
    refine ⟨n+1+(1+(n+1+2)+1)+t,s',.more 0 g (.last (n+3)),by omega,?_⟩
    simpa only [boundary,Word.bits,rep,List.nil_append,List.append_nil,Nat.mul_zero,Nat.zero_add,List.cons_append,List.append_assoc] using HH
  | more k g w =>
    cases g with
    | zero =>
      have h := scan (3*k+1) (true::true::s.bits) (false::w.bits)
      have h' := carryTurn (Zs (3*k)++true::true::s.bits) w.bits.tail
      rw [← w.bits_cons] at h'
      have h'' : run0 table 7
          (C (Zs (3*k+1)++true::true::s.bits) (false::w.bits)) =
          some (C (true::true::(Zs (3*k)++true::true::s.bits)) w.bits) := h'
      have H := join0 h h''
      refine ⟨3*k+1+7,Stack.zeros k (.pair s),w,by omega,?_⟩
      unfold boundary
      rw [Stack.zeros_bits]
      simpa only [Word.bits,Stack.bits,rep,List.cons_append,List.append_assoc,List.nil_append] using H
    | succ g =>
      let R := Zs (2*g+1)++w.bits
      have h := scan (3*k+1) (true::true::s.bits) (false::false::R)
      have h' := turn (3*k+1) s.bits R
      have H := join0 h h'
      obtain ⟨t,s',g',ht,h''⟩ := reset s (T (3*(k+1)+1)++R)
      have hEq : T (3*k+1+3) = T (3*(k+1)+1) := by congr 1 <;> omega
      rw [hEq] at H
      have HH := join0 H h''
      refine ⟨3*k+1+(1+(3*k+1+2)+1)+t,s',.more 0 g' (.more (k+1) g w),by omega,?_⟩
      unfold boundary
      have hGap : Zs (2*(g+1)+1) = false::false::Zs (2*g+1) := by
        rw [show 2*(g+1)+1=2+(2*g+1) by omega,Zadd]; rfl
      simp only [Word.bits,hGap,rep,Nat.mul_zero,List.cons_append,List.append_assoc,List.nil_append]
      simpa only [R,rep,List.cons_append,List.append_assoc,List.nil_append] using HH

theorem entry : run0 table 15 ⟨0,[],[]⟩ =
    some (boundary .empty (.more 0 0 (.last 2))) := rfl

theorem arbitraryLive (k : Nat) :
    ∃ (t : Nat) (s : Stack) (w : Word), k ≤ t ∧
      run0 table t ⟨0,[],[]⟩ = some (boundary s w) := by
  induction k with
  | zero => exact ⟨15,.empty,.more 0 0 (.last 2),by decide,entry⟩
  | succ k ih =>
    obtain ⟨t,s,w,ht,h⟩ := ih
    obtain ⟨n,s',w',hn,h'⟩ := advance s w
    exact ⟨t+n,s',w',by omega,join0 h h'⟩

/-- Universal over all 25 possibilities for the undefined A1 slot. -/
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,s,w,ht,hr⟩ := arbitraryLive n
  have hz : (zrun table t start).map project = some (boundary s w) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms never
#print axioms scan
#print axioms fill
#print axioms advance
#print axioms arbitraryLive
end BB6.Agent4Raw56.LE23828
