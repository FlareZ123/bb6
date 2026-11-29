import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56.LE222
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

inductive Variant where
  | lc | re | rb
  deriving DecidableEq

def shift : Variant → Nat
  | .re => 1
  | _ => 0

def cost : Variant → Nat
  | .lc => 19
  | .re => 16
  | .rb => 13

def table (v : Variant) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (match v with
      | .lc => ⟨false,false,2⟩
      | .re => ⟨false,true,4⟩
      | .rb => ⟨true,true,1⟩))
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,1⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none

abbrev T := rep [true]
abbrev Z := rep [false]
abbrev Q : List Bool := [false,true,true]
abbrev E (L R : List Bool) : Z0 := ⟨4,L,R⟩
abbrev C (L R : List Bool) : Z0 := ⟨2,L,R⟩

theorem rep_add (w : List Bool) (a b : Nat) : rep w (a+b) = rep w a ++ rep w b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [show a+1+b=a+b+1 by omega]; simp only [rep,ih,List.append_assoc]

theorem Tadd (a b : Nat) : T (a+b) = T a++T b := rep_add [true] a b
theorem Zadd (a b : Nat) : Z (a+b) = Z a++Z b := rep_add [false] a b

theorem triples (w : List Bool) (n : Nat) : rep (w++w++w) n = rep w (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (w++w++w) ++ rep (w++w++w) n = rep w (3*(n+1))
    rw [ih, show 3*(n+1)=3+3*n by omega, rep_add]
    simp only [rep,List.append_nil,List.append_assoc]

/-- Rightward C/A/F triple transfer with arbitrary untouched tails. -/
theorem scanOne (v : Variant) (L R : List Bool) :
    run0 (table v) 3 (C ([true]++L) (T 3++R)) =
    some (C ([true]++Q++L) R) := by cases v <;> rfl

theorem scan (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (table v) (3*n) (C ([true]++L) (T (3*n)++R)) =
    some (C ([true]++rep Q n++L) R) := by
  have h := sweepR (table v) 2 [true] [] [true,true,true] Q 3 (scanOne v) n L R
  have hh : rep [true,true,true] n = T (3*n) := triples [true] n
  rw [hh] at h
  simpa only [List.nil_append,List.append_assoc] using h

/-- Four-zero turn; the three cells to the right of the new E head are ones. -/
theorem turn (v : Variant) (L R : List Bool) :
    run0 (table v) 9 (C (true::false::L) (Z 4++R)) =
    some (E (false::L) (Z 2++T 3++R)) := by cases v <;> rfl

theorem turnEnd (v : Variant) (L : List Bool) :
    run0 (table v) 9 (C (true::false::L) []) =
    some (E (false::L) (Z 2++T 3)) := by cases v <;> rfl

/-- E erases a unary left run without touching either outer tail. -/
theorem erase (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (table v) n (E (T n++L) R) = some (E L (Z n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h : run0 (table v) 1 (E (T (n+1)++L) R) =
        some (E (T n++L) (false::R)) := by cases v <;> rfl
    have h' := join0 h (ih (false::R))
    rw [show 1+n=n+1 by omega] at h'
    have he : Z n++false::R=Z (n+1)++R := by
      change rep [false] n ++ ([false]++R) = rep [false] (n+1)++R
      rw [← List.append_assoc,rep_snoc]; rfl
    rw [he] at h'
    exact h'

/-- The common long-gap and blank-end turns, independent of the B1 variant
    except for a one-cell gap shift and a fixed step count. -/
theorem longTurn (v : Variant) (L R : List Bool) :
    run0 (table v) (cost v) (E (false::L) (Z 2++T 3++Z (3+shift v)++R)) =
    some (E (T (6+shift v)++L) (T 3++R)) := by cases v <;> rfl

theorem longEnd (v : Variant) (L : List Bool) :
    run0 (table v) (cost v) (E (false::L) (Z 2++T 3)) =
    some (E (T (6+shift v)++L) (T 3)) := by cases v <;> rfl

theorem shortTurn (v : Variant) (L R : List Bool) :
    run0 (table v) (cost v+4) (E (false::L) (Z 2++T 3++Z (1+shift v)++T 3++Z 2++R)) =
    some (E (T (8+shift v)++L) (T 4++R)) := by cases v <;> rfl

theorem shortEnd (v : Variant) (L : List Bool) :
    run0 (table v) (cost v+4) (E (false::L) (Z 2++T 3++Z (1+shift v)++T 3)) =
    some (E (T (8+shift v)++L) (T 4)) := by cases v <;> rfl

/-- The long carry branch begins the same C/A/F scan on the next unary run. -/
theorem carryEntry (v : Variant) (L R : List Bool) :
    run0 (table v) (cost v-4) (E (false::L) (Z 2++T 3++Z (1+shift v)++true::R)) =
    some (C (T (8+shift v)++L) R) := by cases v <;> rfl

/-- A three-zero return advances one left block. -/
theorem popEntry (v : Variant) (L R : List Bool) :
    run0 (table v) 6 (E (false::L) (Z 3++R)) =
    some (E (true::L) (T 3++R)) := by cases v <;> rfl

theorem popRun (v : Variant) (a : Nat) (L R : List Bool) :
    run0 (table v) (6+(a+1)) (E (false::T a++L) (Z 3++R)) =
    some (E L (Z (a+1)++T 3++R)) := by
  have h := join0 (popEntry v (T a++L) R) (erase v (a+1) L (T 3++R))
  simpa only [rep,List.cons_append,List.append_assoc] using h

theorem popQ (v : Variant) (L R : List Bool) :
    run0 (table v) 9 (E (Q++L) (Z 3++R)) =
    some (E L (Z 3++T 3++R)) := by simpa only [rep,List.cons_append,List.nil_append,List.append_nil,List.append_assoc] using popRun v 2 L R

theorem popMany (v : Variant) (j : Nat) (L R : List Bool) :
    run0 (table v) (9*j) (E (rep Q j++L) (Z 3++R)) =
    some (E L (Z 3++T (3*j)++R)) := by
  have h := sweepL (table v) 4 [] (Z 3) Q [true,true,true] 9 (popQ v) j L R
  have hh : rep [true,true,true] j = T (3*j) := triples [true] j
  rw [hh] at h
  simpa only [List.nil_append,List.append_assoc] using h

/-- Five macro-digits; `a` is deliberately terminal.  The long `c` branch
    is the only carry, recursively advancing the remaining digit word. -/
inductive Digits where
  | empty
  | a
  | b (j : Nat) (s : Digits)
  | c (j : Nat) (s : Digits)
  | d (j : Nat) (s : Digits)
  | e (j : Nat) (s : Digits)
  deriving DecidableEq, Repr

def encode (v : Variant) : Digits → List Bool
  | .empty => []
  | .a => Z (5+shift v)++T 3
  | .b j s => Z (7+shift v)++T (3*j+4)++encode v s
  | .c j s => Z (5+shift v)++T (3*j+7)++encode v s
  | .d j s => Z (9+shift v)++T (3*j+3)++encode v s
  | .e j s => Z (5+shift v)++T 3++Z 2++T (3*j+3)++encode v s

def cut (v : Variant) : Digits → List Bool
  | .empty => []
  | .a => Z (1+shift v)++T 3
  | .b j s => Z (3+shift v)++T (3*j+4)++encode v s
  | .c j s => Z (1+shift v)++T (3*j+7)++encode v s
  | .d j s => Z (5+shift v)++T (3*j+3)++encode v s
  | .e j s => Z (1+shift v)++T 3++Z 2++T (3*j+3)++encode v s

def advance : Digits → Digits
  | .empty => .a
  | .a => .b 0 .empty
  | .b j s => .c j s
  | .c j s => .d j (advance s)
  | .d j s => .e j s
  | .e j s => .b (j+1) s

theorem encodeCut (v : Variant) (s : Digits) :
    s = .empty ∨ encode v s = Z 4++cut v s := by
  cases s <;> cases v <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Finish the scan at the first gap or at the infinite blank end. -/
theorem turnDigits (v : Variant) (L : List Bool) (s : Digits) :
    run0 (table v) 9 (C (true::false::L) (encode v s)) =
    some (E (false::L) (Z 2++T 3++cut v s)) := by
  rcases encodeCut v s with rfl | h
  · exact turnEnd v L
  · rw [h]; exact turn v L (cut v s)


theorem scanTurn (v : Variant) (k : Nat) (L : List Bool) (s : Digits) :
    run0 (table v) (3*(k+1)+9)
      (C (true::L) (T (3*(k+1))++encode v s)) =
    some (E (rep Q (k+1)++L) (Z 2++T 3++cut v s)) := by
  have h1 := scan v (k+1) L (encode v s)
  have h2 := turnDigits v (true::true::(rep Q k++L)) s
  have h1' : run0 (table v) (3*(k+1))
      (C (true::L) (T (3*(k+1))++encode v s)) =
      some (C (true::false::true::true::(rep Q k++L)) (encode v s)) := by
    simpa only [rep,List.cons_append,List.append_assoc,List.nil_append] using h1
  have h := join0 h1' h2
  simpa only [rep,List.cons_append,List.append_assoc,List.nil_append] using h

theorem carryPrep (v : Variant) (j : Nat) (L : List Bool) (s : Digits) :
    run0 (table v) (cost v-4+(3*(j+2)+9))
      (E (false::L) (Z 2++T 3++Z (1+shift v)++T (3*j+7)++encode v s)) =
    some (E (rep Q (j+2)++T (7+shift v)++L) (Z 2++T 3++cut v s)) := by
  have h1 := carryEntry v L (T (3*(j+2))++encode v s)
  have h2 := scanTurn v (j+1) (T (7+shift v)++L) s
  have he : T (3*j+7) = true::T (3*(j+2)) := by
    rw [show 3*j+7=1+3*(j+2) by omega,Tadd]; rfl
  have he2 : T (8+shift v) = true::T (7+shift v) := by
    rw [show 8+shift v=1+(7+shift v) by omega,Tadd]; rfl
  rw [he2] at h1
  simp only [List.cons_append,List.append_assoc] at h1
  rw [he]; simp only [List.cons_append,List.append_assoc]
  have h2' : run0 (table v) (3*(j+2)+9)
      (C (true::(T (7+shift v)++L)) (T (3*(j+2))++encode v s)) =
      some (E (rep Q (j+2)++(T (7+shift v)++L)) (Z 2++T 3++cut v s)) := h2
  exact join0 h1 h2'

/-- Split the left stack into one worker block, j ordinary return blocks,
    and the enlarged final unary block. -/
theorem stackSplit (j a : Nat) (L : List Bool) :
    rep Q (j+2)++T a++L = false::T 2++(rep Q j++false::T (a+2)++L) := by
  have h : rep Q (j+1)=rep Q j++Q := (rep_snoc Q j).symm
  change Q++rep Q (j+1)++T a++L = _
  rw [h,show a+2=2+a by omega,Tadd]
  simp only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil]

theorem eraseAfter (v : Variant) (a b k : Nat) (L Rin Rout : List Bool)
    (h : run0 (table v) k (E (false::T a++L) Rin) =
      some (E (T b++T a++L) Rout)) :
    run0 (table v) (k+(b+a)) (E (false::T a++L) Rin) =
      some (E L (Z (b+a)++Rout)) := by
  have h' := erase v (b+a) L Rout
  rw [Tadd] at h'
  exact join0 h h'

/-- Every encoded digit word advances, with a framed left unary run of
    arbitrary length. The only recursive call consumes the strict suffix
    of a carry digit. All costs count actual individual transitions. -/
theorem worker (v : Variant) (s : Digits) (a : Nat) (L : List Bool) :
    ∃ n, 0<n ∧ run0 (table v) n
      (E (false::T a++L) (Z 2++T 3++cut v s)) =
      some (E L (Z (a+1)++encode v (advance s))) := by
  induction s generalizing a L with
  | empty =>
    have h := eraseAfter v a (6+shift v) (cost v) L (Z 2++T 3) (T 3)
      (by simpa only [List.cons_append,List.append_assoc] using longEnd v (T a++L))
    refine ⟨cost v+(6+shift v+a),by omega,?_⟩
    simp only [cut,advance,encode,List.append_nil]
    rw [← List.append_assoc (Z (a+1)) (Z (5+shift v)) (T 3),← Zadd,
      show a+1+(5+shift v)=6+shift v+a by omega]
    exact h
  | a =>
    have h := eraseAfter v a (8+shift v) (cost v+4) L _ (T 4)
      (by simpa only [List.cons_append,List.append_assoc] using shortEnd v (T a++L))
    refine ⟨cost v+4+(8+shift v+a),by omega,?_⟩
    simp only [cut,advance,encode,Nat.mul_zero,Nat.zero_add,List.append_nil,List.append_assoc]
    rw [← List.append_assoc (Z (a+1)) (Z (7+shift v)) (T 4),← Zadd,
      show a+1+(7+shift v)=8+shift v+a by omega]
    simpa only [List.append_assoc] using h
  | b j s ih =>
    have h := eraseAfter v a (6+shift v) (cost v) L _ _
      (by simpa only [List.cons_append,List.append_assoc] using longTurn v (T a++L) (T (3*j+4)++encode v s))
    refine ⟨cost v+(6+shift v+a),by omega,?_⟩
    simp only [cut,advance,encode,List.append_assoc]
    rw [← List.append_assoc (Z (a+1)) (Z (5+shift v)),← Zadd,
      show a+1+(5+shift v)=6+shift v+a by omega,
      show 3*j+7=3+(3*j+4) by omega,Tadd 3 (3*j+4)]
    simpa only [List.append_assoc] using h
  | d j s ih =>
    have h := eraseAfter v a (6+shift v) (cost v) L _ _
      (by simpa only [List.cons_append,List.append_assoc] using longTurn v (T a++L) (Z 2++T (3*j+3)++encode v s))
    refine ⟨cost v+(6+shift v+a),by omega,?_⟩
    simp only [cut,advance,encode,List.append_assoc]
    rw [show 5+shift v=3+shift v+2 by omega,Zadd (3+shift v) 2]
    simp only [List.append_assoc]
    rw [← List.append_assoc (Z (a+1)) (Z (3+shift v)), ← Zadd,
      ← List.append_assoc (Z (a+1+(3+shift v))) (Z 2),← Zadd,
      show a+1+(3+shift v)+2=6+shift v+a by omega]
    simpa only [List.append_assoc] using h
  | e j s ih =>
    have h := eraseAfter v a (8+shift v) (cost v+4) L _ _
      (by simpa only [List.cons_append,List.append_assoc] using shortTurn v (T a++L) (T (3*j+3)++encode v s))
    refine ⟨cost v+4+(8+shift v+a),by omega,?_⟩
    simp only [cut,advance,encode,List.append_assoc]
    rw [← List.append_assoc (Z (a+1)) (Z (7+shift v)),← Zadd,
      show a+1+(7+shift v)=8+shift v+a by omega,
      show 3*(j+1)+4=4+(3*j+3) by omega,Tadd 4 (3*j+3)]
    simpa only [List.append_assoc] using h
  | c j s ih =>
    let b := 9+shift v+a
    let L' := rep Q j++false::T b++L
    have h1 := carryPrep v j (T a++L) s
    have hL : rep Q (j+2)++T (7+shift v)++(T a++L) = false::T 2++L' := by
      change _ = false::T 2++(rep Q j++false::T (9+shift v+a)++L)
      have hsplit := stackSplit j (7+shift v+a) L
      rw [Tadd] at hsplit
      have he : 7+shift v+a+2 = 9+shift v+a := by omega
      rw [he] at hsplit
      simpa only [List.append_assoc] using hsplit
    rw [hL] at h1
    obtain ⟨n,hn,h2⟩ := ih 2 L'
    have h3 := popMany v j (false::T b++L) (encode v (advance s))
    have h4 := popRun v b L (T (3*j)++encode v (advance s))
    have h12 := join0 h1 h2
    have h23 : run0 (table v) (9*j) (E L' (Z (2+1)++encode v (advance s))) =
        some (E (false::T b++L) (Z 3++T (3*j)++encode v (advance s))) := by simpa only [L',List.append_assoc] using h3
    have h123 := join0 h12 h23
    have h := join0 h123 (by simpa only [List.append_assoc] using h4)
    refine ⟨cost v-4+(3*(j+2)+9)+n+9*j+(6+(b+1)),by omega,?_⟩
    simp only [cut,advance,encode,List.append_assoc]
    rw [← List.append_assoc (Z (a+1)) (Z (9+shift v)),← Zadd,
      show a+1+(9+shift v)=b+1 by dsimp [b]; omega,
      show 3*j+3=3+3*j by omega,Tadd 3 (3*j)]
    simpa only [List.append_assoc,List.cons_append] using h


/-- Entry to the unary scan from an exact blank-left epoch boundary. -/
theorem rootEntry (v : Variant) (R : List Bool) :
    run0 (table v) 3 (E [true] (true::R)) = some (C (T 3) R) := by cases v <;> rfl

def root (v : Variant) (j : Nat) (s : Digits) : Z0 :=
  E [true] (T (3*(j+2)+1)++encode v s)

theorem rootPrep (v : Variant) (j : Nat) (s : Digits) :
    run0 (table v) (3+(3*(j+2)+9)) (root v j s) =
    some (E (rep Q (j+2)++T 2) (Z 2++T 3++cut v s)) := by
  have h1 := rootEntry v (T (3*(j+2))++encode v s)
  have h2 := scanTurn v (j+1) (T 2) s
  have h := join0 h1 h2
  have he : T (3*(j+2)+1)=true::T (3*(j+2)) := by
    rw [show 3*(j+2)+1=1+3*(j+2) by omega,Tadd]; rfl
  unfold root
  rw [he]
  simpa only [List.cons_append,List.append_assoc] using h

theorem norm7 (v : Variant) (R : List Bool) :
    run0 (table v) 7 (E [] (Z 5++R)) =
    some (E [] (Z 1++T 3++Z 2++R)) := by cases v <;> rfl

theorem norm13 (v : Variant) (R : List Bool) :
    run0 (table v) 13 (E [] (Z 1++T 3++Z 2++R)) =
    some (E [] (Z 3++T 4++R)) := by cases v <;> rfl

theorem norm6 (v : Variant) (R : List Bool) :
    run0 (table v) 6 (E [] (Z 3++R)) =
    some (E [true] (T 3++R)) := by cases v <;> rfl

theorem norm (v : Variant) (R : List Bool) :
    run0 (table v) 26 (E [] (Z 5++R)) = some (E [true] (T 7++R)) := by
  have h := join0 (join0 (norm7 v R) (norm13 v R)) (norm6 v (T 4++R))
  rw [show 7=3+4 by decide,Tadd 3 4]
  simpa only [List.append_assoc] using h

/-- One exact full epoch grows the leading unary counter by three and
    advances the recursively encoded digit suffix. -/
theorem epoch (v : Variant) (j : Nat) (s : Digits) :
    ∃ n, 0<n ∧ run0 (table v) n (root v j s) = some (root v (j+1) (advance s)) := by
  let L := rep Q j++(false::T 4)
  have h1 := rootPrep v j s
  have hL : rep Q (j+2)++T 2 = false::T 2++L := by
    simpa only [List.append_nil,List.append_assoc] using stackSplit j 2 []
  rw [hL] at h1
  obtain ⟨n,hn,h2⟩ := worker v s 2 L
  have h3 := popMany v j (false::T 4) (encode v (advance s))
  have h4 := popRun v 4 [] (T (3*j)++encode v (advance s))
  have h12 := join0 h1 h2
  have h123 := join0 h12 h3
  have h1234 := join0 h123 (by simpa only [List.append_assoc,List.append_nil] using h4)
  have h5 := norm v (T 3++T (3*j)++encode v (advance s))
  have h := join0 h1234 (by simpa only [List.append_assoc] using h5)
  refine ⟨3+(3*(j+2)+9)+n+9*j+(6+(4+1))+26,by omega,?_⟩
  unfold root at h ⊢
  rw [show 3*(j+1+2)+1=7+(3+3*j) by omega,Tadd 7 (3+3*j),Tadd 3 (3*j)]
  simpa only [List.append_assoc] using h

theorem entry (v : Variant) :
    run0 (table v) 26 ⟨0,[],[]⟩ = some (root v 0 .empty) := by cases v <;> rfl

theorem arbitraryLive (v : Variant) (k : Nat) :
    ∃ t j s, k ≤ t ∧ run0 (table v) t ⟨0,[],[]⟩ = some (root v j s) := by
  induction k with
  | zero => exact ⟨26,0,.empty,by decide,entry v⟩
  | succ k ih =>
    obtain ⟨t,j,s,ht,h⟩ := ih
    obtain ⟨n,hn,h'⟩ := epoch v j s
    exact ⟨t+n,j+1,advance s,by omega,join0 h h'⟩

/-- This is universal over the unqueried F0 slot, including a halt action.
    It is an all-time result in the original machine semantics. -/
theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro k
  obtain ⟨t,j,s,ht,hr⟩ := arbitraryLive v k
  have hz : (zrun (table v) t start).map project = some (root v j s) :=
    (run_project (table v) t start).trans hr
  cases h : zrun (table v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table v) m hm t start z h
    rw [start_embed] at H
    rw [show t=k+(t-k) by omega,run_append] at H
    cases he : run m k blank with
    | none => simp [he] at H
    | some c => rfl

namespace M22237
abbrev table := LE222.table .lc
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := LE222.never .lc m hm
end M22237
namespace M22241
abbrev table := LE222.table .re
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := LE222.never .re m hm
end M22241
namespace M22244
abbrev table := LE222.table .rb
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := LE222.never .rb m hm
end M22244

#print axioms worker
#print axioms epoch
#print axioms never
#print axioms M22237.never
#print axioms M22241.never
#print axioms M22244.never
end BB6.Agent4Raw56.LE222
