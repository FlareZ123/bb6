import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55OLF0LC
open BB6Coverage BB6Coverage.Agent31Pump

-- Independent digit and terminal alphabets; the carry record is on the left.
namespace StackCounter
abbrev C := (2 : Fin 6)
abbrev pre : List Bool := [false,false]
abbrev record : List Bool := [false,false,false,true]
def encode {D T : Type} (digit : D → List Bool) (terminal : T → List Bool) (w : List D × T) :=
  w.1.flatMap digit ++ terminal w.2
def inc {D T : Type} (zero : D) (next : D → Option D) (endNext : T → List D × T) : List D × T → List D × T
  | ([], t) => endNext t
  | (d::ds, t) => match next d with
    | some e => (e::ds,t)
    | none => let w := inc zero next endNext (ds,t); (zero::w.1,w.2)
def Live (p : PartialMachine) (x y : Z0) := ∃ n, 0 < n ∧ run0 p n x = some y
theorem liveJoin {p : PartialMachine} {x y z : Z0} (a : Live p x y) (b : Live p y z) : Live p x z := by
  obtain ⟨m,hm,h⟩ := a
  obtain ⟨n,hn,g⟩ := b
  exact ⟨m+n,by omega,join0 h g⟩
structure Spec (D T : Type) where
  p : PartialMachine
  digit : D → List Bool
  terminal : T → List Bool
  zero : D
  next : D → Option D
  endNext : T → List D × T
  enter : ∀ R, Live p ⟨C,[true],pre++R⟩ ⟨C,[false,true,true],R⟩
  turn : ∀ d e, next d = some e → ∀ L R, Live p ⟨C,false::true::L,digit d++R⟩ ⟨C,L,pre++digit e++R⟩
  carry : ∀ d, next d = none → ∀ L R, Live p ⟨C,false::true::L,digit d++R⟩ ⟨C,false::true::(record++L),R⟩
  returnRecord : ∀ L R, Live p ⟨C,record++L,pre++R⟩ ⟨C,L,pre++digit zero++R⟩
  finish : ∀ t L, Live p ⟨C,false::true::L,terminal t⟩ ⟨C,L,pre++encode digit terminal (endNext t)⟩
theorem advanceAux {D T : Type} (s : Spec D T) (ds : List D) (t : T) (L : List Bool) :
    Live s.p ⟨C,false::true::L,encode s.digit s.terminal (ds,t)⟩
      ⟨C,L,pre++encode s.digit s.terminal (inc s.zero s.next s.endNext (ds,t))⟩ := by
  induction ds generalizing L with
  | nil => simpa [encode,inc] using s.finish t L
  | cons d ds ih =>
    cases h : s.next d with
    | some e =>
      simpa only [encode,inc,h,List.flatMap_cons,List.append_assoc] using s.turn d e h L (encode s.digit s.terminal (ds,t))
    | none =>
      have h1 := s.carry d h L (encode s.digit s.terminal (ds,t))
      have h2 := ih (record++L)
      have h3 := s.returnRecord L (encode s.digit s.terminal (inc s.zero s.next s.endNext (ds,t)))
      have H := liveJoin (liveJoin h1 h2) h3
      simpa only [encode,inc,h,List.flatMap_cons,List.append_assoc] using H
def frame {D T : Type} (s : Spec D T) (w : List D × T) : Z0 := ⟨C,[true],pre++encode s.digit s.terminal w⟩
theorem advance {D T : Type} (s : Spec D T) (w : List D × T) : Live s.p (frame s w) (frame s (inc s.zero s.next s.endNext w)) := by
  obtain ⟨ds,t⟩ := w
  exact liveJoin (s.enter _) (advanceAux s ds t [true])
def word {D T : Type} (s : Spec D T) (w : List D × T) : Nat → List D × T
  | 0 => w
  | n+1 => inc s.zero s.next s.endNext (word s w n)
noncomputable def cost {D T : Type} (s : Spec D T) (w : List D × T) (n : Nat) := Classical.choose (advance s (word s w n))
theorem positive {D T : Type} (s : Spec D T) (w : List D × T) (n : Nat) : 0 < cost s w n := (Classical.choose_spec (advance s (word s w n))).1
theorem growth {D T : Type} (s : Spec D T) (w : List D × T) (n : Nat) : run0 s.p (cost s w n) (frame s (word s w n)) = some (frame s (word s w (n+1))) := (Classical.choose_spec (advance s (word s w n))).2
#print axioms growth
end StackCounter

namespace FourCell
open StackCounter
inductive Kind where | m158 | m159 | m221
def table (k : Kind) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => match k with | .m158 => some (some ⟨false,false,4⟩) | .m159 => some (some ⟨false,false,5⟩) | .m221 => none
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some (match k with | .m221 => ⟨false,true,5⟩ | _ => ⟨false,true,1⟩))
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,false,2⟩)
  | 5,true => match k with | .m221 => some (some ⟨true,true,2⟩) | _ => none
  | _,_ => none
abbrev d0 : List Bool := [true,true,true,false]
abbrev d1 : List Bool := [true,false,true,false]
abbrev d2 : List Bool := [true,true,false,false]
abbrev d3 : List Bool := [true,false,false,false]
theorem enter (k : Kind) (R : List Bool) : Live (table k) ⟨C,[true],pre++R⟩ ⟨C,[false,true,true],R⟩ := ⟨2,by decide,by cases k <;> rfl⟩
theorem turn0 (k : Kind) (L R : List Bool) : Live (table k) ⟨C,false::true::L,d0++R⟩ ⟨C,L,pre++d1++R⟩ := ⟨10,by decide,by cases k <;> rfl⟩
theorem returnRecord (k : Kind) (L R : List Bool) : Live (table k) ⟨C,record++L,pre++R⟩ ⟨C,L,pre++d0++R⟩ := ⟨8,by decide,by cases k <;> rfl⟩
theorem carry158 (L R : List Bool) : Live (table .m158) ⟨C,false::true::L,d1++R⟩ ⟨C,false::true::(record++L),R⟩ := ⟨6,by decide,rfl⟩
theorem carry221 (L R : List Bool) : Live (table .m221) ⟨C,false::true::L,d1++R⟩ ⟨C,false::true::(record++L),R⟩ := ⟨4,by decide,rfl⟩
theorem carry159 (L R : List Bool) : Live (table .m159) ⟨C,false::true::L,d3++R⟩ ⟨C,false::true::(record++L),R⟩ := ⟨4,by decide,rfl⟩
theorem turn159a (L R : List Bool) : Live (table .m159) ⟨C,false::true::L,d1++R⟩ ⟨C,L,pre++d2++R⟩ := ⟨12,by decide,rfl⟩
theorem turn159b (L R : List Bool) : Live (table .m159) ⟨C,false::true::L,d2++R⟩ ⟨C,L,pre++d3++R⟩ := ⟨10,by decide,rfl⟩
theorem finish158 (L : List Bool) : Live (table .m158) ⟨C,false::true::L,[true]⟩ ⟨C,L,pre++d0++[true]⟩ := ⟨18,by decide,rfl⟩
theorem finish159 (L : List Bool) : Live (table .m159) ⟨C,false::true::L,[true]⟩ ⟨C,L,pre++d0++[true]⟩ := ⟨18,by decide,rfl⟩
theorem finish221a (L : List Bool) : Live (table .m221) ⟨C,false::true::L,[true]⟩ ⟨C,L,pre++[true,true,true]⟩ := ⟨12,by decide,rfl⟩
theorem finish221b (L : List Bool) : Live (table .m221) ⟨C,false::true::L,[true,true,true]⟩ ⟨C,L,pre++[true,false,true]⟩ := ⟨10,by decide,rfl⟩
theorem finish221c (L : List Bool) : Live (table .m221) ⟨C,false::true::L,[true,false,true]⟩ ⟨C,L,pre++d0++[true]⟩ := ⟨18,by decide,rfl⟩
def binaryDigit (d : Bool) := if d then d1 else d0
def binaryNext (d : Bool) := if d then none else some true
def s158 : Spec Bool Unit where
  p := table .m158
  digit := binaryDigit
  terminal := fun _ => [true]
  zero := false
  next := binaryNext
  endNext := fun _ => ([false],())
  enter := enter .m158
  turn := by intro d e h L R; cases d <;> cases e <;> first | exact turn0 .m158 L R | contradiction
  carry := by intro d h L R; cases d <;> first | exact carry158 L R | contradiction
  returnRecord := returnRecord .m158
  finish := by intro t L; exact finish158 L
inductive Digit where | z | a | b | c
def fourDigit : Digit → List Bool | .z => d0 | .a => d1 | .b => d2 | .c => d3
def fourNext : Digit → Option Digit | .z => some .a | .a => some .b | .b => some .c | .c => none
def s159 : Spec Digit Unit where
  p := table .m159
  digit := fourDigit
  terminal := fun _ => [true]
  zero := .z
  next := fourNext
  endNext := fun _ => ([.z],())
  enter := enter .m159
  turn := by intro d e h L R; cases d <;> cases e <;> simp [fourNext] at h <;> first | exact turn0 .m159 L R | exact turn159a L R | exact turn159b L R
  carry := by intro d h L R; cases d <;> first | exact carry159 L R | contradiction
  returnRecord := returnRecord .m159
  finish := by intro t L; exact finish159 L
inductive Tail where | t0 | t1 | t2
def tailCode : Tail → List Bool | .t0 => [true] | .t1 => [true,true,true] | .t2 => [true,false,true]
def tailNext : Tail → List Bool × Tail | .t0 => ([],.t1) | .t1 => ([],.t2) | .t2 => ([false],.t0)
def s221 : Spec Bool Tail where
  p := table .m221
  digit := binaryDigit
  terminal := tailCode
  zero := false
  next := binaryNext
  endNext := tailNext
  enter := enter .m221
  turn := by intro d e h L R; cases d <;> cases e <;> first | exact turn0 .m221 L R | contradiction
  carry := by intro d h L R; cases d <;> first | exact carry221 L R | contradiction
  returnRecord := returnRecord .m221
  finish := by intro t L; cases t <;> first | exact finish221a L | exact finish221b L | exact finish221c L
theorem first158 : run0 (table .m158) 8 ⟨0,[],[]⟩ = some (frame s158 ([],())) := by rfl
theorem first159 : run0 (table .m159) 8 ⟨0,[],[]⟩ = some (frame s159 ([],())) := by rfl
theorem first221 : run0 (table .m221) 8 ⟨0,[],[]⟩ = some (frame s221 ([],.t0)) := by rfl
#print axioms s158
#print axioms s159
#print axioms s221
end FourCell
end BB6.Agent9Raw55OLF0LC

namespace BB6.Agent9Raw55OLF0LC.ThreeCell
open BB6Coverage BB6Coverage.Agent31Pump StackCounter
inductive Kind where | m191 | m192 | m194
def table (k : Kind) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => match k with | .m191 => some (some ⟨false,false,4⟩) | .m192 => some (some ⟨false,false,5⟩) | .m194 => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (match k with | .m194 => ⟨true,false,4⟩ | _ => ⟨true,false,0⟩))
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,2⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,false,2⟩)
  | _,_ => none
abbrev z : List Bool := [false]
abbrev o : List Bool := [true]
abbrev d0 : List Bool := [true,true,true]
abbrev d1 : List Bool := [true,false,true]
abbrev d2 : List Bool := [true,true,false]
abbrev d3 : List Bool := [true,false,false]
theorem rep_add (P : List Bool) (n m : Nat) : rep P (n+m) = rep P n++rep P m := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [show n+1+m=n+m+1 by omega,rep,ih,rep,List.append_assoc]
def inner (n : Nat) (L R : List Bool) : Z0 := ⟨C,false::(rep z n++true::L),R⟩
theorem enter (k : Kind) (R : List Bool) : Live (table k) ⟨C,[true],pre++R⟩ (inner 0 [true] R) := ⟨2,by decide,by cases k <;> rfl⟩
theorem scan (k : Kind) (L R : List Bool) : run0 (table k) 1 ⟨3,[]++z++L,[]++R⟩ = some ⟨3,[]++L,[]++o++R⟩ := by cases k <;> rfl
theorem finishD (k : Kind) (L R : List Bool) : run0 (table k) 3 ⟨3,true::L,true::R⟩ = some ⟨C,L,pre++R⟩ := by cases k <;> rfl
theorem dreturn (k : Kind) (n : Nat) (L R : List Bool) : run0 (table k) (n+4) ⟨3,rep z (n+1)++true::L,R⟩ = some ⟨C,L,pre++rep o n++R⟩ := by
  have h := sweepL (table k) 3 [] [] z o 1 (scan k) (n+1) (true::L) R
  simp only [List.nil_append,Nat.one_mul] at h
  have H := join0 h (finishD k L (rep o n++R))
  rw [show n+1+3=n+4 by omega] at H
  simpa only [List.append_assoc] using H
theorem prepReturn (k : Kind) (L R : List Bool) : run0 (table k) 1 ⟨C,false::L,pre++R⟩ = some ⟨3,false::false::L,false::R⟩ := by cases k <;> rfl
theorem returnZeros (k : Kind) (n : Nat) (L R : List Bool) :
    run0 (table k) (n+6) (inner n L (pre++R)) = some ⟨C,L,pre++rep o n++[true,false]++R⟩ := by
  have h1 := prepReturn k (rep z n++true::L) R
  have H := join0 h1 (dreturn k (n+1) L (false::R))
  rw [show 1+(n+1+4)=n+6 by omega] at H
  have hr : rep o (n+1)++false::R = rep o n++[true,false]++R := by
    rw [rep_add o n 1]
    simp only [List.append_assoc,rep,List.nil_append,List.cons_append]
  simp only [List.append_assoc] at H hr
  rw [hr] at H
  simpa only [inner,List.append_assoc] using H
theorem turnOne (k : Kind) (L R : List Bool) : run0 (table k) 4 ⟨C,false::L,true::true::R⟩ = some ⟨C,false::L,pre++R⟩ := by cases k <;> rfl
theorem turn0 (k : Kind) (n : Nat) (L R : List Bool) : Live (table k) (inner n L (d0++R)) ⟨C,L,pre++rep o n++d1++R⟩ := by
  have H := join0 (turnOne k (rep z n++true::L) (true::R)) (returnZeros k n L (true::R))
  exact ⟨4+(n+6),by omega,by simpa only [inner,d0,d1,List.append_assoc,List.cons_append,List.nil_append] using H⟩
theorem turn2 (k : Kind) (n : Nat) (L R : List Bool) : Live (table k) (inner n L (d2++R)) ⟨C,L,pre++rep o n++d3++R⟩ := by
  have H := join0 (turnOne k (rep z n++true::L) (false::R)) (returnZeros k n L (false::R))
  exact ⟨4+(n+6),by omega,by simpa only [inner,d2,d3,List.append_assoc,List.cons_append,List.nil_append] using H⟩
theorem turnOne192 (L R : List Bool) : run0 (table .m192) 7 ⟨C,false::L,d1++true::R⟩ = some ⟨C,false::false::L,pre++true::R⟩ := by rfl
theorem turnOne194 (L R : List Bool) : run0 (table .m194) 7 ⟨C,false::L,d1++true::R⟩ = some ⟨C,false::false::L,pre++true::R⟩ := by rfl
theorem turn1 (k : Kind) (hk : k = .m192 ∨ k = .m194) (n : Nat) (L R : List Bool) : Live (table k) (inner n L (d1++true::R)) ⟨C,L,pre++rep o n++d2++true::R⟩ := by
  have h1 : run0 (table k) 7 (inner n L (d1++true::R)) = some (inner (n+1) L (pre++true::R)) := by
    rcases hk with rfl | rfl
    · exact turnOne192 (rep z n++true::L) R
    · exact turnOne194 (rep z n++true::L) R
  have H := join0 h1 (returnZeros k (n+1) L (true::R))
  rw [rep_add o n 1] at H
  exact ⟨7+(n+1+6),by omega,by simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using H⟩
theorem carry191 (n : Nat) (L R : List Bool) : Live (table .m191) (inner n L (d1++true::R)) (inner (n+3) L (true::R)) := ⟨7,by decide,rfl⟩
theorem carry192 (n : Nat) (L R : List Bool) : Live (table .m192) (inner n L (d3++true::R)) (inner (n+3) L (true::R)) := ⟨3,by decide,rfl⟩
theorem carry194 (n : Nat) (L R : List Bool) : Live (table .m194) (inner n L (d3++true::R)) (inner (n+3) L (true::R)) := ⟨3,by decide,rfl⟩
theorem endPrep (k : Kind) (L : List Bool) : run0 (table k) 4 ⟨C,false::L,[true]⟩ = some ⟨3,[false,false,false,false,false]++L,[]⟩ := by cases k <;> rfl
theorem endTurn (k : Kind) (n : Nat) (L : List Bool) : Live (table k) (inner n L [true]) ⟨C,L,pre++rep o n++d0++[true]⟩ := by
  have h1 := endPrep k (rep z n++true::L)
  have h2 := dreturn k (n+4) L []
  have H := join0 h1 h2
  rw [rep_add o n 4] at H
  exact ⟨4+(n+4+4),by omega,by simpa only [inner,rep,o,d0,List.cons_append,List.append_assoc,List.nil_append,List.append_nil] using H⟩
structure Spec (D : Type) where
  k : Kind
  digit : D → List Bool
  zero : D
  next : D → Option D
  zeroCode : digit zero = d0
  headOne : ∀ d, ∃ r, digit d = true::r
  turn : ∀ d e, next d = some e → ∀ n L R, Live (table k) (inner n L (digit d++true::R)) ⟨C,L,pre++rep o n++digit e++true::R⟩
  carry : ∀ d, next d = none → ∀ n L R, Live (table k) (inner n L (digit d++true::R)) (inner (n+3) L (true::R))
def code {D : Type} (s : Spec D) (ds : List D) := ds.flatMap s.digit ++ [true]
def inc {D : Type} (s : Spec D) : List D → List D
  | [] => [s.zero]
  | d::ds => match s.next d with | some e => e::ds | none => s.zero::inc s ds
theorem codeHead {D : Type} (s : Spec D) (ds : List D) : ∃ R, code s ds = true::R := by
  cases ds with
  | nil => exact ⟨[],rfl⟩
  | cons d ds =>
    obtain ⟨r,h⟩ := s.headOne d
    refine ⟨r++code s ds,?_⟩
    simp only [code,List.flatMap_cons,h,List.cons_append,List.append_assoc]
theorem advanceAux {D : Type} (s : Spec D) (ds : List D) (n : Nat) (L : List Bool) :
    Live (table s.k) (inner n L (code s ds)) ⟨C,L,pre++rep o n++code s (inc s ds)⟩ := by
  induction ds generalizing n with
  | nil => simpa only [code,inc,List.flatMap_cons,List.flatMap_nil,List.nil_append,List.append_nil,s.zeroCode,List.append_assoc] using endTurn s.k n L
  | cons d ds ih =>
    obtain ⟨R,hr⟩ := codeHead s ds
    have hc : code s (d::ds) = s.digit d++true::R := by
      simp only [code,List.flatMap_cons,List.append_assoc]
      change s.digit d++code s ds = _
      rw [hr]
    rw [hc]
    cases h : s.next d with
    | some e =>
      have H := s.turn d e h n L R
      have he : code s (inc s (d::ds)) = s.digit e++true::R := by
        simp only [inc,h]
        simp only [code,List.flatMap_cons,List.append_assoc]
        change s.digit e++code s ds = _
        rw [hr]
      rw [he]
      simpa only [List.append_assoc] using H
    | none =>
      have h1 := s.carry d h n L R
      have h2 := ih (n+3)
      rw [hr] at h2
      have H := liveJoin h1 h2
      have he : code s (inc s (d::ds)) = d0++code s (inc s ds) := by
        simp only [inc,h,code,List.flatMap_cons,s.zeroCode,List.append_assoc]
      rw [he]
      rw [rep_add o n 3] at H
      simpa only [rep,o,d0,List.cons_append,List.append_assoc,List.nil_append] using H
def frame {D : Type} (s : Spec D) (ds : List D) : Z0 := ⟨C,[true],pre++code s ds⟩
theorem advance {D : Type} (s : Spec D) (ds : List D) : Live (table s.k) (frame s ds) (frame s (inc s ds)) := by
  have H := liveJoin (enter s.k (code s ds)) (advanceAux s ds 0 [true])
  simpa only [frame,rep,List.append_nil,List.nil_append] using H
def word {D : Type} (s : Spec D) : Nat → List D
  | 0 => []
  | n+1 => inc s (word s n)
noncomputable def cost {D : Type} (s : Spec D) (n : Nat) := Classical.choose (advance s (word s n))
theorem positive {D : Type} (s : Spec D) (n : Nat) : 0 < cost s n := (Classical.choose_spec (advance s (word s n))).1
theorem growth {D : Type} (s : Spec D) (n : Nat) : run0 (table s.k) (cost s n) (frame s (word s n)) = some (frame s (word s (n+1))) := (Classical.choose_spec (advance s (word s n))).2
def s191 : Spec Bool where
  k := .m191
  digit := fun b => if b then d1 else d0
  zero := false
  next := FourCell.binaryNext
  zeroCode := rfl
  headOne := by intro b; cases b <;> exact ⟨_,rfl⟩
  turn := by intro d e h n L R; cases d <;> cases e <;> first | exact turn0 .m191 n L (true::R) | contradiction
  carry := by intro d h n L R; cases d <;> first | exact carry191 n L R | contradiction
def s192194 (k : Kind) (hk : k=.m192 ∨ k=.m194) : Spec FourCell.Digit where
  k := k
  digit := fun d => match d with | .z => d0 | .a => d1 | .b => d2 | .c => d3
  zero := .z
  next := FourCell.fourNext
  zeroCode := rfl
  headOne := by intro d; cases d <;> exact ⟨_,rfl⟩
  turn := by intro d e h n L R; cases d <;> cases e <;> simp [FourCell.fourNext] at h <;> first | exact turn0 k n L (true::R) | exact turn1 k hk n L R | exact turn2 k n L (true::R)
  carry := by intro d h n L R; cases d <;> simp [FourCell.fourNext] at h; rcases hk with rfl | rfl; exact carry192 n L R; exact carry194 n L R
def s192 := s192194 .m192 (Or.inl rfl)
def s194 := s192194 .m194 (Or.inr rfl)
theorem first191 : run0 (table .m191) 8 ⟨0,[],[]⟩ = some (frame s191 []) := by rfl
theorem first192 : run0 (table .m192) 8 ⟨0,[],[]⟩ = some (frame s192 []) := by rfl
theorem first194 : run0 (table .m194) 8 ⟨0,[],[]⟩ = some (frame s194 []) := by rfl
#print axioms growth
#print axioms s191
#print axioms s192
#print axioms s194
end BB6.Agent9Raw55OLF0LC.ThreeCell

namespace BB6.Agent9Raw55OLF0LC.M158
open BB6Coverage BB6Coverage.Agent31Pump
abbrev table := FourCell.table .m158
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => StackCounter.frame FourCell.s158 (StackCounter.word FourCell.s158 ([],()) n))
    8 (StackCounter.cost FourCell.s158 ([],())) FourCell.first158
    (StackCounter.positive FourCell.s158 ([],())) (StackCounter.growth FourCell.s158 ([],())) m hm
#print axioms never
end BB6.Agent9Raw55OLF0LC.M158

namespace BB6.Agent9Raw55OLF0LC.M159
open BB6Coverage BB6Coverage.Agent31Pump
abbrev table := FourCell.table .m159
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => StackCounter.frame FourCell.s159 (StackCounter.word FourCell.s159 ([],()) n))
    8 (StackCounter.cost FourCell.s159 ([],())) FourCell.first159
    (StackCounter.positive FourCell.s159 ([],())) (StackCounter.growth FourCell.s159 ([],())) m hm
#print axioms never
end BB6.Agent9Raw55OLF0LC.M159

namespace BB6.Agent9Raw55OLF0LC.M221
open BB6Coverage BB6Coverage.Agent31Pump
abbrev table := FourCell.table .m221
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => StackCounter.frame FourCell.s221 (StackCounter.word FourCell.s221 ([],FourCell.Tail.t0) n))
    8 (StackCounter.cost FourCell.s221 ([],FourCell.Tail.t0)) FourCell.first221
    (StackCounter.positive FourCell.s221 ([],FourCell.Tail.t0)) (StackCounter.growth FourCell.s221 ([],FourCell.Tail.t0)) m hm
#print axioms never
end BB6.Agent9Raw55OLF0LC.M221

namespace BB6.Agent9Raw55OLF0LC.M191
open BB6Coverage BB6Coverage.Agent31Pump
abbrev table := ThreeCell.table .m191
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => ThreeCell.frame ThreeCell.s191 (ThreeCell.word ThreeCell.s191 n))
    8 (ThreeCell.cost ThreeCell.s191) ThreeCell.first191
    (ThreeCell.positive ThreeCell.s191) (ThreeCell.growth ThreeCell.s191) m hm
#print axioms never
end BB6.Agent9Raw55OLF0LC.M191

namespace BB6.Agent9Raw55OLF0LC.M192
open BB6Coverage BB6Coverage.Agent31Pump
abbrev table := ThreeCell.table .m192
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => ThreeCell.frame ThreeCell.s192 (ThreeCell.word ThreeCell.s192 n))
    8 (ThreeCell.cost ThreeCell.s192) ThreeCell.first192
    (ThreeCell.positive ThreeCell.s192) (ThreeCell.growth ThreeCell.s192) m hm
#print axioms never
end BB6.Agent9Raw55OLF0LC.M192

namespace BB6.Agent9Raw55OLF0LC.M194
open BB6Coverage BB6Coverage.Agent31Pump
abbrev table := ThreeCell.table .m194
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => ThreeCell.frame ThreeCell.s194 (ThreeCell.word ThreeCell.s194 n))
    8 (ThreeCell.cost ThreeCell.s194) ThreeCell.first194
    (ThreeCell.positive ThreeCell.s194) (ThreeCell.growth ThreeCell.s194) m hm
#print axioms never
end BB6.Agent9Raw55OLF0LC.M194

namespace BB6.Agent9Raw55OLF0LC.M8
open BB6Coverage BB6Coverage.Agent31Pump StackCounter FourCell
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,1⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,false,2⟩)
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none
def code (ds : List Digit) := ds.flatMap fourDigit ++ [true]
def inc : List Digit → List Digit
  | [] => [.z]
  | d::ds => match fourNext d with | some e => e::ds | none => .z::inc ds
theorem turn0 (L R : List Bool) : Live table ⟨C,false::true::L,d0++R⟩ ⟨C,L,pre++d1++R⟩ := ⟨10,by decide,rfl⟩
theorem turn1 (L R : List Bool) : Live table ⟨C,false::true::L,d1++R⟩ ⟨C,L,pre++d2++R⟩ := ⟨12,by decide,rfl⟩
theorem turn2 (L R : List Bool) : Live table ⟨C,false::true::L,d2++R⟩ ⟨C,L,pre++d3++R⟩ := ⟨10,by decide,rfl⟩
theorem carry (L R : List Bool) : Live table ⟨C,false::true::L,d3++R⟩ ⟨C,false::true::(record++L),R⟩ := ⟨4,by decide,rfl⟩
theorem finish (L : List Bool) : Live table ⟨C,false::true::L,[true]⟩ ⟨C,L,pre++d0++[true]⟩ := ⟨18,by decide,rfl⟩
theorem returnRecord (L R : List Bool) : Live table ⟨C,record++L,pre++R⟩ ⟨C,L,pre++d0++R⟩ := ⟨8,by decide,rfl⟩
theorem advanceAux (ds : List Digit) (L : List Bool) : Live table ⟨C,false::true::L,code ds⟩ ⟨C,L,pre++code (inc ds)⟩ := by
  induction ds generalizing L with
  | nil => exact finish L
  | cons d ds ih =>
    cases d with
    | z => simpa only [code,inc,fourNext,fourDigit,List.flatMap_cons,List.append_assoc] using turn0 L (code ds)
    | a => simpa only [code,inc,fourNext,fourDigit,List.flatMap_cons,List.append_assoc] using turn1 L (code ds)
    | b => simpa only [code,inc,fourNext,fourDigit,List.flatMap_cons,List.append_assoc] using turn2 L (code ds)
    | c =>
      have H := liveJoin (liveJoin (carry L (code ds)) (ih (record++L))) (returnRecord L (code (inc ds)))
      simpa only [code,inc,fourNext,fourDigit,List.flatMap_cons,List.append_assoc] using H
def frame (ds : List Digit) : Z0 := ⟨0,[false,false],pre++code ds⟩
theorem enter (R : List Bool) : Live table ⟨0,[false,false],pre++R⟩ ⟨C,[false,true,true,false],R⟩ := ⟨2,by decide,rfl⟩
theorem leave (R : List Bool) : Live table ⟨C,[true,false],pre++R⟩ ⟨0,[false,false],pre++R⟩ := ⟨4,by decide,rfl⟩
theorem advance (ds : List Digit) : Live table (frame ds) (frame (inc ds)) := liveJoin (liveJoin (enter (code ds)) (advanceAux ds [true,false])) (leave (code (inc ds)))
def word : Nat → List Digit | 0 => [] | n+1 => inc (word n)
noncomputable def cost (n : Nat) := Classical.choose (advance (word n))
theorem positive (n : Nat) : 0 < cost n := (Classical.choose_spec (advance (word n))).1
theorem growth (n : Nat) : run0 table (cost n) (frame (word n)) = some (frame (word (n+1))) := (Classical.choose_spec (advance (word n))).2
theorem first : run0 table 12 ⟨0,[],[]⟩ = some (frame (word 0)) := by rfl
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => frame (word n)) 12 cost first positive growth m hm
#print axioms growth
#print axioms never
end BB6.Agent9Raw55OLF0LC.M8

namespace BB6.Agent9Raw55OLF0LC.M110
open BB6Coverage BB6Coverage.Agent31Pump StackCounter
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,1⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,false,2⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none
abbrev x : List Bool := [false,true]
abbrev y : List Bool := [true,false]
abbrev a : List Bool := [true,false,false,false,true,false,true,true,true]
abbrev b : List Bool := [false,false,false,true,false,true,true]
abbrev c : List Bool := [false,true,false,true,true]
abbrev d : List Bool := [true,false,false,false,true]
abbrev l2 : List Bool := [true,false,false,true,false,true,true]
abbrev l3 : List Bool := [false,false,false,true,false,true,true,true,false,true,true]
theorem flip (n : Nat) : rep y n++[true] = true::rep x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep,List.append_assoc,ih]; rfl
theorem start (L R : List Bool) : run0 table 10 ⟨0,false::L,a++R⟩ = some ⟨0,b++L,true::false::true::R⟩ := by rfl
theorem enter2 (L R : List Bool) : run0 table 1 ⟨0,b++L,true::R⟩ = some ⟨1,true::l2++L,R⟩ := by rfl
theorem scanR (L R : List Bool) : run0 table 2 ⟨1,[true]++L,[]++x++R⟩ = some ⟨1,[true]++x++L,[]++R⟩ := by rfl
theorem turn (L : List Bool) : run0 table 9 ⟨1,true::L,[]⟩ = some ⟨2,x++L,[false,false,true]⟩ := by rfl
theorem scanL (L R : List Bool) : run0 table 6 ⟨2,[]++x++L,pre++R⟩ = some ⟨2,[]++L,pre++y++R⟩ := by rfl
theorem sweep (n : Nat) (L : List Bool) : run0 table (8*n+15) ⟨1,true::L,rep x n⟩ = some ⟨2,L,pre++rep y (n+1)++[true]⟩ := by
  have h1 := sweepR table 1 [true] [] x x 2 scanR n L []
  simp only [List.nil_append,List.append_nil,List.cons_append] at h1
  have h2 := turn (rep x n++L)
  have h3 := sweepL table 2 [] pre x y 6 scanL (n+1) L [true]
  simp only [List.nil_append] at h3
  have H := join0 (join0 h1 h2) h3
  rw [show 2*n+9+6*(n+1)=8*n+15 by omega] at H
  exact H
theorem exit2 (L R : List Bool) : run0 table 6 ⟨2,l2++L,pre++R⟩ = some ⟨0,c++L,[true,false,false,false]++R⟩ := by rfl
theorem enter3 (L R : List Bool) : run0 table 7 ⟨0,c++L,d++x++R⟩ = some ⟨1,true::l3++L,R⟩ := by rfl
theorem exit3 (L R : List Bool) : run0 table 18 ⟨2,l3++L,pre++R⟩ = some ⟨0,[false,true,true]++L,a++false::R⟩ := by rfl
def frame (n : Nat) (L : List Bool) : Z0 := ⟨0,false::L,a++rep x n⟩
theorem growthAux (n : Nat) (L : List Bool) : run0 table (16*n+88) (frame n L) = some (frame (n+3) (true::true::L)) := by
  have h1 := start L (rep x n)
  have h2 := enter2 L (rep x (n+1))
  have h3 := sweep (n+1) (l2++L)
  have h4 := exit2 L (rep y (n+2)++[true])
  have H := join0 (join0 (join0 h1 h2) h3) h4
  rw [flip] at H
  have h5 := enter3 L (rep x (n+1))
  have h6 := sweep (n+1) (l3++L)
  have h7 := exit3 L (rep y (n+2)++[true])
  have G := join0 (join0 h5 h6) h7
  rw [flip] at G
  have J := join0 H G
  rw [show 10+1+(8*(n+1)+15)+6+(7+(8*(n+1)+15)+18)=16*n+88 by omega] at J
  simpa only [frame,rep,List.cons_append,List.append_assoc,List.nil_append] using J
def family (n : Nat) : Z0 := frame (3*n+4) (rep [true,true] (n+1))
def cost (n : Nat) := 16*(3*n+4)+88
theorem first : run0 table 152 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have H := growthAux (3*n+4) (rep [true,true] (n+1))
  rw [show 3*n+4+3=3*(n+1)+4 by omega] at H
  exact H
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 152 cost first (by intro n; unfold cost; omega) growth m hm
#print axioms growth
#print axioms never
end BB6.Agent9Raw55OLF0LC.M110
