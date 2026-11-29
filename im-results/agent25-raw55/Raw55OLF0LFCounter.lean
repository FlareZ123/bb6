import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55OLF0LF.M33
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

abbrev z : List Bool := [false]
abbrev o : List Bool := [true]

theorem start (L R : List Bool) : run0 table 2 ⟨0,[false,true]++L,[false,true]++R⟩ = some ⟨2,[true,true,true,true]++L,R⟩ := by rfl
theorem fillOne (L R : List Bool) : run0 table 1 ⟨2,[true]++L,[]++o++R⟩ = some ⟨2,[true]++z++L,[]++R⟩ := by rfl
theorem turn (L : List Bool) : run0 table 2 ⟨2,true::L,[]⟩ = some ⟨3,[false,false,false]++L,[]⟩ := by rfl
theorem exportOne (L R : List Bool) : run0 table 1 ⟨3,[]++z++L,[]++R⟩ = some ⟨3,[]++L,[]++o++R⟩ := by rfl
theorem finish (L R : List Bool) : run0 table 6 ⟨3,[true,true,true]++L,true::R⟩ = some ⟨0,[false,true,false]++L,false::R⟩ := by rfl

def family (n : Nat) : Z0 := ⟨0,[false,true]++rep z (n+1)++[true],false::rep o (n+2)⟩
def cost (n : Nat) : Nat := 2*n+15

theorem first : run0 table 24 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have h1 := start (rep z (n+1)++[true]) (rep o (n+1))
  have h2 := sweepR table 2 [true] [] o z 1 fillOne (n+1) ([true,true,true]++rep z (n+1)++[true]) []
  simp only [List.nil_append,List.append_nil,Nat.one_mul] at h2
  have h3 := join0 (join0 h1 h2) (turn (rep z (n+1)++([true,true,true]++rep z (n+1)++[true])))
  have h3' : run0 table (2+(n+1)+2) (family n) = some ⟨3,rep z (n+4)++([true,true,true]++rep z (n+1)++[true]),[]⟩ := by
    simpa only [family,rep,List.append_assoc,List.cons_append,List.nil_append] using h3
  have h4 := sweepL table 3 [] [] z o 1 exportOne (n+4) ([true,true,true]++rep z (n+1)++[true]) []
  simp only [List.nil_append,List.append_nil,Nat.one_mul] at h4
  have H := join0 (join0 h3' h4) (finish (rep z (n+1)++[true]) (rep o (n+3)))
  rw [show 2+(n+1)+2+(n+4)+6=cost n by unfold cost; omega] at H
  exact H
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 24 cost first (by intro n; unfold cost; omega) growth m hm
#print axioms never
end BB6.Agent9Raw55OLF0LF.M33

namespace BB6.Agent9Raw55OLF0LF.M192
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨true,true,4⟩)
  | _,_ => none

abbrev oo : List Bool := [true,true]
abbrev zz : List Bool := [false,false]
abbrev zi : List Bool := [false,true]
abbrev lp : List Bool := [false,false,true]

theorem oddStart (L R : List Bool) : run0 table 1 ⟨0,lp++L,true::R⟩ = some ⟨1,[true,true,false,true]++L,R⟩ := by rfl
theorem evenStart (L R : List Bool) : run0 table 2 ⟨0,lp++L,false::true::R⟩ = some ⟨2,[true,true,true,false,true]++L,R⟩ := by rfl
theorem fillOdd (L R : List Bool) : run0 table 2 ⟨1,[true]++L,[]++oo++R⟩ = some ⟨1,[true]++zz++L,[]++R⟩ := by rfl
theorem fillEven (L R : List Bool) : run0 table 2 ⟨2,[true]++L,[]++oo++R⟩ = some ⟨2,[true]++zz++L,[]++R⟩ := by rfl
theorem oddTurn (L : List Bool) : run0 table 2 ⟨1,true::L,[]⟩ = some ⟨3,false::false::false::L,[]⟩ := by rfl
theorem evenTurn (L : List Bool) : run0 table 3 ⟨2,true::L,[true]⟩ = some ⟨3,false::false::false::false::L,[]⟩ := by rfl
theorem exportOne (L R : List Bool) : run0 table 2 ⟨3,[]++zz++L,[]++R⟩ = some ⟨3,[]++L,[]++oo++R⟩ := by rfl
theorem oddEnd (L R : List Bool) : run0 table 7 ⟨3,[false,true,false,true]++L,R⟩ = some ⟨0,lp++L,false::R⟩ := by rfl
theorem evenEnd (L R : List Bool) : run0 table 5 ⟨3,[true,true,false,true]++L,true::R⟩ = some ⟨0,lp++zi++L,R⟩ := by rfl

def oddFrame (n : Nat) (L : List Bool) : Z0 := ⟨0,lp++L,true::rep oo n⟩
def evenFrame (n : Nat) (L : List Bool) : Z0 := ⟨0,lp++L,false::rep oo (n+1)⟩

theorem pair_commute (b : Bool) (n : Nat) (R : List Bool) :
    b::(rep [b,b] n++R) = rep [b,b] n++b::R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change b::b::b::(rep [b,b] n++R) = b::b::(rep [b,b] n++b::R)
    rw [ih]

theorem odd (n : Nat) (L : List Bool) : run0 table (4*n+12) (oddFrame n L) = some (evenFrame n L) := by
  have h1 := oddStart L (rep oo n)
  have h2 := sweepR table 1 [true] [] oo zz 2 fillOdd n ([true,false,true]++L) []
  simp only [List.nil_append,List.append_nil,List.cons_append] at h2
  have h3 := join0 (join0 h1 h2) (oddTurn (rep zz n++([true,false,true]++L)))
  have hz : false::(rep zz n++([true,false,true]++L)) = rep zz n++[false,true,false,true]++L := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using pair_commute false n ([true,false,true]++L)
  rw [hz] at h3
  have h3' : run0 table (1+2*n+2) (oddFrame n L) = some ⟨3,rep zz (n+1)++([false,true,false,true]++L),[]⟩ := by
    simpa only [oddFrame,rep,List.append_assoc,List.cons_append,List.nil_append] using h3
  have h4 := sweepL table 3 [] [] zz oo 2 exportOne (n+1) ([false,true,false,true]++L) []
  simp only [List.nil_append,List.append_nil] at h4
  have H := join0 (join0 h3' h4) (oddEnd L (rep oo (n+1)))
  rw [show 1+2*n+2+2*(n+1)+7=4*n+12 by omega] at H
  exact H

theorem even (n : Nat) (L : List Bool) : run0 table (4*n+14) (evenFrame n L) = some (oddFrame (n+1) (zi++L)) := by
  have h1 := evenStart L (true::rep oo n)
  have hh : true::rep oo n = rep oo n++[true] := by
    simpa only [List.append_nil] using pair_commute true n []
  rw [hh] at h1
  have h2 := sweepR table 2 [true] [] oo zz 2 fillEven n ([true,true,false,true]++L) [true]
  simp only [List.nil_append,List.cons_append] at h2
  have h3 := join0 (join0 h1 h2) (evenTurn (rep zz n++([true,true,false,true]++L)))
  have h3' : run0 table (2+2*n+3) (evenFrame n L) = some ⟨3,rep zz (n+2)++([true,true,false,true]++L),[]⟩ := by
    rw [← hh] at h3
    simpa only [evenFrame,rep,List.append_assoc,List.cons_append,List.nil_append] using h3
  have h4 := sweepL table 3 [] [] zz oo 2 exportOne (n+2) ([true,true,false,true]++L) []
  simp only [List.nil_append,List.append_nil] at h4
  have H := join0 (join0 h3' h4) (evenEnd L (true::rep oo (n+1)))
  rw [show 2+2*n+3+2*(n+2)+5=4*n+14 by omega] at H
  exact H

def family (n : Nat) : Z0 := oddFrame n (rep zi n)
def cost (n : Nat) : Nat := 8*n+26
theorem first : run0 table 10 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have H := join0 (odd n (rep zi n)) (even n (rep zi n))
  rw [show 4*n+12+(4*n+14)=cost n by unfold cost; omega] at H
  exact H
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 10 cost first (by intro n; unfold cost; omega) growth m hm
#print axioms never
end BB6.Agent9Raw55OLF0LF.M192

namespace BB6.Agent9Raw55OLF0LF.Pair121
open BB6Coverage BB6Coverage.Agent31Pump

def table (k : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (if k then ⟨true,true,1⟩ else ⟨false,false,2⟩))
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,2⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

abbrev I : List Bool := [true,false,true,false]
abbrev O : List Bool := [true,true,true,true]
abbrev tailWord : List Bool := [false,true]
abbrev iz : List Bool := [true,false]
abbrev oo : List Bool := [true,true]
def bc (k : Bool) : Nat := if k then 4 else 6

theorem fill (k : Bool) (L R : List Bool) : run0 (table k) (bc k) ⟨0,[false]++L,[]++I++R⟩ = some ⟨0,[false]++O++L,[]++R⟩ := by cases k <;> rfl
theorem last (k : Bool) (L : List Bool) : run0 (table k) 3 ⟨0,false::L,tailWord⟩ = some ⟨0,false::true::true::true::L,[]⟩ := by cases k <;> rfl
theorem turn (k : Bool) (L : List Bool) : run0 (table k) 9 ⟨0,false::L,[]⟩ = some ⟨4,L,iz++tailWord⟩ := by cases k <;> rfl
theorem exportOne (k : Bool) (L R : List Bool) : run0 (table k) 4 ⟨4,[]++O++L,[]++R⟩ = some ⟨4,[]++L,[]++I++R⟩ := by rfl
theorem finish (k : Bool) (R : List Bool) : run0 (table k) 2 ⟨4,[false],iz++R⟩ = some ⟨0,[false,true,false],R⟩ := by cases k <;> rfl

theorem rotate (n : Nat) (R : List Bool) : rep I n++iz++R = iz++rep I n++R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change iz++iz++rep I n++iz++R = iz++iz++iz++rep I n++R
    simp only [List.append_assoc] at ih ⊢
    rw [ih]

def family (n : Nat) : Z0 := ⟨0,[false,true,false],rep I (n+1)++tailWord⟩
def cost (k : Bool) (n : Nat) : Nat := bc k*(n+1)+4*(n+2)+14

theorem first (k : Bool) : run0 (table k) 29 ⟨0,[],[]⟩ = some (family 0) := by cases k <;> rfl

theorem growth (k : Bool) (n : Nat) : run0 (table k) (cost k n) (family n) = some (family (n+1)) := by
  have h1 := sweepR (table k) 0 [false] [] I O (bc k) (fill k) (n+1) [true,false] tailWord
  simp only [List.nil_append,List.cons_append] at h1
  have h2 := join0 h1 (last k (rep O (n+1)++[true,false]))
  have h3 := join0 h2 (turn k ([true,true,true]++rep O (n+1)++[true,false]))
  have ho : [true,true,true]++rep O (n+1)++[true,false] = rep O (n+2)++[false] := by
    have hc : ∀ m, true::rep O m = rep O m++[true] := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        change true::true::true::true::true::rep O m = true::true::true::true::(rep O m++[true])
        rw [ih]
    simp only [List.append_assoc,rep,List.cons_append,List.nil_append]
    have hh := congrArg (fun x => x++[false]) (hc n).symm
    simp only [List.append_assoc,List.cons_append,List.nil_append] at hh
    rw [hh]
  rw [ho] at h3
  have h4 := sweepL (table k) 4 [] [] O I 4 (exportOne k) (n+2) [false] (iz++tailWord)
  simp only [List.nil_append] at h4
  have h5 := join0 h3 h4
  have h6 : rep I (n+2)++(iz++tailWord) = iz++(rep I (n+2)++tailWord) := by simpa only [List.append_assoc] using rotate (n+2) tailWord
  rw [h6] at h5
  have H := join0 h5 (finish k (rep I (n+2)++tailWord))
  rw [show bc k*(n+1)+3+9+4*(n+2)+2=cost k n by unfold cost; omega] at H
  exact H
theorem never (k : Bool) (m : Machine) (hm : compatible (table k) m) : NeverHalts m :=
  never_of_growth (table k) family 29 (cost k) (first k) (by intro n; unfold cost; omega) (growth k) m hm
#print axioms never
end BB6.Agent9Raw55OLF0LF.Pair121

namespace BB6.Agent9Raw55OLF0LF.M121
open BB6Coverage
abbrev table := Pair121.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Pair121.never false m hm
end BB6.Agent9Raw55OLF0LF.M121
namespace BB6.Agent9Raw55OLF0LF.M124
open BB6Coverage
abbrev table := Pair121.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Pair121.never true m hm
end BB6.Agent9Raw55OLF0LF.M124

namespace BB6.Agent9Raw55OLF0LF.M162
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

abbrev o : List Bool := [true]
abbrev oo : List Bool := [true,true]
abbrev zz : List Bool := [false,false]
abbrev zi : List Bool := [false,true]
theorem start (L : List Bool) : run0 table 3 ⟨0,false::L,zi⟩ = some ⟨0,true::true::L,[false]⟩ := by rfl
theorem scan (L R : List Bool) : run0 table 2 ⟨0,[]++oo++L,[]++R⟩ = some ⟨0,[]++L,[]++oo++R⟩ := by rfl
theorem turn (R : List Bool) : run0 table 4 ⟨0,[true],oo++R⟩ = some ⟨0,[],zz++oo++R⟩ := by rfl
theorem fillFirst (R : List Bool) : run0 table 8 ⟨0,[],zz++oo++R⟩ = some ⟨0,[false,true,true],zz++R⟩ := by rfl
theorem fill (L R : List Bool) : run0 table 8 ⟨0,[false]++L,zz++oo++R⟩ = some ⟨0,[false]++oo++L,zz++R⟩ := by rfl
theorem finish (L : List Bool) : run0 table 9 ⟨0,false::true::true::L,[false,false,false]⟩ = some ⟨0,false::true::true::true::L,zi⟩ := by rfl

def family (n : Nat) : Z0 := ⟨0,false::(rep oo (n+1)++[true]),zi⟩
def cost (n : Nat) : Nat := 10*n+36

theorem first : run0 table 35 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have h1 := start (rep oo (n+1)++[true])
  have h2 := sweepL table 0 [] [] oo oo 2 scan (n+2) [true] [false]
  simp only [List.nil_append] at h2
  have h3 := join0 h1 h2
  have h4 := join0 h3 (turn (rep oo (n+1)++[false]))
  have h5 := join0 h4 (fillFirst (rep oo (n+1)++[false]))
  have h6 := sweepR table 0 [false] zz oo oo 8 fill (n+1) oo [false]
  simp only [List.cons_append,List.nil_append] at h6
  have h7 := join0 h5 h6
  have H := join0 h7 (finish (rep oo n++oo))
  rw [show 3+2*(n+2)+4+8+8*(n+1)+9=cost n by unfold cost; omega] at H
  have hc : ∀ m, true::rep oo m = rep oo m++[true] := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change true::true::true::rep oo m = true::true::(rep oo m++[true])
      rw [ih]
  have hh := hc n
  have hrot := rep_snoc oo n
  rw [hrot] at H
  simp only [family,rep,List.cons_append,List.append_assoc,List.nil_append] at H ⊢
  rw [hh] at H
  exact H
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 35 cost first (by intro n; unfold cost; omega) growth m hm
#print axioms never
end BB6.Agent9Raw55OLF0LF.M162

namespace BB6.Agent9Raw55OLF0LF.M174
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

abbrev z : List Bool := [false]
abbrev o : List Bool := [true]
abbrev Z : List Bool := [false,false,false]
abbrev I : List Bool := [false,true]

def code : List Bool → List Bool
  | [] => []
  | true::xs => I++code xs
  | false::xs => Z++code xs

def pop : List Bool → Nat
  | [] => 0
  | true::xs => pop xs+1
  | false::xs => pop xs

def inc : List Bool → List Bool
  | [] => [true]
  | false::xs => true::xs
  | true::xs => false::inc xs

def frame (xs : List Bool) : Z0 := ⟨0,false::rep o (pop xs),code xs⟩
def inside (s : Nat) (xs : List Bool) : Z0 := ⟨0,rep o (pop xs+3),rep o s++code xs⟩
def outside (s : Nat) (xs : List Bool) : Z0 := ⟨0,false::rep o (pop (inc xs)),rep z (s+2)++code (inc xs)⟩

theorem rep_add (P : List Bool) (n m : Nat) : rep P (n+m) = rep P n++rep P m := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [show n+1+m=n+m+1 by omega,rep,ih,rep,List.append_assoc]

theorem scanB (L R : List Bool) : run0 table 1 ⟨1,[true]++L,[]++o++R⟩ = some ⟨1,[true]++z++L,[]++R⟩ := by rfl
theorem scanB0 (L R : List Bool) : run0 table 1 ⟨1,true::L,false::R⟩ = some ⟨1,false::false::L,R⟩ := by rfl
theorem begin (L R : List Bool) : run0 table 1 ⟨0,true::true::L,R⟩ = some ⟨1,true::L,true::R⟩ := by rfl
theorem pushZeros (n : Nat) (L R : List Bool) :
    run0 table (n+2) ⟨1,true::L,true::(rep o n++false::R)⟩ = some ⟨1,false::(rep z (n+2)++L),R⟩ := by
  have h := sweepR table 1 [true] [] o z 1 scanB (n+1) L (false::R)
  simp only [List.nil_append,List.cons_append,Nat.one_mul] at h
  have H := join0 h (scanB0 (rep z (n+1)++L) R)
  simpa only [rep,List.cons_append,List.append_assoc,List.nil_append] using H

theorem turn1 (L R : List Bool) : run0 table 2 ⟨1,false::L,true::R⟩ = some ⟨0,true::L,true::R⟩ := by rfl
theorem recover (L R : List Bool) : run0 table 3 ⟨0,[true]++z++L,[]++R⟩ = some ⟨0,[true]++L,[]++o++R⟩ := by rfl

theorem carry1 (s : Nat) (L R : List Bool) :
    run0 table (4*s+11) ⟨0,true::true::L,rep o s++I++R⟩ = some ⟨0,true::L,rep o (s+3)++R⟩ := by
  have h1 := begin L (rep o s++I++R)
  have h2 := pushZeros s L (true::R)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h1 h2
  have h3 := join0 (join0 h1 h2) (turn1 (rep z (s+2)++L) R)
  have h4 := sweepL table 0 [true] [] z o 3 recover (s+2) L (true::R)
  simp only [List.nil_append,List.cons_append] at h4
  have H := join0 h3 h4
  rw [show 1+(s+2)+2+3*(s+2)=4*s+11 by omega] at H
  have hr : rep o (s+2)++true::R = rep o (s+3)++R := by
    change rep o (s+2)++(rep o 1++R) = rep o (s+3)++R
    rw [← List.append_assoc, ← rep_add]
  rw [hr] at H
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using H

theorem turn0 (L R : List Bool) : run0 table 6 ⟨1,false::L,false::false::R⟩ = some ⟨5,false::L,I++R⟩ := by rfl
theorem scanF (L R : List Bool) : run0 table 1 ⟨5,[]++z++L,[]++R⟩ = some ⟨5,[]++L,[]++z++R⟩ := by rfl
theorem finishF (L R : List Bool) : run0 table 1 ⟨5,true::L,false::R⟩ = some ⟨0,false::true::L,R⟩ := by rfl

theorem carry0 (s : Nat) (L R : List Bool) :
    run0 table (2*s+13) ⟨0,true::true::true::L,rep o s++Z++R⟩ = some ⟨0,false::true::L,rep z (s+2)++I++R⟩ := by
  have h1 := begin (true::L) (rep o s++Z++R)
  have h2 := pushZeros s (true::L) (false::false::R)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h1 h2
  have h3 := join0 (join0 h1 h2) (turn0 (rep z (s+2)++true::L) R)
  have h4 := sweepL table 5 [] [] z z 1 scanF (s+3) (true::L) (I++R)
  simp only [List.nil_append,Nat.one_mul] at h4
  have h5 := join0 h3 h4
  have H := join0 h5 (finishF L (rep z (s+2)++(I++R)))
  rw [show 1+(s+2)+6+(s+3)+1=2*s+13 by omega] at H
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using H

theorem pushBlank (n : Nat) (L : List Bool) :
    run0 table (n+2) ⟨1,true::L,true::rep o n⟩ = some ⟨1,false::(rep z (n+2)++L),[]⟩ := by
  have h := sweepR table 1 [true] [] o z 1 scanB (n+1) L []
  simp only [List.nil_append,List.append_nil,List.cons_append,Nat.one_mul] at h
  have e (L : List Bool) : run0 table 1 ⟨1,true::L,[]⟩ = some ⟨1,false::false::L,[]⟩ := by rfl
  have H := join0 h (e (rep z (n+1)++L))
  simpa only [rep,List.cons_append,List.append_assoc,List.nil_append] using H

theorem turnBlank (L : List Bool) : run0 table 6 ⟨1,false::L,[]⟩ = some ⟨5,false::L,I⟩ := by rfl

theorem carryBlank (s : Nat) (L : List Bool) :
    run0 table (2*s+13) ⟨0,true::true::true::L,rep o s⟩ = some ⟨0,false::true::L,rep z (s+2)++I⟩ := by
  have h1 := begin (true::L) (rep o s)
  have h2 := pushBlank s (true::L)
  have h3 := join0 (join0 h1 h2) (turnBlank (rep z (s+2)++true::L))
  have h4 := sweepL table 5 [] [] z z 1 scanF (s+3) (true::L) I
  simp only [List.nil_append,Nat.one_mul] at h4
  have h5 := join0 h3 h4
  have H := join0 h5 (finishF L (rep z (s+2)++I))
  rw [show 1+(s+2)+6+(s+3)+1=2*s+13 by omega] at H
  exact H

def carryCost (s : Nat) : List Bool → Nat
  | [] => 2*s+13
  | false::_ => 2*s+13
  | true::xs => 4*s+11+carryCost (s+3) xs

theorem carry (s : Nat) (xs : List Bool) : run0 table (carryCost s xs) (inside s xs) = some (outside s xs) := by
  induction xs generalizing s with
  | nil => simpa only [inside,outside,carryCost,code,pop,inc,rep,List.nil_append,List.append_nil,List.cons_append] using carryBlank s []
  | cons b xs ih =>
    cases b with
    | false => simpa only [inside,outside,carryCost,code,pop,inc,rep,List.append_assoc,List.nil_append,List.cons_append] using carry0 s (rep o (pop xs)) (code xs)
    | true =>
      have h1 := carry1 s (rep o (pop xs+2)) (code xs)
      have h2 : run0 table (4*s+11) (inside s (true::xs)) = some (inside (s+3) xs) := by
        simpa only [inside,pop,code,rep,List.append_assoc,List.cons_append,List.nil_append] using h1
      have H := join0 h2 (ih (s+3))
      have he : outside (s+3) xs = outside s (true::xs) := by
        unfold outside
        simp only [inc,pop,code,List.append_assoc]
        have hr := rep_add z (s+2) 3
        rw [show s+3+2=s+2+3 by omega,hr,List.append_assoc]
        rfl
      rw [he] at H
      exact H

theorem zeroDigit (L R : List Bool) : run0 table 9 ⟨0,false::L,Z++R⟩ = some ⟨0,false::true::L,I++R⟩ := by rfl
theorem emptyDigit (L : List Bool) : run0 table 9 ⟨0,false::L,[]⟩ = some ⟨0,false::true::L,I⟩ := by rfl
theorem firstOne (L R : List Bool) : run0 table 3 ⟨0,false::L,I++R⟩ = some ⟨0,true::true::L,true::R⟩ := by rfl

def digitCost : List Bool → Nat
  | [] => 9
  | false::_ => 9
  | true::xs => 3+carryCost 1 xs

theorem digitPositive (xs : List Bool) : 0 < digitCost xs := by
  cases xs with
  | nil => decide
  | cons b xs => cases b <;> simp [digitCost] <;> omega

theorem increment (xs : List Bool) : run0 table (digitCost xs) (frame xs) = some (frame (inc xs)) := by
  cases xs with
  | nil => exact emptyDigit []
  | cons b xs =>
    cases b with
    | false => simpa only [frame,digitCost,code,pop,inc,rep,List.cons_append,List.nil_append] using zeroDigit (rep o (pop xs)) (code xs)
    | true =>
      have h1 : run0 table 3 (frame (true::xs)) = some (inside 1 xs) := by
        simpa only [frame,inside,pop,code,rep,List.cons_append,List.nil_append] using firstOne (rep o (pop xs+1)) (code xs)
      have H := join0 h1 (carry 1 xs)
      simpa only [frame,outside,digitCost,pop,inc,code,rep,List.cons_append,List.nil_append] using H

def word : Nat → List Bool
  | 0 => [true]
  | n+1 => inc (word n)
def family (n : Nat) : Z0 := frame (word n)
def cost (n : Nat) : Nat := digitCost (word n)
theorem first : run0 table 9 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := increment (word n)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 9 cost first (fun n => digitPositive (word n)) growth m hm
#print axioms never
end BB6.Agent9Raw55OLF0LF.M174
