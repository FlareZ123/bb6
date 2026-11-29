import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55OLF1RB.M92
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,1⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

abbrev oo : List Bool := [true,true]
abbrev zi : List Bool := [false,true]
abbrev iz : List Bool := [true,false]
abbrev zz : List Bool := [false,false]

theorem firstBlock (R : List Bool) : run0 table 4 ⟨0,[],oo++zi++R⟩ = some ⟨0,false::oo,oo++R⟩ := by rfl
theorem fillOne (L R : List Bool) : run0 table 4 ⟨0,[false]++L,oo++zi++R⟩ = some ⟨0,[false]++oo++L,oo++R⟩ := by rfl
theorem fillLast (L : List Bool) : run0 table 4 ⟨0,false::L,oo++zz⟩ = some ⟨0,false::(oo++L),iz⟩ := by rfl
theorem turn (L : List Bool) : run0 table 17 ⟨0,false::(oo++L),iz⟩ = some ⟨4,oo++oo++L,[true,false,false]⟩ := by rfl
theorem exportOne (L R : List Bool) : run0 table 2 ⟨4,[]++oo++L,[]++R⟩ = some ⟨4,[]++L,[]++iz++R⟩ := by rfl
theorem finish (R : List Bool) : run0 table 1 ⟨4,[],R⟩ = some ⟨0,[],true::R⟩ := by rfl

theorem rotate (n : Nat) : true::(rep iz n++[true,false,false]) = oo++rep zi n++zz := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::true::false::(rep iz n++[true,false,false]) = oo++(zi++rep zi n)++zz
    have H := congrArg List.tail ih
    change rep iz n++[true,false,false] = true::(rep zi n++zz) at H
    rw [H]; rfl

theorem growthPairs (n : Nat) : run0 table (6*n+32) ⟨0,[],oo++rep zi (n+1)++zz⟩ = some ⟨0,[],oo++rep zi (n+3)++zz⟩ := by
  have h1 := firstBlock (rep zi n++zz)
  have h2 := sweepR table 0 [false] oo zi oo 4 fillOne n oo zz
  simp only [List.cons_append,List.nil_append] at h2
  have h3 := join0 (join0 h1 h2) (fillLast (rep oo n++oo))
  rw [rep_snoc] at h3
  have h3' : run0 table (4+4*n+4) ⟨0,[],oo++rep zi (n+1)++zz⟩ = some ⟨0,false::(oo++rep oo (n+1)),iz⟩ := by
    simpa only [rep,List.append_assoc] using h3
  have h4 := join0 h3' (turn (rep oo (n+1)))
  have h4' : run0 table (4+4*n+4+17) ⟨0,[],oo++rep zi (n+1)++zz⟩ = some ⟨4,rep oo (n+3),[true,false,false]⟩ := h4
  have h5 := sweepL table 4 [] [] oo iz 2 exportOne (n+3) [] [true,false,false]
  simp only [List.nil_append,List.append_nil] at h5
  have H := join0 (join0 h4' h5) (finish (rep iz (n+3)++[true,false,false]))
  rw [show 4+4*n+4+17+2*(n+3)+1=6*n+32 by omega,rotate] at H
  exact H

def family (n : Nat) : Z0 := ⟨0,[],oo++rep zi (2*(n+1))++zz⟩
def cost (n : Nat) : Nat := 12*n+38
theorem first : run0 table 45 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have H := growthPairs (2*n+1)
  unfold family cost
  rw [show 2*(n+1)=2*n+1+1 by omega,show 2*(n+1+1)=2*n+1+3 by omega]
  rw [show 6*(2*n+1)+32=12*n+38 by omega] at H
  exact H
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 45 cost first (by intro n; unfold cost; omega) growth m hm
#print axioms growth
#print axioms never
end BB6.Agent9Raw55OLF1RB.M92

namespace BB6.Agent9Raw55OLF1RB.M94
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,1⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

abbrev oo : List Bool := [true,true]
abbrev zi : List Bool := [false,true]
abbrev iz : List Bool := [true,false]
abbrev zz : List Bool := [false,false]

theorem start (L : List Bool) : run0 table 12 ⟨0,false::L,[]⟩ = some ⟨4,true::L,[true,false,false]⟩ := by rfl
theorem exportOne (L R : List Bool) : run0 table 2 ⟨4,[]++oo++L,[]++R⟩ = some ⟨4,[]++L,[]++iz++R⟩ := by rfl
theorem turn (R : List Bool) : run0 table 1 ⟨4,[],true::R⟩ = some ⟨0,oo,R⟩ := by rfl
theorem refillOne (L R : List Bool) : run0 table 2 ⟨0,[true]++L,[]++zi++R⟩ = some ⟨0,[true]++oo++L,[]++R⟩ := by rfl
theorem finish (L : List Bool) : run0 table 2 ⟨0,true::L,zz⟩ = some ⟨0,false::true::true::L,[]⟩ := by rfl

theorem rotate (n : Nat) : rep iz n++[true,false,false] = true::(rep zi n++zz) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::false::(rep iz n++[true,false,false]) = true::(zi++rep zi n++zz)
    rw [ih]; rfl

theorem ones_tail (n : Nat) : true::(rep oo n++[true]) = rep oo (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::true::true::(rep oo n++[true]) = true::true::rep oo (n+1)
    rw [ih]

theorem growthPairs (n : Nat) : run0 table (4*n+19) ⟨0,false::true::rep oo n,[]⟩ = some ⟨0,false::true::rep oo (n+2),[]⟩ := by
  have h1 := sweepL table 4 [] [] oo iz 2 exportOne (n+1) [] [true,false,false]
  simp only [List.nil_append,List.append_nil,rotate] at h1
  have h2 := join0 (join0 (start (true::rep oo n)) h1) (turn (rep zi (n+1)++zz))
  have h3 := sweepR table 0 [true] [] zi oo 2 refillOne (n+1) [true] zz
  simp only [List.nil_append,List.cons_append] at h3
  have H := join0 (join0 h2 h3) (finish (rep oo (n+1)++[true]))
  rw [show 12+2*(n+1)+1+2*(n+1)+2=4*n+19 by omega] at H
  have hh : false::true::true::(rep oo (n+1)++[true]) = false::true::rep oo (n+2) := by
    rw [ones_tail]
  rw [hh] at H
  exact H

def family (n : Nat) : Z0 := ⟨0,false::true::rep oo (2*n+3),[]⟩
def cost (n : Nat) : Nat := 8*n+31
theorem first : run0 table 44 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have H := growthPairs (2*n+3)
  unfold family cost
  rw [show 2*(n+1)+3=2*n+3+2 by omega]
  rw [show 4*(2*n+3)+19=8*n+31 by omega] at H
  exact H
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 44 cost first (by intro n; unfold cost; omega) growth m hm
#print axioms growth
#print axioms never
end BB6.Agent9Raw55OLF1RB.M94

namespace BB6.Agent9Raw55OLF1RB.Pair
open BB6Coverage BB6Coverage.Agent31Pump

def table (k : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,if k then 5 else 0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,1⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

abbrev oo : List Bool := [true,true]
abbrev zz : List Bool := [false,false]
abbrev one : List Bool := [true]
abbrev rp : List Bool := [false,false,true]

theorem firstBlock (k : Bool) (R : List Bool) : run0 (table k) 10 ⟨0,[],rp++oo++R⟩ = some ⟨0,false::oo,rp++R⟩ := by cases k <;> rfl
theorem fillOne (k : Bool) (L R : List Bool) : run0 (table k) 10 ⟨0,[false]++L,rp++oo++R⟩ = some ⟨0,[false]++oo++L,rp++R⟩ := by cases k <;> rfl
theorem turn (k : Bool) (L R : List Bool) : run0 (table k) 19 ⟨0,false::L,zz++oo++zz++true::R⟩ = some ⟨1,oo++oo++L,zz++true::true::R⟩ := by cases k <;> rfl
theorem exportOne (k : Bool) (L R : List Bool) : run0 (table k) 2 ⟨1,[]++oo++L,[]++R⟩ = some ⟨1,[]++L,[]++oo++R⟩ := by cases k <;> rfl
theorem finish (k : Bool) (R : List Bool) : run0 (table k) 8 ⟨1,[],oo++R⟩ = some ⟨0,[],zz++oo++R⟩ := by cases k <;> rfl

def family (n : Nat) : Z0 := ⟨0,[],rp++rep oo (n+1)++[true]++zz++rep one (n+2)⟩
def cost (n : Nat) : Nat := 12*n+43

theorem first (k : Bool) : run0 (table k) 55 ⟨0,[],[]⟩ = some (family 0) := by cases k <;> rfl

theorem growth (k : Bool) (n : Nat) : run0 (table k) (cost n) (family n) = some (family (n+1)) := by
  have h1 := firstBlock k (rep oo n++[true]++zz++rep one (n+2))
  have h2 := sweepR (table k) 0 [false] rp oo oo 10 (fillOne k) n oo ([true]++zz++rep one (n+2))
  simp only [List.cons_append,List.nil_append] at h2
  simp only [List.cons_append,List.append_assoc,List.nil_append] at h1
  have h3 := join0 h1 h2
  have h3' : run0 (table k) (10+10*n) (family n) = some ⟨0,false::(rep oo n++oo),zz++oo++zz++true::rep one (n+1)⟩ := by
    simpa only [family,rep,List.append_assoc,List.cons_append,List.nil_append] using h3
  have h4 := join0 h3' (turn k (rep oo n++oo) (rep one (n+1)))
  rw [rep_snoc] at h4
  have h5' : run0 (table k) (10+10*n+19) (family n) = some ⟨1,rep oo (n+3),zz++rep one (n+3)⟩ := h4
  have h6 := sweepL (table k) 1 [] [] oo oo 2 (exportOne k) (n+3) [] (zz++rep one (n+3))
  simp only [List.nil_append,List.append_nil] at h6
  have h6' : run0 (table k) (2*(n+3)) ⟨1,rep oo (n+3),zz++rep one (n+3)⟩ = some ⟨1,[],oo++(rep oo (n+2)++(zz++rep one (n+3)))⟩ := by
    simpa only [rep,List.append_assoc] using h6
  have H := join0 (join0 h5' h6') (finish k (rep oo (n+2)++(zz++rep one (n+3))))
  rw [show 10+10*n+19+2*(n+3)+8=cost n by unfold cost; omega] at H
  have hh : zz++oo++(rep oo (n+2)++(zz++rep one (n+3))) = rp++rep oo (n+2)++[true]++zz++rep one (n+3) := by
    have h := congrArg (fun x => zz++x++zz++rep one (n+3)) (M94.ones_tail (n+2))
    simpa only [List.append_assoc,List.cons_append,List.nil_append,rep] using h.symm
  rw [hh] at H
  exact H
theorem never (k : Bool) (m : Machine) (hm : compatible (table k) m) : NeverHalts m :=
  never_of_growth (table k) family 55 cost (first k) (by intro n; unfold cost; omega) (growth k) m hm
#print axioms growth
#print axioms never
end BB6.Agent9Raw55OLF1RB.Pair

namespace BB6.Agent9Raw55OLF1RB.M507
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,1⟩)
  | 5,true => some (some ⟨false,false,4⟩)
  | _,_ => none

abbrev lp : List Bool := [false,true]
abbrev rp : List Bool := [false,false,true]
abbrev I : List Bool := [false,false,false,true]
abbrev O : List Bool := [false,true,true,true]
abbrev Z : List Bool := [false,false,false,false]
abbrev P : List Bool := [false,false,true,false]

theorem fillOne (L R : List Bool) :
    run0 table 12 ⟨0,lp++L,rp++I++R⟩ = some ⟨0,lp++O++L,rp++R⟩ := by rfl
theorem turn (L : List Bool) :
    run0 table 22 ⟨0,lp++L,rp++[false,true]⟩ = some ⟨5,O++L,Z++[true]⟩ := by rfl
theorem exportOne (L R : List Bool) :
    run0 table 16 ⟨5,[]++O++L,Z++R⟩ = some ⟨5,[]++L,Z++P++R⟩ := by rfl
theorem finish (R : List Bool) :
    run0 table 14 ⟨5,[],Z++P++R⟩ = some ⟨0,lp,P++P++R⟩ := by rfl

theorem rotate (n : Nat) : rep P (n+1)++[true] = rp++rep I n++[false,true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change P++rep P (n+1)++[true] = rp++(I++rep I n)++[false,true]
    rw [List.append_assoc,ih]
    simp only [← List.append_assoc]
    rfl

theorem growthBlocks (n : Nat) : run0 table (28*n+52) ⟨0,lp,rp++rep I n++[false,true]⟩ =
    some ⟨0,lp,rp++rep I (n+1)++[false,true]⟩ := by
  have h1 := sweepR table 0 lp rp I O 12 fillOne n [] [false,true]
  simp only [List.append_nil] at h1
  have h2 := join0 h1 (turn (rep O n))
  have h3 := sweepL table 5 [] Z O P 16 exportOne (n+1) [] [true]
  simp only [List.nil_append,List.append_nil] at h3
  have h4 := join0 h2 h3
  have h4' : run0 table (12*n+22+16*(n+1)) ⟨0,lp,rp++rep I n++[false,true]⟩ =
      some ⟨5,[],Z++P++(rep P n++[true])⟩ := by
    simpa only [rep,List.append_assoc] using h4
  have H := join0 h4' (finish (rep P n++[true]))
  rw [show 12*n+22+16*(n+1)+14=28*n+52 by omega] at H
  have hh : P++P++(rep P n++[true]) = rp++rep I (n+1)++[false,true] := by
    simpa only [rep,List.append_assoc] using rotate (n+1)
  rw [hh] at H
  exact H

def family (n : Nat) : Z0 := ⟨0,lp,rp++rep I (n+4)++[false,true]⟩
def cost (n : Nat) : Nat := 28*n+164
theorem first : run0 table 381 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have H := growthBlocks (n+4)
  unfold family cost
  rw [show n+1+4=n+4+1 by omega]
  rw [show 28*(n+4)+52=28*n+164 by omega] at H
  exact H
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 381 cost first (by intro n; unfold cost; omega) growth m hm
#print axioms growth
#print axioms never
end BB6.Agent9Raw55OLF1RB.M507

namespace BB6.Agent9Raw55OLF1RB.M359
open BB6Coverage
abbrev table := Pair.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Pair.never false m hm
end BB6.Agent9Raw55OLF1RB.M359

namespace BB6.Agent9Raw55OLF1RB.M364
open BB6Coverage
abbrev table := Pair.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Pair.never true m hm
end BB6.Agent9Raw55OLF1RB.M364
