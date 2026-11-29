import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55OLF1RF.M305
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

abbrev zi : List Bool := [false,true]
abbrev iz : List Bool := [true,false]
abbrev zz : List Bool := [false,false]
abbrev oo : List Bool := [true,true]

theorem start (R : List Bool) : run0 table 2 ⟨0,[],zi++R⟩ = some ⟨2,[true,true,true],R⟩ := by rfl
theorem collectOne (L R : List Bool) :
    run0 table 2 ⟨2,oo++L,[]++zi++R⟩ = some ⟨2,oo++zi++L,[]++R⟩ := by rfl
theorem turn (L : List Bool) : run0 table 12 ⟨2,oo++L,[]⟩ = some ⟨4,zi++L,[true,false,true]⟩ := by rfl
theorem eraseOne (L R : List Bool) :
    run0 table 2 ⟨4,[]++zi++L,[]++R⟩ = some ⟨4,[]++L,[]++zz++R⟩ := by rfl
theorem leftTurn (R : List Bool) : run0 table 1 ⟨4,[true],R⟩ = some ⟨5,[],false::R⟩ := by rfl
theorem paintPair (L R : List Bool) :
    run0 table 2 ⟨5,[false]++L,[]++zz++R⟩ = some ⟨5,[false]++oo++L,[]++R⟩ := by rfl
theorem enterPaint (R : List Bool) : run0 table 1 ⟨5,[],false::R⟩ = some ⟨5,[false,true],R⟩ := by rfl
theorem paintEnd (L R : List Bool) : run0 table 2 ⟨5,false::L,true::R⟩ = some ⟨4,true::L,true::R⟩ := by rfl
theorem exportPair (L R : List Bool) :
    run0 table 2 ⟨4,[]++oo++L,[]++R⟩ = some ⟨4,[]++L,[]++iz++R⟩ := by rfl
theorem endSweep (R : List Bool) : run0 table 1 ⟨4,[],R⟩ = some ⟨0,[],false::R⟩ := by rfl

theorem ones_tail (n : Nat) : true::(rep oo n ++ [true]) = rep oo (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::true::true::(rep oo n ++ [true]) = true::true::rep oo (n+1)
    rw [ih]

theorem alternation (n : Nat) : false::(rep iz n ++ [true,false,true]) = rep zi (n+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false::true::false::(rep iz n ++ [true,false,true]) = zi++rep zi (n+2)
    rw [← ih]; rfl

theorem growthPairs (n : Nat) : run0 table (8*n+27) ⟨0,[],rep zi (n+1)⟩ = some ⟨0,[],rep zi (n+4)⟩ := by
  have hc := sweepR table 2 oo [] zi zi 2 collectOne n [true] []
  simp only [List.nil_append,List.append_nil] at hc
  have h1 := join0 (start (rep zi n)) hc
  have h2 := join0 h1 (turn (rep zi n ++ [true]))
  have h3 := sweepL table 4 [] [] zi zz 2 eraseOne (n+1) [true] [true,false,true]
  have h3' : run0 table (2*(n+1)) ⟨4,zi++(rep zi n ++ [true]),[true,false,true]⟩ =
      some ⟨4,[true],rep zz (n+1) ++ [true,false,true]⟩ := by
    simpa only [List.nil_append,rep,List.append_assoc] using h3
  have h2' : run0 table (2+2*n+12) ⟨0,[],rep zi (n+1)⟩ = some ⟨4,zi++(rep zi n ++ [true]),[true,false,true]⟩ := by
    simpa only [rep,List.nil_append,List.append_assoc] using h2
  have h4 := join0 (join0 h2' h3') (leftTurn (rep zz (n+1) ++ [true,false,true]))
  have h5 := join0 h4 (enterPaint (rep zz (n+1) ++ [true,false,true]))
  have h6 := sweepR table 5 [false] [] zz oo 2 paintPair (n+1) [true] [true,false,true]
  simp only [List.nil_append] at h6
  have h7 := join0 (join0 h5 h6) (paintEnd (rep oo (n+1) ++ [true]) [false,true])
  have h7' : run0 table (2+2*n+12+2*(n+1)+1+1+2*(n+1)+2) ⟨0,[],rep zi (n+1)⟩ =
      some ⟨4,rep oo (n+2),[true,false,true]⟩ := by
    rw [ones_tail] at h7
    exact h7
  have h8 := sweepL table 4 [] [] oo iz 2 exportPair (n+2) [] [true,false,true]
  simp only [List.nil_append,List.append_nil] at h8
  have H := join0 (join0 h7' h8) (endSweep (rep iz (n+2) ++ [true,false,true]))
  rw [show 2+2*n+12+2*(n+1)+1+1+2*(n+1)+2+2*(n+2)+1=8*n+27 by omega] at H
  rw [alternation] at H
  exact H

def family (n : Nat) : Z0 := ⟨0,[],rep zi (3*(n+1))⟩
def cost (n : Nat) : Nat := 24*n+43
theorem first : run0 table 19 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have H := growthPairs (3*n+2)
  unfold cost family
  rw [show 3*(n+1)=3*n+2+1 by omega,show 3*(n+1+1)=3*n+2+4 by omega]
  rw [show 8*(3*n+2)+27=24*n+43 by omega] at H
  exact H
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 19 cost first (by intro n; unfold cost; omega) growth m hm
#print axioms growth
#print axioms never
end BB6.Agent9Raw55OLF1RF.M305

namespace BB6.Agent9Raw55OLF1RF.Triple
open BB6Coverage BB6Coverage.Agent31Pump

inductive Kind where | m329 | m334 | m481

def bit : Kind → Bool
  | .m481 => true
  | _ => false

def loopCost : Kind → Nat
  | .m329 => 12
  | _ => 8

def table (k : Kind) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (match k with | .m329 => ⟨false,false,3⟩ | _ => ⟨true,true,2⟩))
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨bit k,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

abbrev I : List Bool := [true,false,true,false,true,false]
abbrev O : List Bool := [false,true,true,true,true,true]
abbrev P : List Bool := [false,true,false,true,false,true]
abbrev last : List Bool := [true,false,true,false,true]
abbrev zi : List Bool := [false,true]

theorem firstBlock (k : Kind) (R : List Bool) :
    run0 (table k) (loopCost k) ⟨0,[],bit k::(I++R)⟩ =
      some ⟨0,false::O,bit k::R⟩ := by cases k <;> rfl
theorem fillOne (k : Kind) (L R : List Bool) :
    run0 (table k) (loopCost k) ⟨0,[false]++L,[bit k]++I++R⟩ =
      some ⟨0,[false]++O++L,[bit k]++R⟩ := by cases k <;> rfl
theorem fillLast (k : Kind) (L : List Bool) :
    run0 (table k) (loopCost k) ⟨0,false::L,bit k::last⟩ =
      some ⟨0,false::(O++L),[bit k]⟩ := by cases k <;> rfl
theorem endFill (k : Kind) (L : List Bool) :
    run0 (table k) 13 ⟨0,false::(O++L),[bit k]⟩ =
      some ⟨5,O++L,zi++zi⟩ := by cases k <;> rfl
theorem exportOne (k : Kind) (L R : List Bool) :
    run0 (table k) 10 ⟨5,[]++O++L,zi++R⟩ =
      some ⟨5,[]++L,zi++P++R⟩ := by cases k <;> rfl
theorem endExport (k : Kind) (R : List Bool) :
    run0 (table k) 6 ⟨5,[],zi++R⟩ =
      some ⟨0,[],bit k::true::(zi++R)⟩ := by cases k <;> rfl

theorem rotate (n : Nat) : true::(zi++(rep P n++zi)) = rep I n ++ last := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change I ++ (true::(zi++(rep P n++zi))) = I ++ rep I n ++ last
    rw [ih,List.append_assoc]

def family (k : Kind) (n : Nat) : Z0 := ⟨0,[],bit k::(rep I (n+1)++last)⟩
def cost (k : Kind) (n : Nat) : Nat := (loopCost k+10)*(n+2)+19
def entry : Kind → Nat
  | .m329 => 60
  | _ => 56

theorem first (k : Kind) : run0 (table k) (entry k) ⟨0,[],[]⟩ = some (family k 0) := by cases k <;> rfl

theorem growth (k : Kind) (n : Nat) : run0 (table k) (cost k n) (family k n) = some (family k (n+1)) := by
  have h1 := firstBlock k (rep I n++last)
  have h2 := sweepR (table k) 0 [false] [bit k] I O (loopCost k) (fillOne k) n O last
  simp only [List.cons_append,List.nil_append] at h2
  have h3 := join0 (join0 h1 h2) (fillLast k (rep O n++O))
  have hw : rep O n++O = O++rep O n := rep_snoc O n
  rw [hw] at h3
  have h3' : run0 (table k) (loopCost k+loopCost k*n+loopCost k) (family k n) =
      some ⟨0,false::(O++rep O (n+1)),[bit k]⟩ := by
    simpa only [family,rep,List.append_assoc] using h3
  have h4 := join0 h3' (endFill k (rep O (n+1)))
  have h4' : run0 (table k) (loopCost k+loopCost k*n+loopCost k+13) (family k n) =
      some ⟨5,rep O (n+2),zi++zi⟩ := h4
  have h5 := sweepL (table k) 5 [] zi O P 10 (exportOne k) (n+2) [] zi
  simp only [List.nil_append,List.append_nil] at h5
  have H := join0 (join0 h4' h5) (endExport k (rep P (n+2)++zi))
  rw [rotate] at H
  have ht : loopCost k+loopCost k*n+loopCost k+13+10*(n+2)+6=cost k n := by
    cases k <;> simp [cost,loopCost] <;> omega
  rw [ht] at H
  exact H

theorem never (k : Kind) (m : Machine) (hm : compatible (table k) m) : NeverHalts m :=
  never_of_growth (table k) (family k) (entry k) (cost k) (first k)
    (by intro n; cases k <;> simp [cost,loopCost] <;> omega) (growth k) m hm
#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent9Raw55OLF1RF.Triple

namespace BB6.Agent9Raw55OLF1RF.M329
open BB6Coverage
abbrev table := Triple.table .m329
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Triple.never .m329 m hm
end BB6.Agent9Raw55OLF1RF.M329

namespace BB6.Agent9Raw55OLF1RF.M334
open BB6Coverage
abbrev table := Triple.table .m334
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Triple.never .m334 m hm
end BB6.Agent9Raw55OLF1RF.M334

namespace BB6.Agent9Raw55OLF1RF.M481
open BB6Coverage
abbrev table := Triple.table .m481
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Triple.never .m481 m hm
end BB6.Agent9Raw55OLF1RF.M481
