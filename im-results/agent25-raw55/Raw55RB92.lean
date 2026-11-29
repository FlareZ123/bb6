import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent25Raw55RB.M92
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,true,2⟩)
  | 4,true => some (some ⟨false,true,1⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨true,false,1⟩)
  | _,_ => none
abbrev pair := [true,true]
abbrev alt := [false,true]
abbrev zz := [false,false]
abbrev sep := [false,false,true,true,true]
def B (L : List Bool) : Z0 := ⟨1,[true,false,false]++L,[]⟩
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩
def C (L R : List Bool) : Z0 := ⟨2,true::L,R⟩

theorem begin (L : List Bool) : run0 table 4 (B L) = some (F (true::L) zz) := by rfl
theorem leftOne (L R : List Bool) : run0 table 2 (F (pair++L) R) = some (F L (alt++R)) := by rfl
theorem left (n : Nat) (L R : List Bool) : run0 table (2*n) (F (rep pair n++L) R) = some (F L (rep alt n++R)) := by
  exact sweepL table 5 [] [] pair alt 2 leftOne n L R
theorem turnBlank (R : List Bool) : run0 table 10 (F [] (alt++alt++R)) = some (C (true::sep) R) := by rfl
theorem turnEven (L R : List Bool) : run0 table 2 (F (true::false::L) R) = some (C (true::L) R) := by rfl
theorem rightOne (L R : List Bool) : run0 table 2 (C L (alt++R)) = some (C (pair++L) R) := by rfl
theorem right (n : Nat) (L R : List Bool) : run0 table (2*n) (C L (rep alt n++R)) = some (C (rep pair n++L) R) := by
  exact sweepR table 2 [true] [] alt pair 2 rightOne n L R
theorem finish (L : List Bool) : run0 table 7 (C L zz) = some (B (true::L)) := by rfl

theorem commute (n : Nat) (L : List Bool) : rep pair n ++ true::L = true::(rep pair n++L) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep,List.cons_append,List.nil_append, List.cons.injEq,true_and]; exact ih

theorem merge (n : Nat) (L : List Bool) : true::(rep pair n++true::L) = rep pair (n+1)++L := by
  rw [commute]; rfl

theorem odd (n : Nat) : run0 table (4*n+25) (B (true::rep pair (n+1))) = some (B (rep pair (n+1)++sep)) := by
  have h0 := left (n+2) [] zz
  rw [List.append_nil] at h0
  have h := join0 (begin (true::rep pair (n+1))) h0
  have h1 := join0 h (turnBlank (rep alt n++zz))
  have h2 := join0 h1 (right n (true::sep) zz)
  have h3 := join0 h2 (finish (rep pair n++true::sep))
  rw [merge,show 4+2*(n+2)+10+2*n+7=4*n+25 by omega] at h3
  exact h3

theorem even (n : Nat) (L : List Bool) : run0 table (4*n+13) (B (rep pair n++false::L)) = some (B (rep pair (n+1)++L)) := by
  have h := begin (rep pair n++false::L)
  have g := left n (true::false::L) zz
  rw [commute] at g
  have h2 := join0 (join0 h g) (turnEven L (rep alt n++zz))
  have h3 := join0 h2 (right n (true::L) zz)
  have h4 := join0 h3 (finish (rep pair n++true::L))
  rw [merge,show 4+2*n+2+2*n+7=4*n+13 by omega] at h4
  exact h4

def family (n : Nat) : Z0 := B (true::rep pair (3*n+3))
def cost (n : Nat) : Nat := 12*(3*n+2)+63

theorem entry : run0 table 58 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  let a := 3*n+2
  have h := odd a
  have h1 := even (a+1) [false,true,true,true]
  have h2 := even (a+2) [true,true,true]
  have H := join0 (join0 h h1) h2
  have e : rep pair (a+3)++[true,true,true] = true::rep pair (a+4) := by
    rw [commute]
    change true::(rep pair (a+3)++pair) = true::rep pair (a+4)
    rw [rep_snoc]; rfl
  rw [e] at H
  have ee : a+4 = 3*(n+1)+3 := by dsimp [a]; omega
  rw [ee,show 4*a+25+(4*(a+1)+13)+(4*(a+2)+13)=cost n by unfold cost a; omega] at H
  exact H

theorem positive (n : Nat) : 0 < cost n := by unfold cost; omega
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 58 cost entry positive growth m hm
#print axioms growth
#print axioms never
end BB6Coverage.Agent25Raw55RB.M92
