import SweepPumping
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent38Raw133
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/-- E1 is the only missing slot; growth never queries it. -/
def unaryTable : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨false,true,3⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def ones (n : Nat) : List Bool := rep [true] n

theorem ones_add (a b : Nat) : ones a ++ ones b = ones (a+b) := by
  induction a with
  | zero => simp [ones,rep]
  | succ a ih =>
    simp only [ones,rep,Nat.succ_add,List.cons_append]
    exact congrArg (List.cons true) ih

theorem rep_ones (k n : Nat) : rep (ones k) n = ones (k*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih, Nat.mul_succ, Nat.add_comm (k*n) k]
    exact ones_add k (k*n)

def unaryFamily (n : Nat) : Z0 := ⟨1, [], ones (6*n+6)⟩

theorem unary_entry : run0 unaryTable 21 ⟨0,[],[]⟩ = some (unaryFamily 0) := by decide +kernel

theorem unary_right (L R : List Bool) :
    run0 unaryTable 5 ⟨1,[false]++L,[true,true,true]++R⟩ =
      some ⟨1,[false,true,true,true]++L,R⟩ := by rfl

theorem unary_left (L R : List Bool) :
    run0 unaryTable 2 ⟨1,[true,true]++L,R⟩ = some ⟨1,L,[true,true]++R⟩ := by rfl

theorem unary_turn (L : List Bool) :
    run0 unaryTable 14 ⟨1,[false]++L,[]⟩ = some ⟨1,[true,true,true,true,true]++L,[]⟩ := by rfl

theorem unary_end (R : List Bool) :
    run0 unaryTable 4 ⟨1,[true],R⟩ = some ⟨1,[],[true,true]++R⟩ := by rfl

theorem unary_growth (n : Nat) :
    run0 unaryTable (16*n+38) (unaryFamily n) = some (unaryFamily (n+1)) := by
  have h0 : run0 unaryTable 5 (unaryFamily n) = some ⟨1,[false,true,true,true],ones (6*n+3)⟩ := by rfl
  have hr := sweepR unaryTable 1 [false] [] [true,true,true] [true,true,true] 5 unary_right (2*n+1) [true,true,true] []
  simp only [List.nil_append,List.append_nil] at hr
  change run0 unaryTable (5*(2*n+1)) ⟨1,[false,true,true,true],rep (ones 3) (2*n+1)⟩ =
    some ⟨1,[false]++rep (ones 3) (2*n+1)++ones 3,[]⟩ at hr
  rw [rep_ones,show 3*(2*n+1)=6*n+3 by omega] at hr
  have hr' : run0 unaryTable (5*(2*n+1)) ⟨1,[false,true,true,true],ones (6*n+3)⟩ =
      some ⟨1,[false]++ones (6*n+6),[]⟩ := by
    simpa only [List.append_assoc,ones_add,show (6*n+3)+3=6*n+6 by omega] using hr
  have ht := unary_turn (ones (6*n+6))
  change run0 unaryTable 14 ⟨1,[false]++ones (6*n+6),[]⟩ = some ⟨1,ones 5++ones (6*n+6),[]⟩ at ht
  have ht' : run0 unaryTable 14 ⟨1,[false]++ones (6*n+6),[]⟩ = some ⟨1,ones (6*n+11),[]⟩ := by
    simpa only [ones_add,show 5+(6*n+6)=6*n+11 by omega] using ht
  have hl := sweepL unaryTable 1 [] [] [true,true] [true,true] 2 unary_left (3*n+5) [true] []
  simp only [List.nil_append,List.append_nil] at hl
  change run0 unaryTable (2*(3*n+5)) ⟨1,rep (ones 2) (3*n+5)++ones 1,[]⟩ = some ⟨1,[true],rep (ones 2) (3*n+5)⟩ at hl
  rw [rep_ones,show 2*(3*n+5)=6*n+10 by omega] at hl
  have hl' : run0 unaryTable (2*(3*n+5)) ⟨1,ones (6*n+11),[]⟩ = some ⟨1,[true],ones (6*n+10)⟩ := by
    simpa only [ones_add,show 2*(3*n+5)=6*n+10 by omega] using hl
  have he := unary_end (ones (6*n+10))
  change run0 unaryTable 4 ⟨1,[true],ones (6*n+10)⟩ = some ⟨1,[],ones 2++ones (6*n+10)⟩ at he
  have he' : run0 unaryTable 4 ⟨1,[true],ones (6*n+10)⟩ = some (unaryFamily (n+1)) := by
    simpa only [unaryFamily,ones_add,show 2+(6*n+10)=6*(n+1)+6 by omega] using he
  have H := join0 h0 (join0 hr' (join0 ht' (join0 hl' he')))
  simpa only [show 5+(5*(2*n+1)+(14+(2*(3*n+5)+4)))=16*n+38 by omega] using H

/-- C1 is the only missing slot; the periodic block grows by one each return. -/
def blockTable : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨false,true,3⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,3⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

def P : List Bool := [true,false,false,true,true,false,true,true]
def Q : List Bool := [false,false,true,true,true,true,true,true]
def LP : List Bool := [false,false,true,true,false,true,true]
def RP : List Bool := [false,false,false,false,false]
def RP2 : List Bool := [false,false,true,true,true]
def two : List Bool := [true,true]
def blockFamily (n : Nat) : Z0 := ⟨0,[false]++rep P (n+1),[]⟩

theorem block_entry : run0 blockTable 54 ⟨0,[],[]⟩ = some (blockFamily 0) := by decide +kernel

theorem block_start (L : List Bool) :
    run0 blockTable 22 ⟨0,[false]++P++L,[]⟩ = some ⟨0,LP++L,RP++two⟩ := by rfl

theorem block_left (L R : List Bool) :
    run0 blockTable 66 ⟨0,LP++P++L,RP++R⟩ = some ⟨0,LP++L,RP++Q++R⟩ := by rfl

theorem block_turn (R : List Bool) :
    run0 blockTable 65 ⟨0,LP,RP++R⟩ =
      some ⟨1,[],[false,false,false,false,false,false,true,true,true,true,true,true]++R⟩ := by rfl

theorem block_extend (R : List Bool) :
    run0 blockTable 19 ⟨1,[],[false,false,false,false,false,false,true,true,true,true,true,true]++R⟩ =
      some ⟨0,[],[false,false,false,true,true,false,false,true,true,true,true,true,true]++R⟩ := by rfl

theorem block_restore (R : List Bool) :
    run0 blockTable 20 ⟨0,[],[false,false,false,true,true,false,false,true,true,true,true,true,true]++R⟩ =
      some ⟨0,[false]++P,RP2++R⟩ := by rfl

theorem block_right (L R : List Bool) :
    run0 blockTable 18 ⟨0,[false]++L,RP2++Q++R⟩ =
      some ⟨0,[false]++P++L,RP2++R⟩ := by rfl

theorem block_end (L : List Bool) :
    run0 blockTable 12 ⟨0,[false]++L,RP2++two⟩ = some ⟨0,[false]++P++L,[]⟩ := by rfl

theorem block_growth (n : Nat) :
    run0 blockTable (84*n+138) (blockFamily n) = some (blockFamily (n+1)) := by
  have h0 : run0 blockTable 22 (blockFamily n) = some ⟨0,LP++rep P n,RP++two⟩ := by
    simpa only [blockFamily,rep,List.append_assoc] using block_start (rep P n)
  have h1 : run0 blockTable (66*n) ⟨0,LP++rep P n,RP++two⟩ = some ⟨0,LP,RP++rep Q n++two⟩ := by
    simpa only [List.append_nil] using sweepL blockTable 0 LP RP P Q 66 block_left n [] two
  have h2 := block_turn (rep Q n++two)
  have h3 := block_extend (rep Q n++two)
  have h4 := block_restore (rep Q n++two)
  have h5 : run0 blockTable (18*n) ⟨0,[false]++P,RP2++(rep Q n++two)⟩ =
      some ⟨0,[false]++rep P n++P,RP2++two⟩ := by
    simpa only [List.append_assoc] using sweepR blockTable 0 [false] RP2 Q P 18 block_right n P two
  have h6 := block_end (rep P n++P)
  have h6' : run0 blockTable 12 ⟨0,[false]++rep P n++P,RP2++two⟩ = some (blockFamily (n+1)) := by
    simpa only [List.append_assoc,rep_snoc,blockFamily,rep] using h6
  have H := join0 h0 (join0 h1 (join0 (by simpa only [List.append_assoc] using h2) (join0 h3 (join0 h4 (join0 h5 h6')))))
  simpa only [show 22+(66*n+(65+(19+(20+(18*n+12)))))=84*n+138 by omega] using H

theorem unary_never (m : Machine) (hm : compatible unaryTable m) : NeverHalts m :=
  never_of_growth unaryTable unaryFamily 21 (fun n => 16*n+38)
    unary_entry (by intro n; omega) unary_growth m hm

theorem block_never (m : Machine) (hm : compatible blockTable m) : NeverHalts m :=
  never_of_growth blockTable blockFamily 54 (fun n => 84*n+138)
    block_entry (by intro n; omega) block_growth m hm

theorem unary_bound (B : Nat) (m : Machine) (hm : compatible unaryTable m) : WeightedBound B m :=
  weighted_never B m (unary_never m hm)

theorem block_bound (B : Nat) (m : Machine) (hm : compatible blockTable m) : WeightedBound B m :=
  weighted_never B m (block_never m hm)

#print axioms unary_growth
#print axioms block_growth
#print axioms unary_bound
#print axioms block_bound
end BB6.Agent38Raw133

namespace BB6Generated.Raw133Unary
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable := BB6.Agent38Raw133.unaryTable
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 3000 m :=
  BB6.Agent38Raw133.unary_bound 3000 m hm
end BB6Generated.Raw133Unary

namespace BB6Generated.Raw133Block
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable := BB6.Agent38Raw133.blockTable
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 3000 m :=
  BB6.Agent38Raw133.block_bound 3000 m hm
end BB6Generated.Raw133Block
