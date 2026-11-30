import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A1REConversion
open BB6Coverage BB6Coverage.Agent31Pump
inductive V where | rf | lc
def table (v : V) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,true,4⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some (match v with | .rf => ⟨false,true,5⟩ | .lc => ⟨true,false,2⟩))
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,false,2⟩)
  | (4,true) => some (some ⟨false,false,5⟩)
  | (5,true) => some (some ⟨true,false,4⟩)
  | _ => none
def U := [true,true]
def Z := [true,false]
def H := [false,true]
def ones (n : Nat) := rep [true] n
def P (n : Nat) : Z0 := ⟨0,ones n++[false],[]⟩
def B (k : Nat) (R : List Bool) : Z0 := ⟨2,[],U++rep H k++R⟩
def Q (k : Nat) (R : List Bool) : Z0 := ⟨0,false::(rep U k++[false]),R⟩
def E (k : Nat) (R : List Bool) : Z0 := ⟨4,rep U k++[false],R⟩
private theorem repAdd (P : List Bool) (m n : Nat) : rep P (m+n) = rep P m++rep P n := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [Nat.succ_add];simp only [rep,ih,List.append_assoc]
private theorem repMult (P : List Bool) (w n : Nat) : rep (rep P w) n = rep P (w*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,Nat.mul_succ,Nat.add_comm (w*n),repAdd]
private theorem pairs (n : Nat) : rep U n = ones (2*n) := repMult [true] 2 n
private theorem rotate (n : Nat) (R : List Bool) : true::(rep H n++R) = rep Z n++true::R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::false::(true::(rep H n++R))=true::false::(rep Z n++true::R)
    rw [ih]
def scanCost : V → Nat | .rf => 3 | .lc => 1
private theorem scanPacket (v : V) (L R : List Bool) :
    run0 (table v) (scanCost v) ⟨2,[true]++L,[true]++R⟩ = some ⟨2,L,[true]++[true]++R⟩ := by cases v <;> rfl
private theorem intro (v : V) (n : Nat) : run0 (table v) 2 (P (n+4)) = some ⟨2,ones (n+4)++[false],[true]⟩ := by cases v <;> rfl
private theorem seed (v : V) (R : List Bool) : run0 (table v) 9 ⟨2,[false],ones 5++R⟩ = some (B 2 R) := by cases v <;> rfl
private theorem begin (v : V) (m : Nat) :
    run0 (table v) (2+scanCost v*(m+4)+9) (P (m+4)) = some (B 2 (ones m)) := by
  have h := sweepL (table v) 2 [] [true] [true] [true] (scanCost v) (scanPacket v) (m+4) [false] []
  have h' : run0 (table v) (scanCost v*(m+4)) ⟨2,ones (m+4)++[false],[true]⟩ = some ⟨2,[false],ones 5++ones m⟩ := by
    have e : [true]++ones (m+4)=ones 5++ones m := by
      rw [show m+4=4+m by omega];simp only [ones,repAdd];rfl
    have g : run0 (table v) (scanCost v*(m+4)) ⟨2,ones (m+4)++[false],[true]⟩ = some ⟨2,[false],[true]++ones (m+4)⟩ := by simpa only [ones,List.nil_append,List.append_nil] using h
    rw [e] at g;exact g
  exact join0 (join0 (intro v m) h') (seed v (ones m))
private theorem readRaw (v : V) (R : List Bool) :
    run0 (table v) 3 ⟨2,[],U++H++R⟩ = some ⟨0,[false,true,true,false],true::R⟩ := by cases v <;> rfl
private theorem readPacket (v : V) (L R : List Bool) :
    run0 (table v) 2 ⟨0,[false]++L,Z++R⟩ = some ⟨0,[false]++U++L,R⟩ := by cases v <;> rfl
private theorem readPairs (v : V) (k : Nat) (R : List Bool) :
    run0 (table v) (3+2*k) (B (k+1) R) = some (Q (k+1) (true::R)) := by
  have h1 := readRaw v (rep H k++R)
  have e : true::(rep H k++R)=rep Z k++true::R := rotate k R
  rw [e] at h1
  have h2 := sweepR (table v) 0 [false] [] Z U 2 (readPacket v) k (rep U 1++[false]) (true::R)
  have h2' : run0 (table v) (2*k) (Q 1 (rep Z k++true::R)) = some (Q (k+1) (true::R)) := by
    simpa only [Q,repAdd,List.nil_append,List.cons_append,List.append_assoc] using h2
  simpa only [B,rep,List.append_assoc] using join0 h1 h2'
private theorem enterE (v : V) (k : Nat) (R : List Bool) :
    run0 (table v) 3 (Q k ([true,true,true]++R)) = some (E (k+2) R) := by
  simp only [Q,E,rep,U,List.cons_append,List.nil_append];cases v <;> rfl
private theorem ePacket (v : V) (L R : List Bool) :
    run0 (table v) 2 ⟨4,U++L,R⟩ = some ⟨4,L,Z++R⟩ := by cases v <;> rfl
private theorem eTurn (v : V) (R : List Bool) : run0 (table v) 1 ⟨4,[false],R⟩ = some ⟨2,[],true::R⟩ := by cases v <;> rfl
private theorem drainE (v : V) (k : Nat) (R : List Bool) :
    run0 (table v) (2*k+1) (E k R) = some ⟨2,[],true::(rep Z k++R)⟩ := by
  have h := sweepL (table v) 4 [] [] U Z 2 (ePacket v) k [false] R
  exact join0 (by simpa only [E,List.nil_append] using h) (eTurn v (rep Z k++R))
private theorem rotate2 (k : Nat) (R : List Bool) : true::(rep Z k++true::R)=U++rep H k++R := by
  rw [← rotate k R];rfl
private theorem shift (v : V) (k m : Nat) :
    run0 (table v) (3+2*k+3+(2*(k+3)+1)) (B (k+1) (ones (m+3))) = some (B (k+3) (ones m)) := by
  have h1 := readPairs v k (ones (m+3))
  have h2 := enterE v (k+1) (true::ones m)
  have e : true::ones (m+3)=[true,true,true]++true::ones m := by
    rw [show m+3=3+m by omega];simp only [ones,repAdd];rfl
  rw [e] at h1
  have h3 := drainE v (k+3) (true::ones m)
  rw [rotate2] at h3
  exact join0 (join0 h1 h2) h3
def loopCost (k : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 3+2*k+3+(2*(k+3)+1)+loopCost (k+2) j
private theorem loop (v : V) (k j r : Nat) :
    run0 (table v) (loopCost k j) (B (k+1) (ones (3*j+r))) = some (B (k+1+2*j) (ones r)) := by
  induction j generalizing k with
  | zero => simp only [loopCost,Nat.mul_zero,Nat.zero_add,Nat.add_zero,run0]
  | succ j ih =>
    have h1 := shift v k (3*j+r)
    have h2 := ih (k+2)
    rw [show 3*j+r+3=3*(j+1)+r by omega] at h1
    simpa only [loopCost,show k+2+1+2*j=k+1+2*(j+1) by omega] using join0 h1 h2
private theorem endBlank (v : V) (k : Nat) :
    run0 (table v) 7 (Q k []) = some (P (2*k+4)) := by
  have h : ∀ L,run0 (table v) 7 ⟨0,false::L,[]⟩ = some ⟨0,[true,true,true,true]++L,[]⟩ := by intro L;cases v <;> rfl
  rw [P,show 2*k+4=4+2*k by omega,ones,repAdd]
  have g := h (rep U k++[false])
  rw [pairs] at g; simp only [Q,pairs,List.append_assoc]; exact g
private theorem endZero (v : V) (k : Nat) :
    run0 (table v) (3+2*k+9) (B (k+1) []) = some (P (2*(k+1)+6)) := by
  have h1 := readPairs v k []
  have h2 : run0 (table v) 2 (Q (k+1) [true]) = some (Q (k+2) []) := by simp only [Q,rep,U,List.cons_append,List.nil_append];cases v <;> rfl
  have h := join0 (join0 h1 h2) (endBlank v (k+2))
  simpa only [show 3+2*k+2+7=3+2*k+9 by omega,show 2*(k+2)+4=2*(k+1)+6 by omega] using h
private theorem endOne (v : V) (k : Nat) :
    run0 (table v) (3+2*k+2) (B (k+1) [true]) = some (P (2*(k+1)+3)) := by
  have h1 := readPairs v k [true]
  have h2 : run0 (table v) 2 (Q (k+1) [true,true]) = some (P (2*(k+1)+3)) := by
    have h : ∀ L,run0 (table v) 2 ⟨0,false::L,[true,true]⟩ = some ⟨0,[true,true,true]++L,[]⟩ := by intro L;cases v <;> rfl
    rw [P,show 2*(k+1)+3=3+2*(k+1) by omega,ones,repAdd]
    have g := h (rep U (k+1)++[false])
    rw [pairs] at g; simp only [Q,pairs,List.append_assoc]; exact g
  exact join0 h1 h2
private theorem endTwo (v : V) (k : Nat) :
    run0 (table v) (3+2*k+3+(2*(k+3)+1)+(3+2*(k+1))+2+7) (B (k+1) [true,true]) = some (P (2*(k+1)+8)) := by
  have h1 := readPairs v k [true,true]
  have h2 := enterE v (k+1) []
  have h3 := drainE v (k+3) []
  have e : true::rep Z (k+3)=U++rep H (k+2)++[false] := by
    rw [show rep Z (k+3)=rep Z (k+2)++Z by rw [rep_snoc];rfl]
    change true::(rep Z (k+2)++true::[false])=U++rep H (k+2)++[false]
    exact rotate2 (k+2) [false]
  have h3' : run0 (table v) (2*(k+3)+1) (E (k+3) []) = some (B (k+2) [false]) := by
    rw [List.append_nil,e] at h3;exact h3
  have h4 := readPairs v (k+1) [false]
  have h5 : run0 (table v) 2 (Q (k+2) [true,false]) = some (Q (k+3) []) := by simp only [Q,rep,U,List.cons_append,List.nil_append];cases v <;> rfl
  have h := join0 (join0 (join0 (join0 (join0 h1 h2) h3') h4) h5) (endBlank v (k+3))
  simpa only [show 2*(k+3)+4=2*(k+1)+8 by omega] using h
def output (j r : Nat) := match r with
  | 0 => 4*j+6
  | 1 => 4*j+3
  | _ => 4*j+8
def nextM (m : Nat) := output (m/3) (m%3)
def terminalCost (k r : Nat) := match r with
  | 0 => 3+2*k+9
  | 1 => 3+2*k+2
  | _ => 3+2*k+3+(2*(k+3)+1)+(3+2*(k+1))+2+7
def stepCost (v : V) (m : Nat) := (2+scanCost v*(m+4)+9)+loopCost 1 (m/3)+terminalCost (1+2*(m/3)) (m%3)
theorem step (v : V) (m : Nat) : run0 (table v) (stepCost v m) (P (m+4)) = some (P (nextM m+4)) := by
  let j := m/3
  let r := m%3
  have e : 3*j+r=m := by dsimp [j,r];omega
  have hr : r=0 ∨ r=1 ∨ r=2 := by dsimp [r];omega
  have h1 := begin v m
  have h2 := loop v 1 j r
  rw [e] at h2
  have h := join0 h1 h2
  rw [show 1+1+2*j=1+2*j+1 by omega] at h
  change run0 (table v) ((2+scanCost v*(m+4)+9)+loopCost 1 j+terminalCost (1+2*j) r) (P (m+4)) = some (P (output j r+4))
  rcases hr with hr|hr|hr
  · rw [hr] at h ⊢
    have g := join0 h (endZero v (1+2*j))
    simpa only [terminalCost,output,show 2*(1+2*j+1)+6=4*j+6+4 by omega] using g
  · rw [hr] at h ⊢
    have g := join0 h (endOne v (1+2*j))
    simpa only [terminalCost,output,show 2*(1+2*j+1)+3=4*j+3+4 by omega] using g
  · rw [hr] at h ⊢
    have g := join0 h (endTwo v (1+2*j))
    simpa only [terminalCost,output,show 2*(1+2*j+1)+8=4*j+8+4 by omega] using g
def param : Nat → Nat | 0 => 6 | n+1 => nextM (param n)
def phase (n : Nat) := P (param n+4)
def epoch (v : V) (n : Nat) := stepCost v (param n)
def entryTime : V → Nat | .rf => 44 | .lc => 36
theorem entry (v : V) : run0 (table v) (entryTime v) ⟨0,[],[]⟩ = some (phase 0) := by cases v <;> rfl
theorem growth (v : V) (n : Nat) : run0 (table v) (epoch v n) (phase n) = some (phase (n+1)) := step v _
theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) phase (entryTime v) (epoch v) (entry v)
    (fun n => by simp only [epoch,stepCost];omega) (growth v) m hm
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A1REConversion
