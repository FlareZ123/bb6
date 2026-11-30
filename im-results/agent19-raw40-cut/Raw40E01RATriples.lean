import SweepPumping
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E01RATriples
open BB6Coverage BB6Coverage.Agent31Pump

def X : List Bool := [false,true,false]
def P : List Bool := [false,true,false,false,true,false]
def W : List Bool := [true,true,true,true,true,true]
def V : List Bool := [true,true,true]
def K : List Bool := [true,true,true,true,true]

structure Rules (p : PartialMachine) (b c e : Nat) : Prop where
  entry : run0 p e ⟨0,[],[]⟩ = some ⟨0,[],P⟩
  first : ∀ R, run0 p b ⟨0,[],P++R⟩ = some ⟨0,[false]++W,R⟩
  rightOne : ∀ L R, run0 p b ⟨0,[false]++L,P++R⟩ =
    some ⟨0,[false]++W++L,R⟩
  endOne : ∀ L, run0 p 6 ⟨0,[false]++L,[]⟩ = some ⟨0,[true]++L,V⟩
  backOne : ∀ L R, run0 p 6 ⟨0,[true]++W++L,R⟩ =
    some ⟨0,[true]++L,P++R⟩
  reset : ∀ R, run0 p 2 ⟨0,[true],R⟩ = some ⟨0,[false,true],R⟩
  endTwo : ∀ L, run0 p c ⟨0,[false]++L,V⟩ =
    some ⟨0,V++L,[true]⟩
  triple : ∀ L R, run0 p 3 ⟨0,V++L,R⟩ = some ⟨0,L,X++R⟩
  backPlain : ∀ L R, run0 p 6 ⟨0,W++L,R⟩ = some ⟨0,L,P++R⟩
  endThree : ∀ L, run0 p 4 ⟨0,[false]++L,X++[true]⟩ = some ⟨0,K++L,[]⟩
  backFive : ∀ L R, run0 p 6 ⟨0,K++W++L,R⟩ = some ⟨0,K++L,P++R⟩
  final : ∀ R, run0 p 6 ⟨0,K++[true],R⟩ = some ⟨0,[],P++R⟩

theorem phase1 (p : PartialMachine) (b c e : Nat) (h : Rules p b c e) (n : Nat) :
    run0 p (b+b*n+6+6*(n+1)+2) ⟨0,[],rep P (n+1)⟩ =
      some ⟨0,[false,true],rep P (n+1)++V⟩ := by
  have h1 := h.first (rep P n)
  have h2 := sweepR p 0 [false] [] P W b h.rightOne n W []
  simp only [List.nil_append,List.append_nil,List.append_assoc] at h2
  have h2' : run0 p (b*n) ⟨0,[false]++W,rep P n⟩ =
      some ⟨0,[false]++rep W (n+1),[]⟩ := by
    simpa only [rep_snoc,rep,List.append_assoc] using h2
  have h3 := h.endOne (rep W (n+1))
  have h4 := sweepL p 0 [true] [] W P 6 h.backOne (n+1) [] V
  simp only [List.nil_append,List.append_nil,List.append_assoc] at h4
  have H := join0 (join0 (join0 (join0 h1 h2') h3) h4) (h.reset (rep P (n+1)++V))
  simpa only [rep] using H

theorem phase2 (p : PartialMachine) (b c e : Nat) (h : Rules p b c e) (n : Nat) :
    run0 p (b*(n+1)+c+3+6*(n+1)+2)
      ⟨0,[false,true],rep P (n+1)++V⟩ =
      some ⟨0,[false,true],rep P (n+1)++X++[true]⟩ := by
  have h1 := sweepR p 0 [false] [] P W b h.rightOne (n+1) [true] V
  simp only [List.nil_append,List.append_assoc] at h1
  have h2 := h.endTwo (rep W (n+1)++[true])
  have h3 := h.triple (rep W (n+1)++[true]) [true]
  have h4 := sweepL p 0 [] [] W P 6 h.backPlain (n+1) [true] (X++[true])
  simp only [List.nil_append,List.append_assoc] at h2 h3 h4
  exact join0 (join0 (join0 (join0 h1 h2) h3) h4) (h.reset _)

theorem phase3 (p : PartialMachine) (b c e : Nat) (h : Rules p b c e) (n : Nat) :
    run0 p (b*(n+1)+4+6*(n+1)+6)
      ⟨0,[false,true],rep P (n+1)++X++[true]⟩ =
      some ⟨0,[],rep P (n+2)⟩ := by
  have h1 := sweepR p 0 [false] [] P W b h.rightOne (n+1) [true] (X++[true])
  have h2 := h.endThree (rep W (n+1)++[true])
  have h3 := sweepL p 0 K [] W P 6 h.backFive (n+1) [true] []
  simp only [List.nil_append,List.append_nil,List.append_assoc] at h1 h2 h3
  have H := join0 (join0 (join0 h1 h2) h3) (h.final (rep P (n+1)))
  simpa only [rep] using H

def family (n : Nat) : Z0 := ⟨0,[],rep P (n+1)⟩
def cost (b c n : Nat) : Nat :=
  (b+b*n+6+6*(n+1)+2)+(b*(n+1)+c+3+6*(n+1)+2)+(b*(n+1)+4+6*(n+1)+6)

theorem growth (p : PartialMachine) (b c e : Nat) (h : Rules p b c e) (n : Nat) :
    run0 p (cost b c n) (family n) = some (family (n+1)) :=
  join0 (join0 (phase1 p b c e h n) (phase2 p b c e h n)) (phase3 p b c e h n)

theorem neverRules (p : PartialMachine) (b c e : Nat) (h : Rules p b c e)
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family e (cost b c) h.entry (by intro n; unfold cost; omega)
    (growth p b c e h) m hm

namespace M119
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none
theorem rules : Rules table 8 4 27 := by
  constructor <;> intros <;> rfl
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  neverRules table 8 4 27 rules m hm
#print axioms never
end M119

namespace M1413
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none
theorem rules : Rules table 6 2 25 := by
  constructor <;> intros <;> rfl
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  neverRules table 6 2 25 rules m hm
#print axioms never
end M1413
end BB6.Agent19Raw40.E01RATriples
