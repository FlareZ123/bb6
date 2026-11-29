import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace BB6.Agent24Raw45Depth4GrowthSample4
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- 1RB1LB_1RC0LA_0RD1RE_1LD1RB_0RB---_------: E1, F0 and F1 remain arbitrary. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,1⟩)
  | 4,false => some (some ⟨false,true,1⟩)
  | _,_ => none

def frameWord : List Bool := [false,false,true,false,true,true,true,false]
def block : List Bool := [true,true,true,true,true,true,true,true]
def tail : List Bool := [true,true,true,true]
def phase (n : Nat) : Z0 := ⟨3,frameWord++(rep block n++tail),[]⟩

private theorem pump0 (L : List Bool) : run0 table 5 ⟨3,[false,false,true,false,true,true,true,false]++L,[]⟩ = some ⟨1,[false,true,true,true,false]++L,[true,false,true]⟩ := by rfl
private theorem pump1 (L : List Bool) : run0 table 5 ⟨1,[false,true,true,true,false]++L,[true,false,true]⟩ = some ⟨1,[false,true,true,true,true,true,true,false]++L,[]⟩ := by rfl
private theorem pump2 (L : List Bool) : run0 table 5 ⟨1,[false,true,true,true,true,true,true,false]++L,[]⟩ = some ⟨1,[true,true,true,true,true,true,true,true,false]++L,[true]⟩ := by rfl
private theorem pump3 (L : List Bool) : run0 table 5 ⟨1,[true,true,true,true,true,true,true,true,false]++L,[true]⟩ = some ⟨0,[true,true,true,false]++L,[false,true,false,true,false,true]⟩ := by rfl
private theorem pump4 (L : List Bool) : run0 table 5 ⟨0,[true,true,true,false]++L,[false,true,false,true,false,true]⟩ = some ⟨4,[false,true,true]++L,[true,false,true,false,true,false,true]⟩ := by rfl
private theorem pump5 (L : List Bool) : run0 table 5 ⟨4,[false,true,true]++L,[true,false,true,false,true,false,true]⟩ = some ⟨3,[true,false,true,true,true,true]++L,[false,true,false,true]⟩ := by rfl
private theorem pump6 (L : List Bool) : run0 table 5 ⟨3,[true,false,true,true,true,true]++L,[false,true,false,true]⟩ = some ⟨0,[false,true,true,true,false,true,true,true,true]++L,[false]⟩ := by rfl
private theorem pump7 (L : List Bool) : run0 table 5 ⟨0,[false,true,true,true,false,true,true,true,true]++L,[false]⟩ = some ⟨3,[true,true,true,true,true,false,true,true,true,true]++L,[true,true]⟩ := by rfl
private theorem pump8 (L : List Bool) : run0 table 5 ⟨3,[true,true,true,true,true,false,true,true,true,true]++L,[true,true]⟩ = some ⟨1,[true,true,false,true,true,true,true]++L,[true,false,true,false,true]⟩ := by rfl
private theorem pump9 (L : List Bool) : run0 table 5 ⟨1,[true,true,false,true,true,true,true]++L,[true,false,true,false,true]⟩ = some ⟨1,[true,false,true,true,true,true,true,true]++L,[false,true,false,true]⟩ := by rfl
private theorem pump10 (L : List Bool) : run0 table 5 ⟨1,[true,false,true,true,true,true,true,true]++L,[false,true,false,true]⟩ = some ⟨1,[false,true,false,true,true,true,true,true,true,true,true]++L,[true]⟩ := by rfl
private theorem pump11 (L : List Bool) : run0 table 5 ⟨1,[false,true,false,true,true,true,true,true,true,true,true]++L,[true]⟩ = some ⟨3,[false,false,true,false,true,true,true,false,true,true,true,true,true,true,true,true]++L,[]⟩ := by rfl

theorem pump (L : List Bool) : run0 table 60 ⟨3,frameWord++L,[]⟩ = some ⟨3,frameWord++(block++L),[]⟩ := by
  exact join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (pump0 L) (pump1 L)) (pump2 L)) (pump3 L)) (pump4 L)) (pump5 L)) (pump6 L)) (pump7 L)) (pump8 L)) (pump9 L)) (pump10 L)) (pump11 L)

private theorem entry0 : run0 table 5 ⟨0,[],[]⟩ = some ⟨3,[true,true],[true,true]⟩ := by rfl
private theorem entry1 : run0 table 5 ⟨3,[true,true],[true,true]⟩ = some ⟨1,[false,true],[true,false,true]⟩ := by rfl
private theorem entry2 : run0 table 5 ⟨1,[false,true],[true,false,true]⟩ = some ⟨1,[false,true,true,true,true],[]⟩ := by rfl
private theorem entry3 : run0 table 5 ⟨1,[false,true,true,true,true],[]⟩ = some ⟨1,[true,true,true,true,true,true],[true]⟩ := by rfl
private theorem entry4 : run0 table 5 ⟨1,[true,true,true,true,true,true],[true]⟩ = some ⟨0,[true],[false,true,false,true,false,true]⟩ := by rfl
private theorem entry5 : run0 table 5 ⟨0,[true],[false,true,false,true,false,true]⟩ = some ⟨0,[false,true,true],[false,false,true,false,true]⟩ := by rfl
private theorem entry6 : run0 table 5 ⟨0,[false,true,true],[false,false,true,false,true]⟩ = some ⟨2,[true,true,true,false,true,true,true,true],[]⟩ := by rfl
private theorem entry7 : run0 table 4 ⟨2,[true,true,true,false,true,true,true,true],[]⟩ = some ⟨3,[false,false,true,false,true,true,true,false,true,true,true,true],[]⟩ := by rfl

theorem entry : run0 table 39 ⟨0,[],[]⟩ = some (phase 0) := by
  exact join0 (join0 (join0 (join0 (join0 (join0 (join0 (entry0) (entry1)) (entry2)) (entry3)) (entry4)) (entry5)) (entry6)) (entry7)

theorem growth (n : Nat) : run0 table 60 (phase n) = some (phase (n+1)) := by
  simpa only [phase,rep,List.append_assoc] using pump (rep block n++tail)

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 39 (fun _ => 60) entry (fun _ => by decide) growth m hm

#print axioms pump
#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent24Raw45Depth4GrowthSample4
