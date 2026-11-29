import ZipAuditCore
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent25Raw43B0LECycle31
open BB6Coverage BB6Coverage.Agent50Zipper BB6Coverage.Agent10ZipAudit BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,1⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,3⟩)
  | _,_ => none

def c1 : Z := ⟨3,(6),[true,false,true,false,false,true,true,true,false,false,true,true,true,true,true,true],[true,false,true,true,false,true,true,false,true,false,false,false,false,true,false,true,false,true,false]⟩
theorem segment1 : zrun table 1000 start = some c1 := by rfl
def c2 : Z := ⟨2,(22),[true,true,true,true,true,false,true,false,false,true,false,false,true,true,false,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,true],[false,true,false,false,false,false,true,false,true]⟩
theorem segment2 : zrun table 1000 c1 = some c2 := by rfl
def c3 : Z := ⟨3,(20),[false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,true,true,false,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,true],[true,false,true,false,false,false,false,false,false,false,true,false,true,false,true,false,true]⟩
theorem segment3 : zrun table 1000 c2 = some c3 := by rfl
def c4 : Z := ⟨0,(-4),[true,true,false,false,true,true,false,true,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,true],[true,false,true,true,false,true,true,false,false,true,false,true,false,true,false,true,false,false,false,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,true,false,true]⟩
theorem segment4 : zrun table 1000 c3 = some c4 := by rfl
def c5 : Z := ⟨2,(-2),[false,true,true,true,false,true,true,true,false,true,true,false,true,false,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true],[false,true,false,true,true,false,true,true,false,true,true,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,true,false,true]⟩
theorem segment5 : zrun table 1000 c4 = some c5 := by rfl
def c6 : Z := ⟨0,(-4),[false,true,true,true,true,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true],[true,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,false,true,false,true,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,true]⟩
theorem segment6 : zrun table 1000 c5 = some c6 := by rfl
def c7 : Z := ⟨1,(20),[true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,true],[true,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false,false,false,false,true,false,true]⟩
theorem segment7 : zrun table 1000 c6 = some c7 := by rfl
def c8 : Z := ⟨4,(-24),[false,true,true,true,true,true,true,false,true,true,true,true],[false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,true,false,false,false,false,true,false,true,true,false,true,false,false,false,true,false,true,false,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,true,false,true,false,false,false,true,false,false,true]⟩
theorem segment8 : zrun table 1000 c7 = some c8 := by rfl
def c9 : Z := ⟨2,(-6),[false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,false,true,false,false,true,true,false,true,false,true,true,true,true],[false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,true,false,true,false,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,true,false,true,false,false,false,true,false,false,true]⟩
theorem segment9 : zrun table 1000 c8 = some c9 := by rfl
def c10 : Z := ⟨0,(2),[false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,false,true,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,true],[true,false,true,false,false,true,true,false,true,false,false,false,true,false,true,false,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,true,false,true,false,false,false,true,false,false,true]⟩
theorem segment10 : zrun table 1000 c9 = some c10 := by rfl
def c11 : Z := ⟨3,(-36),[true,true,true,true,true,true,true,false,true,true,true,true],[true,true,true,false,true,true,false,true,true,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,false,false,false,false,true,false,true,true,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,true,false,false,false,true,false,true,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,false,false,false,true,false,false,true]⟩
theorem segment11 : zrun table 1000 c10 = some c11 := by rfl
def c12 : Z := ⟨3,(-34),[true,true,true,true,true,true,true,true,false,false,true,false,false,true,true,false,true,false,true,true,true,true],[false,false,true,false,false,false,true,true,false,true,true,false,false,false,true,false,false,false,true,false,true,false,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,true,false,false,false,true,false,true,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,false,false,false,true,false,false,true]⟩
theorem segment12 : zrun table 1000 c11 = some c12 := by rfl
def c13 : Z := ⟨3,(-48),[true,true,true,true,true,true,true,false,true,true,true,true],[true,true,true,false,true,false,false,false,false,true,false,true,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,true,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,true,false,false,false,true,false,true,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,false,false,false,true,false,false,true]⟩
theorem segment13 : zrun table 1000 c12 = some c13 := by rfl
def c14 : Z := ⟨0,(38),[true,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,true,false,false,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true],[true,false,true,false,false,true]⟩
theorem segment14 : zrun table 1000 c13 = some c14 := by rfl
def c15 : Z := ⟨3,(6),[true,true,true,true,true,true,true,false,false,true,false,false,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true],[true,true,false,false,false,true,false,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false]⟩
theorem segment15 : zrun table 1000 c14 = some c15 := by rfl
def c16 : Z := ⟨1,(-4),[false,true,true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,true,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true],[true,false,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false]⟩
theorem segment16 : zrun table 1000 c15 = some c16 := by rfl
def c17 : Z := ⟨3,(-24),[true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true],[true,true,true,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false]⟩
theorem segment17 : zrun table 1000 c16 = some c17 := by rfl
def c18 : Z := ⟨1,(-34),[false,false,false,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,false,true,true,false,true,true,true,true,true,true],[false,true,true,false,true,true,false,true,true,false,true,false,false,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false]⟩
theorem segment18 : zrun table 1000 c17 = some c18 := by rfl
def c19 : Z := ⟨0,(-34),[false,true,false,true,true,true,false,true,true,true,true,true,false,false,true,true,false,true,true,true,false,false,true,false,false,true,true,false,true,false,true,true,true,true],[true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false]⟩
theorem segment19 : zrun table 1000 c18 = some c19 := by rfl
def c20 : Z := ⟨3,(-62),[true,true,false,true,true,false,true,false,true,true,true,true],[true,true,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,false,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false]⟩
theorem segment20 : zrun table 1000 c19 = some c20 := by rfl
def c21 : Z := ⟨0,(-78),[],[false,false,false,false,false,true,false,true,false,false,false,true,false,true,true,false,true,false,false,false,false,true,false,true,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false]⟩
theorem segment21 : zrun table 1000 c20 = some c21 := by rfl
def c22 : Z := ⟨3,(-46),[true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true],[true,true,true,false,true,true,false,true,false,false,false,false,true,false,true,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false]⟩
theorem segment22 : zrun table 1000 c21 = some c22 := by rfl
def c23 : Z := ⟨1,(-72),[false,true,true,true,true,true,true,true],[false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false,true,false,true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false]⟩
theorem segment23 : zrun table 1000 c22 = some c23 := by rfl
def c24 : Z := ⟨2,(-44),[false,true,true,true,true,false,true,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,true],[false,true,false,true,true,false,true,true,false,true,true,false,true,false,false,false,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false]⟩
theorem segment24 : zrun table 1000 c23 = some c24 := by rfl
def c25 : Z := ⟨3,(44),[true,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,false,true,true,true,true,true,true,true,false,false,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,true],[false,true,false,true,false,false,true,false,true,false,false,true,false]⟩
theorem segment25 : zrun table 1000 c24 = some c25 := by rfl
def c26 : Z := ⟨3,(58),[false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,false,true,true,true,true,true,true,true,false,false,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,true],[true,false,true,false,true]⟩
theorem segment26 : zrun table 134 c25 = some c26 := by rfl
def finish : Z := ⟨3,(61),[false,true,true,true,true,false,true,false,false,true,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,false,true,true,true,true,true,true,true,false,false,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,true],[true,false,true,false,true]⟩
theorem window : zipWindow table true 51 57 c26 = some finish := by rfl
theorem tails : zipTailEq true 51 c26 finish = true := by decide
theorem entry : zrun table 25134 start = some c26 := by
  have h1 := segment1
  have h2 := join h1 segment2
  have h3 := join h2 segment3
  have h4 := join h3 segment4
  have h5 := join h4 segment5
  have h6 := join h5 segment6
  have h7 := join h6 segment7
  have h8 := join h7 segment8
  have h9 := join h8 segment9
  have h10 := join h9 segment10
  have h11 := join h10 segment11
  have h12 := join h11 segment12
  have h13 := join h12 segment13
  have h14 := join h13 segment14
  have h15 := join h14 segment15
  have h16 := join h15 segment16
  have h17 := join h16 segment17
  have h18 := join h17 segment18
  have h19 := join h18 segment19
  have h20 := join h19 segment20
  have h21 := join h20 segment21
  have h22 := join h21 segment22
  have h23 := join h22 segment23
  have h24 := join h23 segment24
  have h25 := join h24 segment25
  have h26 := join h25 segment26
  exact h26
theorem check : zipCycle table 25134 57 true 51 = true := by
  unfold zipCycle
  rw [entry]
  change (match zipWindow table true 51 57 c26 with
    | none => false
    | some d => zipTailEq true 51 c26 d) = true
  rw [window]
  exact tails

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  zipCycle_sound table 25134 57 true 51 (by decide) check m hm
#print axioms never
end BB6.Agent25Raw43B0LECycle31
