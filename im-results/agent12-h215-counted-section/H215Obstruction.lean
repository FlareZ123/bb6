import H215Section
import H215Transport
namespace H215

def badPrepared : Config :=
  A0 (pre [true,true,false,true,true,true,false,true,false,true,false,false,true] blank)
    (cons true blank)

def badTerminal : Config :=
  ⟨Q.A, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true] blank,
      cons true (pre [false,true,true,false,true] blank)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem bad_prepared_reaches : run 311 badPrepared = some badTerminal := by
  rfl

theorem bad_prepared_halts : run 312 badPrepared = none := by
  change run (311+1) badPrepared = none
  rw [run_add,bad_prepared_reaches]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem seed_next : run 99 (markedEdge 4) = some (pureEdge 6) := by
  rfl

set_option maxRecDepth 8192 in
theorem blank_second_edge : run 203 (A0 blank blank) = some (pureEdge 6) :=
  chain blank_seed seed_next

theorem lift_blank_second_edge :
  ∃ e, BB6Coverage.run table 203 BB6Coverage.blank = some e ∧
    relative e = pureEdge 6 := by
  apply lift_run
  have hb : relative BB6Coverage.blank = A0 blank blank := by
    unfold relative BB6Coverage.blank A0 blank
    congr 1
    funext i; cases i <;> rfl
  rw [hb]
  exact blank_second_edge

theorem prepared_raw_halt {c : BB6Coverage.Config} (hc : relative c = badPrepared) :
    BB6Coverage.run table 312 c = none := by
  have ht := run_transport 312 c
  rw [hc,bad_prepared_halts] at ht
  cases h : BB6Coverage.run table 312 c with
  | none => rfl
  | some e => rw [h] at ht; contradiction

#print axioms lift_blank_second_edge
#print axioms prepared_raw_halt
#print axioms bad_prepared_reaches
#print axioms bad_prepared_halts
#print axioms blank_second_edge
end H215
