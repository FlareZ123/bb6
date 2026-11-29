import F368RunPacked
namespace F368.Grammar.RunPacked
open Rise
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def regTok (b : Bool) : Tok := if b then .v else .u
def regTokens (w : List Bool) : List Tok := w.map regTok

theorem out_regular (p : Bool) (w : List Bool) (t g : List Tok)
    (h : Out (scanPhase (blockScan p w).phase) t g) :
    Out (scanPhase p) (regTokens w ++ t) (regTokens (blockScan p w).out ++ g) := by
  induction w generalizing p with
  | nil => exact h
  | cons b w ih =>
    cases p <;> cases b <;> simp only [blockScan,blockOne,scanPhase,ite_true,ite_false,Bool.false_eq_true,regTokens,List.map_cons,List.map_append,List.map_nil,List.nil_append,List.cons_append,regTok] at h ⊢
    · exact Out.dU (ih false h)
    · exact Out.dV (ih true h)
    · exact Out.pU (ih true h)
    · exact Out.pV (ih false h)

theorem out_E_regular (w : List Bool) (t g : List Tok) (h : Out .E t g) :
    Out .E (regTokens w ++ t) (List.replicate w.length Tok.v ++ g) := by
  induction w with
  | nil => exact h
  | cons b w ih =>
    cases b <;> simp only [regTokens,List.map_cons,regTok,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.length_cons,List.replicate_succ]
    · exact Out.eU ih
    · exact Out.eV ih

def MarkLift (p : Scan) (w g : List Tok) : Prop :=
  match p with
  | .M k => ∀ j, Out (.M (k+j)) w (List.replicate j Tok.v ++ g)
  | _ => True

theorem mark_lift (h : Out p w g) : MarkLift p w g := by
  induction h <;> try trivial
  case mZ k =>
    intro j
    have he : k+j+2=j+(k+2) := by omega
    rw [← List.append_assoc,List.replicate_append_replicate,← he]
    exact Out.mZ
  case mU k w g h ih =>
    intro j
    have hh := ih j
    have he : k+1+j=k+j+1 := by omega
    rw [he] at hh
    exact Out.mU hh
  case mV w g k h ih =>
    intro j
    have he : k+j+1=j+(k+1) := by omega
    rw [← List.append_assoc,List.replicate_append_replicate,← he]
    exact Out.mV h
  case mB w h g k hp he ihp ihe =>
    intro j
    have hh : k+j+1=j+(k+1) := by omega
    rw [← List.append_assoc,List.replicate_append_replicate,← hh]
    exact Out.mB hp he
  case mb w h g k h1 h2 ih1 ih2 =>
    intro j
    have he : k+j+1=j+(k+1) := by omega
    rw [← List.append_assoc,List.replicate_append_replicate,← he]
    exact Out.mb h1 h2

theorem out_M_regular (w : List Bool) (t g : List Tok) (k : Nat) (h : Out (.M 0) t g) :
    Out (.M k) (regTokens w ++ t) (List.replicate (k+w.length) Tok.v ++ g) := by
  induction w generalizing k with
  | nil => simpa [regTokens] using mark_lift h k
  | cons b w ih =>
    cases b with
    | false =>
      have hh := ih (k+1)
      have he : k+1+w.length=k+(w.length+1) := by omega
      rw [he] at hh
      exact Out.mU hh
    | true =>
      have hh := Out.mV (ih 0) (k:=k)
      simp only [Nat.zero_add] at hh
      rw [← List.append_assoc,List.replicate_append_replicate,show k+1+w.length=k+(w.length+1) by omega] at hh
      exact hh

#print axioms mark_lift
#print axioms out_M_regular
end F368.Grammar.RunPacked
