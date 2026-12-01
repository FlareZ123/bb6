import Raw132RunStackFast
namespace BB6.Agent2RunStackFast

def checkHeader (C : Certificate) : Bool :=
  decide (C.ctxL ≤ C.depth ∧ C.ctxR ≤ C.depth) &&
  has C (0,[],[]) && (next C.leftEdges []).contains [] && (next C.rightEdges []).contains []

theorem check_from_parts (C : Certificate) (hh : checkHeader C = true)
    (hs : C.states.all (fun s _ => checkState C s) = true) : check C = true :=
  Bool.and_eq_true_iff.mpr ⟨hh,hs⟩

theorem Dict.all_node {κ ν : Type} (f : κ → ν → Bool) (k : κ) (v : ν)
    (l r : Dict κ ν) (hk : f k v = true) (hl : l.all f = true) (hr : r.all f = true) :
    (Dict.node k v l r).all f = true := by simp [Dict.all,hk,hl,hr]
end BB6.Agent2RunStackFast
