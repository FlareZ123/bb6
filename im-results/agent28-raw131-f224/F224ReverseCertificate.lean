import Raw131F224Word
import ReverseWordCore

namespace BB6.Agent28F224Reverse
open BB6Coverage
open BB6.Agent46Raw131F224 (WordStep Macro macro_word never_of_invariant table)
open BB6.Agent28ReverseWord

abbrev z := false
abbrev o := true

def rules : List Rule := [⟨z,o,[o],[z]⟩,⟨o,z,[o],[o]⟩,
  ⟨z,z,[z,o,z],[o,o,o]⟩,⟨o,z,[z,o,z],[o,o,o]⟩]

def terminals : List Terminal := [
  ⟨z,[z,o,o],[o,o,o,z],true⟩,
  ⟨o,[z,z,o],[z,o,z,o],true⟩,
  ⟨o,[z,z,z,z],[z,o,o,o,z],true⟩,
  ⟨o,[],[z,o,o,o,z],false⟩,
  ⟨o,[z],[z,o,o,o,z],false⟩,
  ⟨o,[z,z],[z,o,o,o,z],false⟩,
  ⟨o,[z,z,z],[z,o,o,o,z],false⟩,
  ⟨z,[z,o],[o,o,o,z,o,o,o,z],false⟩]

def tokens : List (List Bool) := [[o],[z,o,z]]
def stop : List Bool := [z,z,z,o]
def seed : List Bool := [o,o,o,z]

/-- The generic prepend relation contains the original exact F224 relation. -/
theorem word_bridge {g R S} (h : WordStep g R S) : Rewrite rules terminals g R S := by
  induction h with
  | oneE _ ih => exact .prepend ⟨z,o,[o],[z]⟩ (by simp [rules]) ih
  | oneG _ ih => exact .prepend ⟨o,z,[o],[o]⟩ (by simp [rules]) ih
  | @block g R S h ih =>
    cases g with
    | false => exact .prepend ⟨z,z,[z,o,z],[o,o,o]⟩ (by simp [rules]) ih
    | true => exact .prepend ⟨o,z,[z,o,z],[o,o,o]⟩ (by simp [rules]) ih
  | turn1 R => exact .terminalCopy ⟨z,[z,o,o],[o,o,o,z],true⟩ (by simp [terminals]) rfl R
  | turn2 R => exact .terminalCopy ⟨o,[z,z,o],[z,o,z,o],true⟩ (by simp [terminals]) rfl R
  | turn3 R => exact .terminalCopy ⟨o,[z,z,z,z],[z,o,o,o,z],true⟩ (by simp [terminals]) rfl R
  | empty => exact .terminalExact ⟨o,[],[z,o,o,o,z],false⟩ (by simp [terminals]) rfl
  | short1 => exact .terminalExact ⟨o,[z],[z,o,o,o,z],false⟩ (by simp [terminals]) rfl
  | short2 => exact .terminalExact ⟨o,[z,z],[z,o,o,o,z],false⟩ (by simp [terminals]) rfl
  | short3 => exact .terminalExact ⟨o,[z,z,z],[z,o,o,o,z],false⟩ (by simp [terminals]) rfl
  | blockShort => exact .terminalExact ⟨z,[z,o],[o,o,o,z,o,o,o,z],false⟩ (by simp [terminals]) rfl

theorem bad_bridge {R} (h : BB6.Agent46Raw131F224.Bad R) : Bad tokens stop R := by
  induction h with
  | stop R => exact .base R
  | one _ ih => exact .prepend [o] (by simp [tokens]) ih
  | block _ ih => exact .prepend [z,o,z] (by simp [tokens]) ih

/-- A concrete reverse DFA plus its finite relations closes every completion
    of the original one-hole table; no determinization of its reversal is needed. -/
theorem never_of_reverse_certificate {k : Nat} {d : DFA k}
    (c : Certificate d rules terminals tokens stop seed)
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_invariant (fun R => d.accept (d.read R) = true) c.seedAccepted _ _ m hm
  · intro R hR hb
    exact c.safe hR (bad_bridge hb)
  · intro R V n hR h
    obtain ⟨g,hg⟩ := macro_word h
    exact c.step (word_bridge hg) hR

#print axioms word_bridge
#print axioms bad_bridge
#print axioms never_of_reverse_certificate
end BB6.Agent28F224Reverse
