import Raw131F224Word
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46Raw131F224
open BB6Coverage

/-- The certificate automaton reads the current A cell (1) followed by
    the explicit right stack. It need not identify trailing-zero variants:
    the finite short-tail productions below handle them exactly. -/
structure WordDFA (k : Nat) where
  start : Fin k
  next : Fin k → Bool → Fin k
  final : Fin k → Bool

def WordDFA.run (d : WordDFA k) (q : Fin k) : List Bool → Fin k
  | [] => q
  | b::r => d.run (d.next q b) r

def WordDFA.root (d : WordDFA k) : Fin k := d.next d.start true
def WordDFA.accept (d : WordDFA k) (R : List Bool) : Prop :=
  d.final (d.run d.root R) = true

/-- Local obligations on finite state sets and products. `badPrefix`
    follows 1 or 010; `dead` excludes 0001 and arbitrary suffixes.
    `pair` follows the two-mode word transducer; `sameTail` handles
    its literal common suffix. A solver can discover these relations,
    but none of its results are trusted by the proof. -/
structure WordCertificate (d : WordDFA k) where
  badPrefix : Fin k → Bool
  dead : Fin k → Bool
  pair : Bool → Fin k → Fin k → Bool
  sameTail : Fin k → Fin k → Bool

structure WordCertificate.Valid {d : WordDFA k} (c : WordCertificate d) : Prop where
  seed : d.accept [true,true,true,false]
  badRoot : c.badPrefix d.root = true
  badOne : ∀ x, c.badPrefix x = true → c.badPrefix (d.next x true) = true
  badBlock : ∀ x, c.badPrefix x = true →
    c.badPrefix (d.run x [false,true,false]) = true
  badStop : ∀ x, c.badPrefix x = true →
    c.dead (d.run x [false,false,false,true]) = true
  deadStep : ∀ x b, c.dead x = true → c.dead (d.next x b) = true
  deadFinal : ∀ x, c.dead x = true → d.final x = false
  pairRoot : ∀ g, c.pair g d.root d.root = true
  pairOneE : ∀ x y, c.pair true x y = true →
    c.pair false (d.next x true) (d.next y false) = true
  pairOneG : ∀ x y, c.pair false x y = true →
    c.pair true (d.next x true) (d.next y true) = true
  pairBlock : ∀ g x y, c.pair false x y = true →
    c.pair g (d.run x [false,true,false]) (d.run y [true,true,true]) = true
  pairTurn1 : ∀ x y, c.pair false x y = true →
    c.sameTail (d.run x [false,true,true]) (d.run y [true,true,true,false]) = true
  pairTurn2 : ∀ x y, c.pair true x y = true →
    c.sameTail (d.run x [false,false,true]) (d.run y [false,true,false,true]) = true
  pairTurn3 : ∀ x y, c.pair true x y = true →
    c.sameTail (d.run x [false,false,false,false])
      (d.run y [false,true,true,true,false]) = true
  pairShort : ∀ x y (z : Fin 4), c.pair true x y = true →
    d.final (d.run x (List.replicate z.val false)) = true →
    d.final (d.run y [false,true,true,true,false]) = true
  pairBlockShort : ∀ x y, c.pair false x y = true →
    d.final (d.run x [false,true]) = true →
    d.final (d.run y [true,true,true,false,true,true,true,false]) = true
  sameStep : ∀ x y b, c.sameTail x y = true →
    c.sameTail (d.next x b) (d.next y b) = true
  sameFinal : ∀ x y, c.sameTail x y = true → d.final x = true → d.final y = true

theorem dead_suffix {d : WordDFA k} {c : WordCertificate d} (h : c.Valid)
    (R : List Bool) (x : Fin k) (hx : c.dead x = true) :
    d.final (d.run x R) = false := by
  induction R generalizing x with
  | nil => exact h.deadFinal x hx
  | cons b R ih => exact ih _ (h.deadStep x b hx)

theorem bad_rejected {d : WordDFA k} {c : WordCertificate d} (h : c.Valid)
    {R : List Bool} (hb : Bad R) :
    ∀ x, c.badPrefix x = true → d.final (d.run x R) = false := by
  induction hb with
  | stop R =>
    intro x hx
    exact dead_suffix h R _ (h.badStop x hx)
  | one _ ih =>
    intro x hx
    exact ih _ (h.badOne x hx)
  | block _ ih =>
    intro x hx
    exact ih _ (h.badBlock x hx)

theorem same_suffix {d : WordDFA k} {c : WordCertificate d} (h : c.Valid)
    (R : List Bool) (x y : Fin k) (hp : c.sameTail x y = true) :
    d.final (d.run x R) = true → d.final (d.run y R) = true := by
  induction R generalizing x y with
  | nil => exact h.sameFinal x y hp
  | cons b R ih => exact ih _ _ (h.sameStep x y b hp)

theorem word_preserved {d : WordDFA k} {c : WordCertificate d} (h : c.Valid)
    {g R S} (ht : WordStep g R S) :
    ∀ x y, c.pair g x y = true →
      d.final (d.run x R) = true → d.final (d.run y S) = true := by
  induction ht with
  | oneE _ ih =>
    intro x y hp ha
    exact ih _ _ (h.pairOneE x y hp) ha
  | oneG _ ih =>
    intro x y hp ha
    exact ih _ _ (h.pairOneG x y hp) ha
  | block _ ih =>
    intro x y hp ha
    exact ih _ _ (h.pairBlock _ x y hp) ha
  | turn1 R =>
    intro x y hp ha
    exact same_suffix h R _ _ (h.pairTurn1 x y hp) ha
  | turn2 R =>
    intro x y hp ha
    exact same_suffix h R _ _ (h.pairTurn2 x y hp) ha
  | turn3 R =>
    intro x y hp ha
    exact same_suffix h R _ _ (h.pairTurn3 x y hp) ha
  | empty =>
    intro x y hp ha
    exact h.pairShort x y 0 hp ha
  | short1 =>
    intro x y hp ha
    exact h.pairShort x y 1 hp ha
  | short2 =>
    intro x y hp ha
    exact h.pairShort x y 2 hp ha
  | short3 =>
    intro x y hp ha
    exact h.pairShort x y 3 hp ha
  | blockShort =>
    intro x y hp ha
    exact h.pairBlockShort x y hp ha

/-- All compatible literal machines are nonhalting if the finite
    obligations of a word certificate hold. -/
theorem never_of_word_certificate {d : WordDFA k} {c : WordCertificate d}
    (h : c.Valid) (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_invariant d.accept h.seed _ _ m hm
  · intro R ha hb
    have hf := bad_rejected h hb d.root h.badRoot
    have ht : d.final (d.run d.root R) = true := ha
    rw [hf] at ht
    contradiction
  · intro R S n ha ht
    obtain ⟨g,hg⟩ := macro_word ht
    exact word_preserved h hg d.root d.root (h.pairRoot g) ha

#print axioms never_of_word_certificate
end BB6.Agent46Raw131F224
