import F368ValuationHazard
namespace F368
namespace TraceChecker
open NestedFatal (word)
open ValuationHazard (InnerPath)

/-- A suffix transition with a kernel proof for arbitrary unread right tape. -/
structure Rule where
  input : List Bool
  phase : Bool
  output : List Bool
  suffix : List Bool
  ticks : Nat
  sound : ∀ r, run ticks (d (blockLeft phase (pre input blank)) r) =
    some (a (word output (pre suffix blank)) r)

/-- The quotient certificate avoids evaluating a recursive polynomial division. -/
def numerator (p : Bool) (P : Nat) : Nat := if p then P else (P <<< 1) ^^^ 1

def nextCode (r : Rule) (Q : Nat) : Nat := (Q <<< r.output.length) ^^^ polyValue 0 r.output

theorem phase_of_certificate (p : Bool) (P Q : Nat) (h : mulX Q = numerator p P) : polyPhase P = p := by
  have hp := congrArg polyParity h
  rw [polyParity_mulX] at hp
  cases p with
  | true =>
    change false = polyParity P at hp
    simp [polyPhase,← hp]
  | false =>
    change false = polyParity ((P <<< 1) ^^^ 1) at hp
    rw [polyParity_xor,polyParity_shift,show polyParity 1 = true from polyParity_bit true] at hp
    cases hP : polyParity P with
    | false => simp [hP] at hp
    | true => simp [polyPhase,hP]

theorem step_path (r : Rule) (P Q : Nat) (w : List Bool)
    (hw : polyWord w = P) (h : mulX Q = numerator r.phase P) :
    ∃ w' n, (∀ tail, run n (d (word w (pre r.input blank)) tail) =
      some (a (word w' (pre r.suffix blank)) tail)) ∧ polyWord w' = nextCode r Q := by
  have hp := phase_of_certificate r.phase P Q h
  have hphase : (blockScan false w).phase = r.phase := by rw [← polyPhase_word,hw,hp]
  have hQ : polyWord (blockScan false w).out = Q := by
    apply mulX_injective
    rw [blockScan_polynomial,hphase,hw,h]
    rfl
  have hr : ∀ t, run r.ticks (d (blockLeft (blockScan false w).phase (pre r.input blank)) t) =
      some (a (word r.output (pre r.suffix blank)) t) := by
    rw [hphase]
    exact r.sound
  refine ⟨(blockScan false w).out++r.output,(blockScan false w).ticks+r.ticks+2*(bitWords (blockScan false w).out).length,?_,?_⟩
  · intro tail
    have hs := blockSuffixReturn w (pre r.input blank) (word r.output (pre r.suffix blank)) tail r.ticks hr
    unfold word at *
    rw [bitWords_append,pairs_append]
    exact hs
  · rw [polyWord_append,hQ]
    rfl

/-- Each entry contains an index into the checked finite suffix-rule table
    and a quotient polynomial. The checker validates every transition. -/
def check (rules : Array Rule) : List (Nat × Nat) → Nat → List Bool → Option (Nat × List Bool)
  | [],P,s => some (P,s)
  | (i,Q)::cs,P,s =>
    match rules[i]? with
    | none => none
    | some r =>
      if r.input == s && mulX Q == numerator r.phase P then
        check rules cs (nextCode r Q) r.suffix
      else none

theorem check_sound (rules : Array Rule) (cs : List (Nat × Nat)) (P P' : Nat) (s s' : List Bool)
    (h : check rules cs P s = some (P',s')) (w : List Bool) (hw : polyWord w = P) :
    ∃ w', polyWord w' = P' ∧ InnerPath cs.length (word w (pre s blank)) (word w' (pre s' blank)) := by
  induction cs generalizing P s w with
  | nil =>
    simp [check] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨w,hw,InnerPath.nil _⟩
  | cons c cs ih =>
    rcases c with ⟨i,Q⟩
    cases hr : rules[i]? with
    | none => simp [check,hr] at h
    | some r =>
      simp only [check,hr] at h
      split at h
      · next hcond =>
        have hc : r.input = s ∧ mulX Q = numerator r.phase P := by simpa using hcond
        obtain ⟨v,n,hn,hv⟩ := step_path r P Q w hw hc.2
        obtain ⟨w',hw',hp⟩ := ih (nextCode r Q) r.suffix h v hv
        refine ⟨w',hw',?_⟩
        rw [← hc.1]
        exact InnerPath.cons hn hp
      · contradiction

theorem path_append {n m : Nat} {l t l' : Tape} (h : InnerPath n l t) (h' : InnerPath m t l') :
    InnerPath (n+m) l l' := by
  induction h with
  | nil => simpa using h'
  | cons hr hp ih => simpa [Nat.succ_add] using InnerPath.cons hr (ih h')

#print axioms check_sound
#print axioms path_append
end TraceChecker
end F368
