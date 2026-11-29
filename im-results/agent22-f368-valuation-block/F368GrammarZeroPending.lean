import F368ZeroPending
import F368BoundedPending
import F368GrammarRise

namespace F368.Grammar.ZeroBlock
open Bounded (next pendingIter AtBoundary checkAll boundary_block)
open F368.ZeroPending (Path PendingThrough)

/-- Exact output-bearing projection of the same proof-producing evaluator as
    Bounded.next. -/
def rule : SuffixRule (List Tok) := fun s p =>
  (evalCert 2048 (scanPhase p) s).map fun c => ((splitBlocks c.out).2,(splitBlocks c.out).1)

theorem next_eq (p : Bool) (s : List Tok) : next p s = (rule s p).map Prod.fst := by
  unfold next rule
  cases evalCert 2048 (scanPhase p) s <;> rfl

theorem next_of_rule {p : Bool} {s t : List Tok} {v : List Bool}
    (h : rule s p = some (t,v)) : next p s = some t := by
  simp [next_eq,h]

def marker : List Tok → Bool
  | .capB::_ | .b::_ => true
  | _ => false

theorem marker_out {s g : List Tok} (h : Rise.Out .P s g) (hs : marker s = true) :
    (splitBlocks g).1 = [false] ∧ marker (splitBlocks g).2 = true := by
  cases h <;> simp_all [marker,splitBlocks]

theorem marker_rule {s t : List Tok} (hs : marker s = true) (h : next true s = some t) :
    rule s true = some (t,[false]) ∧ marker t = true := by
  unfold next at h
  cases he : evalCert 2048 (scanPhase true) s with
  | none => simp [he] at h
  | some c =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst t
    have ho := Rise.evalCert_out he
    change Rise.Out .P s c.out at ho
    obtain ⟨hv,hm⟩ := marker_out ho hs
    exact ⟨by simp [rule,he,hv],hm⟩

/-- Only this extra Boolean check is required at each clean boundary. -/
def checkFirst (s : List Tok) : Bool :=
  match rule s true with
  | none => false
  | some (t,v) => (v == List.replicate v.length false) && marker t

theorem checkFirst_sound {s : List Tok} (h : checkFirst s = true) :
    ∃ t m, rule s true = some (t,List.replicate m false) ∧ marker t = true := by
  unfold checkFirst at h
  cases hr : rule s true with
  | none => simp [hr] at h
  | some q =>
    rcases q with ⟨t,v⟩
    simp only [hr,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨t,v.length,by rw [← h.1],h.2⟩

theorem marker_path {k : Nat} {s t : List Tok} (hm : marker s = true)
    (hi : pendingIter k s = some t) : ∃ E, Path rule k s t E := by
  induction k generalizing s t with
  | zero =>
    simp [pendingIter] at hi
    subst t
    exact ⟨0,Path.nil s⟩
  | succ k ih =>
    cases he : next true s with
    | none => simp [pendingIter,he] at hi
    | some u =>
      simp only [pendingIter,he,Option.bind_some] at hi
      obtain ⟨hr,hu⟩ := marker_rule hm he
      obtain ⟨E,hp⟩ := ih hu hi
      exact ⟨1+E,Path.cons (by simpa using hr) hp⟩

theorem first_path {k : Nat} {s t : List Tok} (hf : checkFirst s = true)
    (hi : pendingIter k s = some t) : ∃ E, Path rule k s t E := by
  cases k with
  | zero =>
    simp [pendingIter] at hi
    subst t
    exact ⟨0,Path.nil s⟩
  | succ k =>
    obtain ⟨u,m,hr,hm⟩ := checkFirst_sound hf
    have he := next_of_rule hr
    simp only [pendingIter,he,Option.bind_some] at hi
    obtain ⟨E,hp⟩ := marker_path hm hi
    exact ⟨m+E,Path.cons hr hp⟩

/-- Conditional on the existing finite suffix closure and the inexpensive
    first-output check, the next cap+1 pending decisions are equivalent to
    membership in the same zero cylinder at every clean boundary. -/
theorem boundary_zero_cylinder {a : Array Nat} {cap : Nat} (hc : checkAll a cap)
    {s : List Tok} (hs : AtBoundary a s) (hf : checkFirst s = true) (P : Nat) :
    PendingThrough rule (cap+1) P s ↔ ∃ H, P = mulXPow (cap+1) H := by
  obtain ⟨t,u,hi,hd,hu⟩ := boundary_block hc hs cap (by omega)
  obtain ⟨E,hp⟩ := first_path hf hi
  exact F368.ZeroPending.pending_iff_zero_cylinder hp P

/-- The accelerated block comprises the exact valuation number of pending
    calls, followed by one certified clean rule returning to the roster. -/
theorem boundary_advance {a : Array Nat} {cap : Nat} (hc : checkAll a cap)
    {s : List Tok} (hs : AtBoundary a s) (hf : checkFirst s = true)
    (k H : Nat) (hk : k ≤ cap) (hH : polyParity H = true) :
    ∃ t u E v,
      polyAdvance rule k (mulXPow k H) s = some ⟨H <<< E,t,E⟩ ∧
      polyPhase (H <<< E) = false ∧
      rule t false = some (u,v) ∧ AtBoundary a u := by
  obtain ⟨t,u,hi,hd,hu⟩ := boundary_block hc hs k hk
  obtain ⟨E,hp⟩ := first_path hf hi
  obtain ⟨ha,hphase⟩ := F368.ZeroPending.advance_exact_valuation hp hH
  rw [next_eq] at hd
  cases hr : rule t false with
  | none => simp [hr] at hd
  | some q =>
    rcases q with ⟨u',v⟩
    simp only [hr,Option.map_some,Option.some.injEq] at hd
    subst u'
    exact ⟨t,u,E,v,ha,hphase,hr,hu⟩

#print axioms boundary_zero_cylinder
#print axioms boundary_advance
end F368.Grammar.ZeroBlock
