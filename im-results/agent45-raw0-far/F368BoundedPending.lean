import F368GrammarRules
namespace F368.Grammar.Bounded
open TraceChecker (Rule)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def digit : Tok → Nat
  | .u => 1 | .v => 2 | .capB => 3 | .c => 4 | .b => 5

def pack : List Tok → Nat
  | [] => 0
  | x::xs => digit x + 8 * pack xs

def decodeDigit : Nat → Tok
  | 1 => .u | 2 => .v | 3 => .capB | 4 => .c | _ => .b

def unpackFuel : Nat → Nat → List Tok
  | 0,_ => []
  | f+1,n => if n=0 then [] else decodeDigit (n % 8) :: unpackFuel f (n / 8)

def unpack (n : Nat) : List Tok := unpackFuel n n

theorem digit_range (x : Tok) : 0 < digit x ∧ digit x < 8 := by cases x <;> decide

theorem pack_length (w : List Tok) : w.length ≤ pack w := by
  induction w with
  | nil => decide
  | cons x w ih =>
    have h := (digit_range x).1
    simp only [pack,List.length_cons]
    omega

theorem unpackFuel_pack (w : List Tok) (f : Nat) (hf : w.length ≤ f) :
    unpackFuel f (pack w) = w := by
  induction w generalizing f with
  | nil => cases f <;> simp [unpackFuel,pack]
  | cons x w ih =>
    cases f with
    | zero => simp at hf
    | succ f =>
      have hf' : w.length ≤ f := by simpa using hf
      have hd := digit_range x
      have hn : digit x + 8*pack w ≠ 0 := by omega
      have hm : (digit x + 8*pack w) % 8 = digit x := by omega
      have hq : (digit x + 8*pack w) / 8 = pack w := by omega
      simp only [pack,unpackFuel,hn,ite_false,hm,hq,ih _ hf']
      cases x <;> rfl

theorem unpack_pack (w : List Tok) : unpack (pack w) = w :=
  unpackFuel_pack w _ (pack_length w)

def search (a : Array Nat) (x : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | f+1,l,h => if l<h then
    let m := (l+h)/2
    match a[m]? with
    | none => false
    | some y => if x=y then true else if x<y then search a x f l m else search a x f (m+1) h
    else false

def contains (a : Array Nat) (x : Nat) : Bool := search a x 16 0 a.size

theorem search_sound (a : Array Nat) (x : Nat) (f l h : Nat)
    (hs : search a x f l h = true) : ∃ i : Nat, a[i]? = some x := by
  induction f generalizing l h with
  | zero => simp [search] at hs
  | succ f ih =>
    simp only [search] at hs
    split at hs
    next hl =>
      split at hs
      next he => contradiction
      next y he =>
        split at hs
        next heq => subst y; exact ⟨_,he⟩
        next hneq =>
          split at hs
          next hx => exact ih _ _ hs
          next hx => exact ih _ _ hs
    next hn => contradiction

theorem contains_sound (a : Array Nat) (x : Nat) (h : contains a x = true) :
    ∃ i : Nat, a[i]? = some x := search_sound a x 16 0 a.size h

/-- Exact suffix projection of the source proof-producing evaluator. -/
def next (p : Bool) (s : List Tok) : Option (List Tok) :=
  (evalCert 2048 (scanPhase p) s).map fun c => (splitBlocks c.out).2

theorem next_rule {p : Bool} {s t : List Tok} (h : next p s = some t) :
    ∃ r, makeRule 2048 p s = some (r,t) := by
  unfold next at h
  cases he : evalCert 2048 (scanPhase p) s with
  | none => simp [he] at h
  | some c =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst t
    unfold makeRule
    rw [he]
    exact ⟨_,rfl⟩

def AtBoundary (a : Array Nat) (s : List Tok) : Prop := ∃ i : Nat, a[i]? = some (pack s)

def checkD (a : Array Nat) (s : List Tok) : Bool :=
  match next false s with
  | none => false
  | some t => contains a (pack t)

def checkRow (a : Array Nat) : Nat → List Tok → Bool
  | 0,s => checkD a s
  | n+1,s => checkD a s &&
    match next true s with
    | none => false
    | some t => checkRow a n t

theorem checkD_sound {a : Array Nat} {s : List Tok} (h : checkD a s = true) :
    ∃ t, next false s = some t ∧ AtBoundary a t := by
  unfold checkD at h
  split at h
  · contradiction
  · rename_i t ht
    exact ⟨t,ht,contains_sound a (pack t) h⟩

def pendingIter : Nat → List Tok → Option (List Tok)
  | 0,s => some s
  | n+1,s => (next true s).bind (pendingIter n)

theorem row_sound {a : Array Nat} {s : List Tok} {n : Nat} (h : checkRow a n s = true) :
    ∀ k, k ≤ n → ∃ t u, pendingIter k s = some t ∧ next false t = some u ∧ AtBoundary a u := by
  induction n generalizing s with
  | zero =>
    intro k hk
    have : k=0 := by omega
    subst k
    obtain ⟨u,hu,ha⟩ := checkD_sound h
    exact ⟨s,u,rfl,hu,ha⟩
  | succ n ih =>
    simp only [checkRow,Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero =>
      obtain ⟨u,hu,ha⟩ := checkD_sound h.1
      exact ⟨s,u,rfl,hu,ha⟩
    | succ k =>
      have h2 := h.2
      split at h2
      · contradiction
      · rename_i v hv
        obtain ⟨t,u,ht,hu,ha⟩ := ih h2 k (by omega)
        exact ⟨t,u,by simp [pendingIter,hv,ht],hu,ha⟩

def checkAll (a : Array Nat) (n : Nat) : Prop :=
  ∀ (i c : Nat), a[i]? = some c → checkRow a n (unpack c) = true

theorem boundary_block {a : Array Nat} {n : Nat} (h : checkAll a n)
    {s : List Tok} (hs : AtBoundary a s) (k : Nat) (hk : k ≤ n) :
    ∃ t u, pendingIter k s = some t ∧ next false t = some u ∧ AtBoundary a u := by
  obtain ⟨i,hi⟩ := hs
  have hrow := h i (pack s) hi
  rw [unpack_pack] at hrow
  exact row_sound hrow k hk

#print axioms boundary_block
#print axioms next_rule
end F368.Grammar.Bounded
