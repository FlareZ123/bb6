import F368RunPackedEval
import F368GrammarOutSound
namespace F368.Grammar.RunPacked
open Rise
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def Anom.key : Anom → Nat
  | .B => 1 | .C => 2 | .b => 3

def RW.key : RW → Nat
  | .endRun r => r.code <<< 2
  | .seg r x t => (t.key <<< (r.len+3)) + (r.code <<< 2) + x.key

/-- Key collisions cannot produce false positives: equality is checked
    on the complete representation, not on the key. -/
def search (a : Array RW) (x : RW) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | f+1,l,h => if l<h then
    let m := (l+h)/2
    match a[m]? with
    | none => false
    | some y => if x.key=y.key then decide (x=y) else if x.key<y.key then search a x f l m else search a x f (m+1) h
    else false

def contains (a : Array RW) (x : RW) : Bool := search a x 16 0 a.size

theorem search_sound (a : Array RW) (x : RW) (f l h : Nat)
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
        next heq =>
          have hxy := of_decide_eq_true hs
          subst y
          exact ⟨_,he⟩
        next hneq =>
          split at hs
          next hx => exact ih _ _ hs
          next hx => exact ih _ _ hs
    next hn => contradiction

def AtBoundary (a : Array RW) (s : RW) : Prop := ∃ i : Nat, a[i]? = some s

def checkD (a : Array RW) (s : RW) : Bool :=
  match nextFast false s with
  | none => false
  | some t => contains a t

/-- Also require that every pending prefix consists entirely of U blocks. -/
def checkP (s : RW) : Option RW := do
  let t ← evalFast 128 .P s
  if t.prefix.code = 1 <<< t.prefix.len then some t.normalize else none

def checkRow (a : Array RW) : Nat → RW → Bool
  | 0,s => checkD a s
  | n+1,s => checkD a s &&
    match checkP s with
    | none => false
    | some t => checkRow a n t

theorem checkD_sound {a : Array RW} {s : RW} (h : checkD a s = true) :
    ∃ t, nextFast false s = some t ∧ AtBoundary a t := by
  unfold checkD at h
  split at h
  · contradiction
  · rename_i t ht
    exact ⟨t,ht,search_sound a t 16 0 a.size h⟩

def pendingIter : Nat → RW → Option RW
  | 0,s => some s
  | n+1,s => (checkP s).bind (pendingIter n)

theorem row_sound {a : Array RW} {s : RW} {n : Nat} (h : checkRow a n s = true) :
    ∀ k, k ≤ n → ∃ t u, pendingIter k s = some t ∧ nextFast false t = some u ∧ AtBoundary a u := by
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

def checkAll (a : Array RW) (n : Nat) : Prop :=
  ∀ (i : Nat) (c : RW), a[i]? = some c → checkRow a n c = true

theorem boundary_block {a : Array RW} {n : Nat} (h : checkAll a n)
    {s : RW} (hs : AtBoundary a s) (k : Nat) (hk : k ≤ n) :
    ∃ t u, pendingIter k s = some t ∧ nextFast false t = some u ∧ AtBoundary a u := by
  obtain ⟨i,hi⟩ := hs
  exact row_sound (h i s hi) k hk

theorem checkP_step {s t : RW} (h : checkP s = some t) : nextFast true s = some t := by
  unfold checkP at h
  cases he : evalFast 128 .P s with
  | none => simp [he] at h
  | some v =>
    simp only [he,bind,Option.bind_some] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst t
      simp [nextFast,corePhase,he]
    · contradiction

#print axioms boundary_block
#print axioms checkP_step
end F368.Grammar.RunPacked
