import TernaryController
import Lean.Elab.Tactic.Omega

namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller

/-- Finite relational paths. A huge length is handled by generic theorems,
not by constructing every call. -/
inductive Path {α : Type} (rel : α → α → Prop) : Nat → α → α → Prop where
  | nil (s) : Path rel 0 s s
  | cons {n s t u} : rel s t → Path rel n t u → Path rel (n+1) s u

namespace Path
variable {α : Type} {rel : α → α → Prop}
theorem one {s t : α} (h : rel s t) : Path rel 1 s t := .cons h (.nil t)
theorem append {n m : Nat} {s t u : α} (h : Path rel n s t) (g : Path rel m t u) :
    Path rel (n+m) s u := by
  induction h with
  | nil => simpa using g
  | @cons n s t u h rest ih =>
    rw [show n+1+m=n+m+1 by omega]
    exact .cons h (ih g)
theorem split (n m : Nat) {s u : α} (h : Path rel (n+m) s u) :
    ∃ t, Path rel n s t ∧ Path rel m t u := by
  induction n generalizing s with
  | zero => exact ⟨s,.nil s,by simpa using h⟩
  | succ n ih =>
    rw [show n+1+m=n+m+1 by omega] at h
    cases h with
    | @cons _ _ t _ ht rest =>
      obtain ⟨v,hv,hu⟩ := ih rest
      exact ⟨v,.cons ht hv,hu⟩
theorem zero {s t : α} (h : Path rel 0 s t) : s=t := by cases h; rfl
theorem head {n : Nat} {s u : α} (h : Path rel (n+1) s u) :
    ∃ t, rel s t ∧ Path rel n t u := by cases h with | cons h g => exact ⟨_,h,g⟩
theorem single {s t : α} (h : Path rel 1 s t) : rel s t := by
  obtain ⟨u,hu,ht⟩ := head h
  rw [zero ht] at hu
  exact hu
end Path

/-- The list parameter is the suffix after its guaranteed zero MSB. -/
def GCall (s t : List Bool) : Prop := ∀ b r,
  Exec ⟨D,false::s,b::r⟩ ⟨F,b::false::t,r⟩
abbrev GPath := Path GCall

def FP (n : Nat) : Prop := ∀ s t, GPath (3^n) s t → ∀ b r,
  Exec (ent B 6 (sixes n ++ false::s) (b::r)) (outR B 2 (sixes n ++ false::t) r b)
def FQ (n : Nat) : Prop := ∀ s t, GPath (2*3^n) s t → ∀ b r,
  Exec (ent D 6 (sixes n ++ false::s) (b::r)) (outR B 2 (sixes n ++ false::t) r b)
def FR (n : Nat) : Prop := ∀ s t, GPath (3^n) s t → ∀ b r,
  Exec (ent C 2 (sixes n ++ false::s) (b::r)) (outR B 2 (sixes n ++ false::t) r b)

-- Literal fixed traces, copied as independent finite equations.
theorem enterP' (l r : List Bool) :
    Exec (ent B 6 (false::l) r) (outL D 13 (false::l) r) := ⟨10,by decide,rfl⟩
theorem enterR' (l r : List Bool) :
    Exec (ent C 2 (false::l) r) (outL D 13 (false::l) r) := ⟨8,by decide,rfl⟩
theorem enterQ' (l r : List Bool) :
    Exec (ent D 6 l r) (outL D 9 l r) := ⟨4,by decide,rfl⟩
theorem finishBase' (l r : List Bool) (b : Bool) :
    Exec (leftIn F 13 l (b::r)) (outR B 2 l r b) := ⟨4,by decide,rfl⟩
theorem midBase' (l r : List Bool) :
    Exec (leftIn F 9 (false::l) r) (outL D 13 (false::l) r) := ⟨17,by decide,rfl⟩
theorem bridgeP' (l r : List Bool) :
    Exec (leftIn B 13 (digit 2 ++ l) r) (outL C 12 (digit 2 ++ l) r) := ⟨1,by decide,rfl⟩
theorem bridgeQ' (l r : List Bool) :
    Exec (leftIn B 9 (digit 2 ++ l) r) (outL C 8 (digit 2 ++ l) r) := ⟨1,by decide,rfl⟩
theorem finishP' (l r : List Bool) (b : Bool) :
    Exec (leftIn B 12 (digit 2 ++ l) (b::r)) (outR B 2 (digit 6 ++ l) r b) := ⟨12,by decide,rfl⟩
theorem midQ' (l r : List Bool) :
    Exec (leftIn B 8 (digit 2 ++ l) r) (outL D 13 (digit 6 ++ l) r) := ⟨25,by decide,rfl⟩

infix:50 " ⟹₅₀ " => Exec

theorem fp0 : FP 0 := by
  intro s t h b r
  have g := Path.single h
  calc
    ent B 6 (false::s) (b::r) ⟹₅₀ outL D 13 (false::s) (b::r) := enterP' _ _
    _ ⟹₅₀ leftIn F 13 (false::t) (b::r) := g true (false::true::true::b::r)
    _ ⟹₅₀ _ := finishBase' _ _ _
theorem fr0 : FR 0 := by
  intro s t h b r
  have g := Path.single h
  calc
    ent C 2 (false::s) (b::r) ⟹₅₀ outL D 13 (false::s) (b::r) := enterR' _ _
    _ ⟹₅₀ leftIn F 13 (false::t) (b::r) := g true (false::true::true::b::r)
    _ ⟹₅₀ _ := finishBase' _ _ _
theorem fq0 : FQ 0 := by
  intro s t h b r
  obtain ⟨u,hu,ht⟩ := Path.split 1 1 h
  have g := Path.single hu
  have g' := Path.single ht
  calc
    ent D 6 (false::s) (b::r) ⟹₅₀ outL D 9 (false::s) (b::r) := enterQ' _ _
    _ ⟹₅₀ leftIn F 9 (false::u) (b::r) := g true (false::false::true::b::r)
    _ ⟹₅₀ outL D 13 (false::u) (b::r) := midBase' _ _
    _ ⟹₅₀ leftIn F 13 (false::t) (b::r) := g' true (false::true::true::b::r)
    _ ⟹₅₀ _ := finishBase' _ _ _

theorem pr_body' (n : Nat) (hq : FQ n) (hr : FR n) (s t : List Bool)
    (h : GPath (3^(n+1)) s t) (b : Bool) (r : List Bool) :
    outL D 13 (digit 6 ++ (sixes n ++ false::s)) (b::r) ⟹₅₀
    outR B 2 (sixes (n+1) ++ false::t) r b := by
  have h' : GPath (2*3^n+3^n) s t := by
    rw [show 2*3^n+3^n=3^(n+1) by rw [Nat.pow_succ]; omega]; exact h
  obtain ⟨u,hu,ht⟩ := Path.split (2*3^n) (3^n) h'
  calc
    _ ⟹₅₀ leftIn B 13 (digit 2 ++ (sixes n ++ false::u)) (b::r) :=
      hq s u hu true (false::true::true::b::r)
    _ ⟹₅₀ outL C 12 (digit 2 ++ (sixes n ++ false::u)) (b::r) := bridgeP' _ _
    _ ⟹₅₀ leftIn B 12 (digit 2 ++ (sixes n ++ false::t)) (b::r) :=
      hr u t ht false (false::true::true::b::r)
    _ ⟹₅₀ _ := finishP' _ _ _

theorem fp_succ (n : Nat) (hq : FQ n) (hr : FR n) : FP (n+1) := by
  intro s t h b r
  exact compose (enterP' (true::true::false::(sixes n ++ false::s)) (b::r))
    (pr_body' n hq hr s t h b r)
theorem fr_succ (n : Nat) (hq : FQ n) (hr : FR n) : FR (n+1) := by
  intro s t h b r
  exact compose (enterR' (true::true::false::(sixes n ++ false::s)) (b::r))
    (pr_body' n hq hr s t h b r)
theorem fq_succ (n : Nat) (hq : FQ n) (hr : FR n) : FQ (n+1) := by
  intro s t h b r
  have h' : GPath (2*3^n+3^n+3^(n+1)) s t := by
    rw [show 2*3^n+3^n+3^(n+1)=2*3^(n+1) by rw [Nat.pow_succ]; omega]; exact h
  obtain ⟨v,hv,ht⟩ := Path.split (2*3^n+3^n) (3^(n+1)) h'
  obtain ⟨u,hu,hv⟩ := Path.split (2*3^n) (3^n) hv
  calc
    ent D 6 (digit 6 ++ (sixes n ++ false::s)) (b::r) ⟹₅₀
      outL D 9 (digit 6 ++ (sixes n ++ false::s)) (b::r) := enterQ' _ _
    _ ⟹₅₀ leftIn B 9 (digit 2 ++ (sixes n ++ false::u)) (b::r) :=
      hq s u hu true (false::false::true::b::r)
    _ ⟹₅₀ outL C 8 (digit 2 ++ (sixes n ++ false::u)) (b::r) := bridgeQ' _ _
    _ ⟹₅₀ leftIn B 8 (digit 2 ++ (sixes n ++ false::v)) (b::r) :=
      hr u v hv false (false::false::true::b::r)
    _ ⟹₅₀ outL D 13 (digit 6 ++ (sixes n ++ false::v)) (b::r) := midQ' _ _
    _ ⟹₅₀ _ := pr_body' n hq hr v t ht b r

theorem finite_all_sizes (n : Nat) : FP n ∧ FQ n ∧ FR n := by
  induction n with
  | zero => exact ⟨fp0,fq0,fr0⟩
  | succ n ih => exact ⟨fp_succ n ih.2.1 ih.2.2,fq_succ n ih.2.1 ih.2.2,fr_succ n ih.2.1 ih.2.2⟩

#print axioms finite_all_sizes
end BB6.Agent50F344Finite
