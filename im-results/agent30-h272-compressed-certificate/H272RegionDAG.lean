import H272RegionLoop

namespace H272Region

inductive Instr where
  | prim (l : Letter)
  | seq (i j : Nat)
  | rep (i n : Nat) (db : Int)
  deriving Repr

structure Entry where
  dom : Region
  op : Instr
  deriving Repr

def checkEntry (a : Array Summary) (e : Entry) : Option Summary :=
  match e.op with
  | .prim l => primitive e.dom l
  | .seq i j => do
    let f ← a[i]?
    let g ← a[j]?
    join e.dom f g
  | .rep i n db => do
    let f ← a[i]?
    loop e.dom f n db

def Good (a : Array Summary) : Prop :=
  ∀ (i : Nat) (s : Summary), a[i]?=some s → s.Sound

theorem good_empty : Good #[] := by
  intro i s h
  simp at h

theorem checkEntry_sound {a : Array Summary} {e : Entry} {s : Summary}
    (ha : Good a) (h : checkEntry a e = some s) : s.Sound := by
  rcases e with ⟨r,op⟩
  cases op with
  | prim l => exact primitive_sound h
  | seq i j =>
    simp only [checkEntry] at h
    cases hi : a[i]? with
    | none => simp [hi] at h
    | some f =>
      rw [hi] at h
      cases hj : a[j]? with
      | none => simp [hj] at h
      | some g =>
        rw [hj] at h
        exact join_sound (ha i f hi) (ha j g hj) h
  | rep i n db =>
    simp only [checkEntry] at h
    cases hi : a[i]? with
    | none => simp [hi] at h
    | some f =>
      rw [hi] at h
      exact loop_sound (ha i f hi) h

theorem good_push {a : Array Summary} {s : Summary} (ha : Good a) (hs : s.Sound) :
    Good (a.push s) := by
  intro i t h
  rw [Array.getElem?_push] at h
  split at h
  · cases h; exact hs
  · exact ha i t h

def build (a : Array Summary) : List Entry → Option (Array Summary)
  | [] => some a
  | e::es => (checkEntry a e).bind (fun s => build (a.push s) es)

theorem build_sound {a b : Array Summary} {es : List Entry} (ha : Good a)
    (h : build a es = some b) : Good b := by
  induction es generalizing a with
  | nil => cases h; exact ha
  | cons e es ih =>
    simp only [build] at h
    cases he : checkEntry a e with
    | none => simp [he] at h
    | some s =>
      rw [he] at h
      exact ih (good_push ha (checkEntry_sound ha he)) h

structure Use where
  idx : Nat
  n : Nat
  db : Int
  deriving Repr

def use (a : Array Summary) (p : Point) (u : Use) : Option Point :=
  (a[u.idx]?).bind (fun s => applyN s p u.n u.db)

theorem use_sound {a : Array Summary} {p q : Point} {u : Use}
    (ha : Good a) (h : use a p u = some q) : Rch p q := by
  unfold use at h
  cases hu : a[u.idx]? with
  | none => simp [hu] at h
  | some s =>
    rw [hu] at h
    exact applyN_sound (ha u.idx s hu) h

def route (a : Array Summary) (p : Point) : List Use → Option Point
  | [] => some p
  | u::us => (use a p u).bind (fun q => route a q us)

theorem route_sound {a : Array Summary} {p q : Point} {us : List Use}
    (ha : Good a) (h : route a p us = some q) : Rch p q := by
  induction us generalizing p with
  | nil => cases h; exact rch_refl _
  | cons u us ih =>
    simp only [route] at h
    cases hu : use a p u with
    | none => simp [hu] at h
    | some t =>
      rw [hu] at h
      exact rch_trans (use_sound ha hu) (ih h)

/-- The proposed table and route are untrusted data.  All entries have
    backward-only references through build, and all applications are checked. -/
theorem certificate {es : List Entry} {a : Array Summary} {p q : Point} {us : List Use}
    (ht : build #[] es = some a) (hr : route a p us = some q) : Rch p q :=
  route_sound (build_sound good_empty ht) hr

/-- Direct interface to the exact arithmetic Reach used by the source clock
    bridge. No new arithmetic relation is introduced at the endpoint. -/
theorem ab_endpoint {a b c d : Int}
    (h : Rch ⟨a+b,b⟩ ⟨c+d,d⟩) : ∃ n r, H272RankBound.Reach a b c d n r := by
  simpa [Rch,Point.a] using h

#print axioms build_sound
#print axioms route_sound
#print axioms certificate
#print axioms ab_endpoint
end H272Region
