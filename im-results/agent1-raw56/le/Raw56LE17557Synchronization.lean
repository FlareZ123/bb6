import Raw56LE17557FrameMachine

/-! Exact, unbounded synchronization of the rank-labelled 17557 epoch grammar.
The annotations store *remaining outer hit words*, rather than guessed numeric
defect bounds. Right zero-run lengths are encoded as `2*k+1` and the first
right one-run length as `2*x`. All internal right gaps in this orbit are odd. -/
namespace BB6.Agent11Raw56.LE17557Synchronization
open BB6.Agent1Raw56.LE17557FrameSchedule
open BB6.Agent1Raw56.LE17557ActionGrammar
open BB6.Agent1Raw56.LE17557FrameMachine

inductive Block where
  | hits : List Bool → Block
  | ones : Nat → Block -- half the physical one-run length
  deriving DecidableEq, Repr
abbrev Left := List Block
abbrev Tail := List (Nat × Nat) -- (half odd gap, following one-run)

structure Config where
  left : Left
  first : Nat -- half the first right one-run
  second : Nat
  tail : Tail
  deriving DecidableEq, Repr

def addHits (w : List Bool) (l : Left) : Left :=
  match w with
  | [] => l
  | _ :: _ => .hits w :: l

def liftLeft : Left → Left
  | [] => []
  | .hits w :: l => .hits (refine w) :: liftLeft l
  | .ones n :: l => .ones (2*n) :: liftLeft l

theorem refine_nonempty {w : List Bool} (h : w ≠ []) : refine w ≠ [] := by
  cases w with
  | nil => contradiction
  | cons a w => cases a <;> simp [refine, refineLetter]

theorem lift_addHits (w : List Bool) (l : Left) :
    liftLeft (addHits w l) = addHits (refine w) (liftLeft l) := by
  cases w with
  | nil => rfl
  | cons a w => cases a <;> rfl

/-- A carry traverses any consecutive one-blocks, then consumes the next
    scheduled C hit. Adjacent one-blocks are intentionally not normalized. -/
inductive CarryLeft : Left → Nat → Left → Prop where
  | hit (w : List Bool) (l : Left) :
      CarryLeft (.hits (false :: w) :: l) 0 (addHits w l)
  | ones (n : Nat) {l : Left} {d : Nat} {out : Left} :
      CarryLeft l d out → CarryLeft (.ones n :: l) (n+d) out

theorem CarryLeft.lift {l : Left} {d : Nat} {out : Left}
    (h : CarryLeft l d out) : CarryLeft (liftLeft l) (2*d) (liftLeft out) := by
  induction h with
  | hit w l =>
      simpa [liftLeft, refine_cons, refineLetter, lift_addHits] using
        CarryLeft.hit (refine w) (liftLeft l)
  | @ones n l d out h ih =>
      simpa [liftLeft, Nat.mul_add] using CarryLeft.ones (2*n) ih

/-- A tail is ready for a two-cell shrink iff it ends at infinity or its
    first internal gap has physical length at least three. -/
def gapOK : Tail → Prop
  | [] => True
  | (g,_) :: _ => 1 ≤ g

def shrink : Tail → Tail
  | [] => []
  | (g,c) :: t => (g-1,c) :: t

def bumpOne (c : Nat) (t : Tail) : Nat :=
  2*c + if t.isEmpty then 1 else 0

def liftSecond (b : Nat) (t : Tail) : Nat :=
  2*b + if t.isEmpty then 4 else 3

def laterTail : Tail → Tail
  | [] => []
  | (g,c) :: t => (2*g+1,bumpOne c t) :: laterTail t

def frontTail : Tail → Tail
  | [] => []
  | (g,c) :: t => (2*g,bumpOne c t) :: laterTail t

def liftConfig (c : Config) : Config :=
  ⟨liftLeft c.left, 2*c.first+1, liftSecond c.second c.tail, frontTail c.tail⟩

theorem bumpOne_pos (c : Nat) (t : Tail) (h : 0 < c) : 0 < bumpOne c t := by
  unfold bumpOne
  split <;> omega

theorem liftSecond_pos (b : Nat) (t : Tail) : 0 < liftSecond b t := by
  unfold liftSecond
  split <;> omega

theorem gapOK_later (t : Tail) : gapOK (laterTail t) := by
  cases t with
  | nil => trivial
  | cons p t => rcases p with ⟨g,c⟩; simp [gapOK, laterTail]

theorem gapOK_shrink_later (t : Tail) (h : gapOK t) :
    gapOK (shrink (laterTail t)) := by
  cases t with
  | nil => trivial
  | cons p t =>
      rcases p with ⟨g,c⟩
      simp [gapOK, shrink, laterTail] at h ⊢
      omega

theorem gapOK_shrink2_later (t : Tail) (h : gapOK t) :
    gapOK (shrink (shrink (laterTail t))) := by
  cases t with
  | nil => trivial
  | cons p t =>
      rcases p with ⟨g,c⟩
      simp [gapOK, shrink, laterTail] at h ⊢
      omega

theorem gapOK_front (t : Tail) (h : gapOK t) : gapOK (frontTail t) := by
  cases t with
  | nil => trivial
  | cons p t =>
      rcases p with ⟨g,c⟩
      simp [gapOK, frontTail] at h ⊢
      omega

theorem shrink3_later (t : Tail) (h : gapOK t) :
    shrink (shrink (shrink (laterTail t))) = frontTail (shrink t) := by
  cases t with
  | nil => rfl
  | cons p t =>
      rcases p with ⟨g,c⟩
      simp [gapOK, shrink, laterTail, frontTail] at h ⊢
      omega

theorem shrink_front (t : Tail) (h : gapOK t) :
    shrink (frontTail t) = laterTail (shrink t) := by
  cases t with
  | nil => rfl
  | cons p t =>
      rcases p with ⟨g,c⟩
      simp [gapOK, shrink, laterTail, frontTail] at h ⊢
      omega

theorem liftSecond_shrink (c : Nat) (t : Tail) :
    liftSecond (c+5) (shrink t) = bumpOne c t + 13 := by
  cases t with
  | nil => simp [liftSecond, bumpOne, shrink]; omega
  | cons p t => rcases p with ⟨g,n⟩; simp [liftSecond, bumpOne, shrink]; omega

theorem bumpOne_shrink (b : Nat) (t : Tail) :
    bumpOne (b+3) (shrink t) = liftSecond b t + 3 := by
  cases t with
  | nil => simp [liftSecond, bumpOne, shrink]; omega
  | cons p t => rcases p with ⟨g,n⟩; simp [liftSecond, bumpOne, shrink]; omega

/-- Exact numeric/run-annotation semantics of the three source triads. -/
inductive Step : Action → Config → Config → Prop where
  | normal (r x c : Nat) (l : Left) (t : Tail)
      (hx : 0 < x) (hc : 0 < c) (hg : gapOK t) :
      Step (.normal r) ⟨l,x,normalB r,(0,c)::t⟩
        ⟨.hits (frame r) :: .ones (x+1) :: l,1,c+5,shrink t⟩
  | b (x b : Nat) (w : List Bool) (l : Left) (t : Tail)
      (hx : 0 < x) (hb : 0 < b) (hg : gapOK t) :
      Step .b ⟨.hits (true::w)::l,x,b,t⟩
        ⟨addHits w l,1,5,(x-1,b+3)::shrink t⟩
  | carry (x c d : Nat) (l out : Left) (t : Tail)
      (hx : 0 < x) (hc : 0 < c) (hg : gapOK t)
      (hl : CarryLeft l d out) :
      Step .carry ⟨l,x,5,(0,c)::t⟩
        ⟨out,x+d+2,c+5,shrink t⟩

inductive Trace : List Action → Config → Config → Prop where
  | nil (s : Config) : Trace [] s s
  | cons {a : Action} {w : List Action} {s t u : Config} :
      Step a s t → Trace w t u → Trace (a::w) s u

theorem Trace.append {v w : List Action} {s t u : Config}
    (h : Trace v s t) (g : Trace w t u) : Trace (v++w) s u := by
  induction h with
  | nil => exact g
  | cons hstep htrace ih => exact .cons hstep (ih g)

/-- The common high-level ABA block, for either a low normal action or a
    low carry. The only distinction is which one-blocks the final carry
    traverses, encoded by `hl`. -/
theorem highA (r x c d : Nat) (w : List Bool) (l out : Left) (t : Tail)
    (hc : 0 < c) (hg : gapOK t)
    (hf : frame r = true :: w)
    (hl : CarryLeft (addHits w (.ones (2*x+1+1) :: l)) d out) :
    Trace [.normal r,.b,.carry]
      ⟨l,2*x+1,normalB r,(0,bumpOne c t)::laterTail t⟩
      ⟨out,1+d+2,bumpOne c t+8+5,shrink (shrink (shrink (laterTail t)))⟩ := by
  have hpos := bumpOne_pos c t hc
  have hN := Step.normal r (2*x+1) (bumpOne c t) l (laterTail t)
    (by omega) hpos (gapOK_later t)
  have hB := Step.b 1 (bumpOne c t+5) w (.ones (2*x+1+1)::l)
    (shrink (laterTail t)) (by decide) (by omega) (gapOK_shrink_later t hg)
  have hC := Step.carry 1 (bumpOne c t+8) d
    (addHits w (.ones (2*x+1+1)::l)) out (shrink (shrink (laterTail t)))
    (by decide) (by omega) (gapOK_shrink2_later t hg) hl
  rw [hf] at hN
  exact Trace.cons hN (Trace.cons (by simpa [Nat.add_assoc] using hB) (Trace.cons hC (Trace.nil _)))

/-- A low B corresponds to high BBA; all fifteen high left cells are
    consumed by refining the one low B hit. -/
theorem highB (x b : Nat) (w : List Bool) (l : Left) (t : Tail)
    (hx : 0 < x) (hg : gapOK t) :
    Trace [.b,.b,.carry]
      ⟨.hits (true::true::false::w)::l,2*x+1,liftSecond b t,frontTail t⟩
      ⟨addHits w l,3,13,(2*x-2,liftSecond b t+3)::shrink (frontTail t)⟩ := by
  have h1 := Step.b (2*x+1) (liftSecond b t) (true::false::w) l
    (frontTail t) (by omega) (liftSecond_pos b t) (gapOK_front t hg)
  have h2 := Step.b 1 5 (false::w) l
    ((2*x,liftSecond b t+3)::shrink (frontTail t)) (by decide) (by decide)
    (by simp [gapOK]; omega)
  have h3 := Step.carry 1 8 0 (.hits (false::w)::l) (addHits w l)
    ((2*x-1,liftSecond b t+3)::shrink (frontTail t)) (by decide) (by decide)
    (by simp [gapOK]; omega) (CarryLeft.hit w l)
  have he : 2*x+1-1 = 2*x := by omega
  rw [he] at h1
  have he2 : 2*x-1-1 = 2*x-2 := by omega
  simp only [shrink, he2] at h3
  exact Trace.cons h1 (Trace.cons h2 (Trace.cons h3 (Trace.nil _)))

/-- Each low annotated source triad lifts to its exact three-letter action
    block. This is the missing all-level local synchronization theorem. -/
theorem lift_step {a : Action} {s t : Config} (h : Step a s t) :
    Trace (liftLetter a) (liftConfig s) (liftConfig t) := by
  cases h with
  | normal r x c l t hx hc hg =>
      have hh := highA (r+1) x c 0 (false::refine (frame r))
        (liftLeft l) (.hits (refine (frame r)) :: .ones (2*(x+1)) :: liftLeft l) t hc hg
        (by rw [frame_succ_refine]; rfl)
        (by
          have hn := refine_nonempty (frame_nonempty r)
          cases he : refine (frame r) with
          | nil => contradiction
          | cons f fs =>
              simpa [addHits, he, Nat.mul_add, Nat.add_assoc] using
                CarryLeft.hit (f::fs) (.ones (2*x+1+1)::liftLeft l))
      have hcost : normalB (r+1) = liftSecond (normalB r) ((0,c)::t) := by
        simp [liftSecond, normalB_succ]
      rw [hcost] at hh
      rw [show bumpOne c t+8+5 = bumpOne c t+13 by omega, ← liftSecond_shrink c t] at hh
      simpa [liftLetter, liftConfig, liftLeft, liftSecond, frontTail,
        liftSecond_shrink, shrink3_later t hg, Nat.add_assoc] using hh
  | b x b w l t hx hb hg =>
      have hh := highB x b (refine w) (liftLeft l) t hx hg
      have he : 2*x-2 = 2*(x-1) := by omega
      rw [he, shrink_front t hg] at hh
      simpa [liftLetter, liftConfig, liftLeft, refine_cons, refineLetter,
        lift_addHits, liftSecond, frontTail, bumpOne_shrink] using hh
  | carry x c d l out t hx hc hg hl =>
      have hl2 := CarryLeft.lift hl
      have hcarry := CarryLeft.ones (2*x+1+1) hl2
      have hh := highA 0 x c (2*x+1+1+2*d) [] (liftLeft l) (liftLeft out)
        t hc hg (by decide) (by simpa [addHits] using hcarry)
      have he : 1+(2*x+1+1+2*d)+2 = 2*(x+d+2)+1 := by omega
      rw [he] at hh
      rw [show bumpOne c t+8+5 = bumpOne c t+13 by omega, ← liftSecond_shrink c t] at hh
      simpa [liftLetter, liftConfig, liftSecond, frontTail, normalB_zero,
        liftSecond_shrink, shrink3_later t hg, Nat.add_assoc] using hh

theorem lift_trace {w : List Action} {s t : Config} (h : Trace w s t) :
    Trace (lift w) (liftConfig s) (liftConfig t) := by
  induction h with
  | nil => exact .nil _
  | cons hstep htrace ih =>
      rw [lift_cons]
      exact (lift_step hstep).append ih

/-- The initial annotated configuration has precisely the root's remaining
    hit schedule. The terminal left tape is blank (no finite run blocks). -/
def start (k : Nat) : Config :=
  ⟨addHits (rootHits k) [],2^(k+1)-1,2^(k+3)-3,[(0,2^(k+3)-1)]⟩

def finish (k : Nat) : Config :=
  ⟨[],2^(k+2)-1,2^(k+4)-3,[(0,2^(k+4)-1)]⟩

theorem lift_start (k : Nat) : liftConfig (start k) = start (k+1) := by
  have h1 : 2 ≤ 2^(k+1) := by
    have h : 2^1 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using h
  have h3 : 8 ≤ 2^(k+3) := by
    have h : 2^3 ≤ 2^(k+3) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using h
  simp [liftConfig, start, lift_addHits, liftLeft, rootHits, liftSecond,
    frontTail, bumpOne, laterTail, Nat.pow_succ] at *
  constructor <;> omega

theorem lift_finish (k : Nat) : liftConfig (finish k) = finish (k+1) := by
  have h2 : 4 ≤ 2^(k+2) := by
    have h : 2^2 ≤ 2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using h
  have h4 : 16 ≤ 2^(k+4) := by
    have h : 2^4 ≤ 2^(k+4) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using h
  simp [liftConfig, finish, liftLeft, liftSecond, frontTail, bumpOne,
    laterTail, Nat.pow_succ] at *
  constructor <;> omega

theorem base_trace : Trace (actionEpoch 0) (start 0) (finish 0) := by
  have h1 := Step.carry 1 7 0 (.hits [false,true,true,false]::[])
    [.hits [true,true,false]] [] (by decide) (by decide) (by trivial)
    (CarryLeft.hit [true,true,false] [])
  have h2 := Step.b 3 12 [true,false] [] [] (by decide) (by decide) (by trivial)
  have h3 := Step.b 1 5 [false] [] [(2,15)] (by decide) (by decide) (by simp [gapOK])
  have h4 := Step.carry 1 8 0 [.hits [false]] [] [(1,15)]
    (by decide) (by decide) (by simp [gapOK]) (CarryLeft.hit [] [])
  exact Trace.cons h1 (Trace.cons h2 (Trace.cons h3 (Trace.cons h4 (Trace.nil _))))

/-- Exact total macro execution of every dyadic epoch, with all guards and
    all left/right run updates justified by induction. No simulation cutoff. -/
theorem epoch_trace (k : Nat) : Trace (actionEpoch k) (start k) (finish k) := by
  induction k with
  | zero => exact base_trace
  | succ k ih =>
      have h := lift_trace ih
      rw [lift_start, lift_finish] at h
      exact h

#print axioms lift_step
#print axioms epoch_trace
end BB6.Agent11Raw56.LE17557Synchronization
