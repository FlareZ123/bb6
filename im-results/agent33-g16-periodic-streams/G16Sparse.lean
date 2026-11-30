import G16Streams

namespace G16

/-- A sparse finite signal word. Each event is preceded by a gap of absent
    signals, and tail is the final gap. The dense denotation is used only in
    proofs: no enormous idle list is built by the sparse evaluator. -/
structure SparseWord where
  events : List (Nat × Signal)
  tail : Nat
  deriving Repr, DecidableEq

def denseEvents : List (Nat × Signal) → List (Option Signal)
  | [] => []
  | (g,s)::es => List.replicate g none ++ some s :: denseEvents es

def SparseWord.dense (w : SparseWord) : List (Option Signal) :=
  denseEvents w.events ++ List.replicate w.tail none

def SparseWord.idle (n : Nat) : SparseWord := ⟨[],n⟩

def SparseWord.preIdle (n : Nat) (w : SparseWord) : SparseWord :=
  match w.events with
  | [] => ⟨[],n+w.tail⟩
  | (g,s)::es => ⟨(n+g,s)::es,w.tail⟩

def SparseWord.preEvent (g : Nat) (s : Signal) (w : SparseWord) : SparseWord :=
  ⟨(g,s)::w.events,w.tail⟩

theorem SparseWord.dense_idle (n : Nat) : (SparseWord.idle n).dense = List.replicate n none := by
  simp [SparseWord.idle,SparseWord.dense,denseEvents]

theorem SparseWord.dense_preIdle (n : Nat) (w : SparseWord) :
    (w.preIdle n).dense = List.replicate n none ++ w.dense := by
  cases w with
  | mk es tail =>
    cases es with
    | nil => simp [SparseWord.preIdle,SparseWord.dense,denseEvents,← List.replicate_append_replicate]
    | cons e es =>
      cases e
      simp [SparseWord.preIdle,SparseWord.dense,denseEvents,← List.replicate_append_replicate,List.append_assoc]

theorem SparseWord.dense_preEvent (g : Nat) (s : Signal) (w : SparseWord) :
    (w.preEvent g s).dense = List.replicate g none ++ some s :: w.dense := by
  simp [SparseWord.preEvent,SparseWord.dense,denseEvents,List.append_assoc]

def SparseWord.append (a b : SparseWord) : SparseWord :=
  let c := b.preIdle a.tail
  ⟨a.events++c.events,c.tail⟩

theorem denseEvents_append (a b : List (Nat × Signal)) :
    denseEvents (a++b) = denseEvents a ++ denseEvents b := by
  induction a with
  | nil => rfl
  | cons e a ih => cases e; simp [denseEvents,ih,List.append_assoc]

theorem SparseWord.dense_append (a b : SparseWord) : (a.append b).dense = a.dense ++ b.dense := by
  simp only [SparseWord.append,SparseWord.dense,denseEvents_append,List.append_assoc]
  have h := SparseWord.dense_preIdle a.tail b
  simp only [SparseWord.dense] at h
  rw [h]

def SparseWord.length (w : SparseWord) : Nat :=
  (w.events.map (fun e => e.1+1)).sum + w.tail

theorem denseEvents_length (es : List (Nat × Signal)) :
    (denseEvents es).length = (es.map (fun e => e.1+1)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e; simp [denseEvents,ih]; omega

theorem SparseWord.dense_length (w : SparseWord) : w.dense.length = w.length := by
  simp [SparseWord.dense,SparseWord.length,denseEvents_length]

theorem block_idle (x n : Nat) : block x (List.replicate n none) = (x,List.replicate n none) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,block,trans,ih]

def evalEvents (x : Nat) (tail : Nat) : List (Nat × Signal) → Nat × SparseWord
  | [] => (x,SparseWord.idle tail)
  | (g,s)::es =>
    let (y,o) := trans x (some s)
    let (z,w) := evalEvents y tail es
    (z,match o with
      | none => w.preIdle (g+1)
      | some a => w.preEvent g a)

def SparseWord.eval (w : SparseWord) (x : Nat) : Nat × SparseWord := evalEvents x w.tail w.events

theorem evalEvents_sound (x tail : Nat) (es : List (Nat × Signal)) :
    block x (SparseWord.mk es tail).dense =
      ((evalEvents x tail es).1,(evalEvents x tail es).2.dense) := by
  induction es generalizing x with
  | nil => simp [SparseWord.dense,denseEvents,evalEvents,block_idle,SparseWord.idle]
  | cons e es ih =>
    obtain ⟨g,s⟩ := e
    have h := ih (trans x (some s)).1
    cases ht : trans x (some s) with
    | mk y o =>
      rw [ht] at h
      cases ho : evalEvents y tail es with
      | mk z w =>
        rw [ho] at h
        cases o with
        | none =>
          rw [show (SparseWord.mk ((g,s)::es) tail).dense = _ from SparseWord.dense_preEvent g s ⟨es,tail⟩]
          simp [block_append,block_idle,block,ht,h,evalEvents,ho,SparseWord.dense_preIdle,← List.replicate_append_replicate,List.append_assoc]
        | some a =>
          rw [show (SparseWord.mk ((g,s)::es) tail).dense = _ from SparseWord.dense_preEvent g s ⟨es,tail⟩]
          simp [block_append,block_idle,block,ht,h,evalEvents,ho,SparseWord.dense_preEvent]

theorem SparseWord.eval_sound (w : SparseWord) (x : Nat) :
    block x w.dense = ((w.eval x).1,(w.eval x).2.dense) := by
  exact evalEvents_sound x w.tail w.events

/-- A verified sparse periodic block may be replayed at any repetition count
    without dense expansion. The theorem applies to arbitrary big Nat gaps. -/
theorem SparseWord.periodic (w : SparseWord) (x : Nat) (o : SparseWord)
    (h : w.eval x = (x,o)) (n : Nat) :
    block x (repeatWord w.dense n) = (x,repeatWord o.dense n) := by
  have hs := w.eval_sound x
  rw [h] at hs
  exact block_periodic x w.dense o.dense hs n

/-- Split a word at physical position k (clamped to its length). -/
def splitEvents (k tail : Nat) : List (Nat × Signal) → SparseWord × SparseWord
  | [] => (SparseWord.idle (min k tail),SparseWord.idle (tail-k))
  | (g,s)::es =>
    if k ≤ g then (SparseWord.idle k,⟨(g-k,s)::es,tail⟩)
    else
      let (a,b) := splitEvents (k-g-1) tail es
      (a.preEvent g s,b)

def SparseWord.split (w : SparseWord) (k : Nat) : SparseWord × SparseWord :=
  splitEvents k w.tail w.events

/-- The split concatenates back to the original dense word. -/
theorem splitEvents_concat (k tail : Nat) (es : List (Nat × Signal)) :
    (splitEvents k tail es).1.dense ++ (splitEvents k tail es).2.dense =
      (SparseWord.mk es tail).dense := by
  induction es generalizing k with
  | nil =>
    simp [splitEvents,SparseWord.idle,SparseWord.dense,denseEvents]
    congr 1; omega
  | cons e es ih =>
    obtain ⟨g,s⟩ := e
    by_cases hk : k ≤ g
    · simp [splitEvents,hk,SparseWord.idle,SparseWord.dense,denseEvents,← List.append_assoc]
    · simp only [splitEvents,ite_eq_right hk]
      change ((splitEvents (k-g-1) tail es).1.preEvent g s).dense ++ _ = _
      rw [SparseWord.dense_preEvent]
      simp only [List.append_assoc,List.cons_append]
      rw [ih (k-g-1)]
      simp [SparseWord.dense,denseEvents,List.append_assoc]

theorem splitEvents_length (k tail : Nat) (es : List (Nat × Signal)) :
    (splitEvents k tail es).1.dense.length = min k (SparseWord.mk es tail).dense.length := by
  induction es generalizing k with
  | nil => simp [splitEvents,SparseWord.idle,SparseWord.dense,denseEvents]
  | cons e es ih =>
    obtain ⟨g,s⟩ := e
    by_cases hk : k ≤ g
    · simp [splitEvents,hk,SparseWord.idle,SparseWord.dense,denseEvents]
      omega
    · simp only [splitEvents,ite_eq_right hk]
      change ((splitEvents (k-g-1) tail es).1.preEvent g s).dense.length = _
      rw [SparseWord.dense_preEvent]
      simp only [List.length_append,List.length_replicate,List.length_cons,ih]
      simp [SparseWord.dense,denseEvents]
      omega

theorem SparseWord.split_sound (w : SparseWord) (k : Nat) :
    (w.split k).1.dense = w.dense.take k ∧ (w.split k).2.dense = w.dense.drop k := by
  have hc := splitEvents_concat k w.tail w.events
  have hl := splitEvents_length k w.tail w.events
  change (w.split k).1.dense ++ (w.split k).2.dense = w.dense at hc
  change (w.split k).1.dense.length = min k w.dense.length at hl
  constructor
  · have h := congrArg (List.take ((w.split k).1.dense.length)) hc
    rw [List.take_eq_take_min]
    simpa [List.take_left,hl] using h
  · have h := congrArg (List.drop ((w.split k).1.dense.length)) hc
    rw [List.drop_eq_drop_min]
    simpa [List.drop_left,hl] using h

end G16
