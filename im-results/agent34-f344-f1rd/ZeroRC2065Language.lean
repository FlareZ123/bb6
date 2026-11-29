import ZeroRC2065Data
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent34F344F1.ZeroRC2065
abbrev Word := List Pair

def adv (c : Ctx) (x : Pair) : Ctx := c.tail ++ [x]
def advance (c : Ctx) (w : Word) : Ctx := w.foldl adv c
def allowed (c : Ctx) (x : Pair) : Bool := grams.contains (c,x)
def accept (c : Ctx) : Word → Bool
  | [] => true
  | x::xs => allowed c x && accept (adv c x) xs

def finish : Option Nat → Word
  | none => []
  | some p => [(p,6)]

def emit (p : Option Nat) (x : Pair) : Option (Word × Option Nat) :=
  match p with
  | none => some ([x],none)
  | some n =>
    if x.1 ≤ 2 then some ([(n,3)],some (x.1+x.2-3))
    else if x.1 = 3 then none
    else if x.1 = 4 then some ([(n,6+x.2)],none)
    else some ([(n,6),(x.1-4,x.2)],none)

def trans (p : Option Nat) : Word → Option Word
  | [] => some (finish p)
  | x::xs => do
    let (ys,p') ← emit p x
    let zs ← trans p' xs
    pure (ys++zs)

def checkEdge (s : Product) (x : Pair) : Bool :=
  if x = stop then accept s.o (finish s.pending ++ [stop])
  else match emit s.pending x with
  | none => false
  | some (ys,p') => accept s.o ys && cert.contains ⟨adv s.i x,advance s.o ys,p'⟩

def checkState (s : Product) : Bool :=
  grams.all (fun g => if g.1 = s.i then checkEdge s g.2 else true)

theorem cert_ok : cert.all checkState = true := by decide +kernel

theorem seed_state : (⟨beginCtx,beginCtx,some 2⟩ : Product) ∈ cert := by decide +kernel

theorem seed_word : accept beginCtx ([(8,6)] ++ [stop]) = true := by decide +kernel

def Good (w : Word) : Prop := ∀ x ∈ w, 0 < x.1 ∧ 3 ≤ x.2

def PendingGood (p : Option Nat) : Prop := ∀ n, p = some n → 0 < n

theorem accept_append (c : Ctx) (u v : Word) :
    accept c (u++v) = (accept c u && accept (advance c u) v) := by
  induction u generalizing c with
  | nil => simp [accept,advance]
  | cons x xs ih => simp [accept,advance,List.foldl_cons,ih, Bool.and_assoc]

theorem edge_ok {s : Product} {x : Pair} (hs : s ∈ cert) (h : allowed s.i x = true) :
    checkEdge s x = true := by
  have hg : (s.i,x) ∈ grams := List.contains_iff_mem.mp h
  have H := List.all_eq_true.mp cert_ok s hs
  unfold checkState at H
  have hh := List.all_eq_true.mp H (s.i,x) hg
  simpa using hh

theorem good_cons {x : Pair} {xs : Word} (h : Good (x::xs)) :
    (0 < x.1 ∧ 3 ≤ x.2) ∧ Good xs := by
  constructor
  · exact h x (by simp)
  · intro y hy
    exact h y (by simp [hy])

theorem good_append {u v : Word} (hu : Good u) (hv : Good v) : Good (u++v) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hu x h
  · exact hv x h

theorem finish_good {p : Option Nat} (hp : PendingGood p) : Good (finish p) := by
  cases p with
  | none => simp [finish,Good]
  | some n =>
    have hn := hp n rfl
    simp [finish,Good,hn]

theorem emit_good {p : Option Nat} {x : Pair} {ys : Word} {p' : Option Nat}
    (hp : PendingGood p) (hx : 0 < x.1 ∧ 3 ≤ x.2)
    (he : emit p x = some (ys,p')) : Good ys ∧ PendingGood p' := by
  rcases x with ⟨r,a⟩
  change 0<r ∧ 3≤a at hx
  cases p with
  | none =>
    simp [emit] at he
    obtain ⟨rfl,rfl⟩ := he
    simp [Good,PendingGood,hx]
  | some n =>
    have hn := hp n rfl
    by_cases h : r ≤ 2
    · simp [emit,h] at he
      obtain ⟨rfl,rfl⟩ := he
      constructor
      · simp [Good,hn]
      · intro m hm
        simp at hm
        omega
    · by_cases h3 : r = 3
      · simp [emit,h,h3] at he
      · by_cases h4 : r = 4
        · simp [emit,h,h3,h4] at he
          obtain ⟨rfl,rfl⟩ := he
          simp [Good,PendingGood,hn] <;> omega
        · simp [emit,h,h3,h4] at he
          obtain ⟨rfl,rfl⟩ := he
          constructor
          · intro x hx'
            simp at hx'
            rcases hx' with rfl | rfl <;> simp <;> omega
          · simp [PendingGood]

theorem closed_from (s : Product) (hs : s ∈ cert) (hp : PendingGood s.pending)
    (w : Word) (hw : Good w) (ha : accept s.i (w++[stop]) = true) :
    ∃ w', trans s.pending w = some w' ∧ Good w' ∧ accept s.o (w'++[stop]) = true := by
  induction w generalizing s with
  | nil =>
    have hh : allowed s.i stop = true := by simpa [accept] using ha
    have he := edge_ok hs hh
    simp [checkEdge] at he
    exact ⟨finish s.pending,rfl,finish_good hp,he⟩
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := good_cons hw
    have hn : x ≠ stop := by
      intro h
      rw [h] at hx
      simp [stop] at hx
    simp only [List.cons_append,accept,Bool.and_eq_true] at ha
    have he := edge_ok hs ha.1
    unfold checkEdge at he
    rw [if_neg hn] at he
    cases hm : emit s.pending x with
    | none => simp [hm] at he
    | some z =>
      rcases z with ⟨ys,p'⟩
      simp only [hm,Bool.and_eq_true] at he
      obtain ⟨hy,hp'⟩ := emit_good hp hx hm
      let t : Product := ⟨adv s.i x,advance s.o ys,p'⟩
      have ht : t ∈ cert := List.contains_iff_mem.mp he.2
      obtain ⟨zs,htr,hz,haz⟩ := ih t ht hp' hxs ha.2
      refine ⟨ys++zs,?_,good_append hy hz,?_⟩
      · simp [trans,hm,show trans p' xs = some zs from htr]
      · rw [List.append_assoc,accept_append,he.1]
        exact haz

def Admitted (w : Word) : Prop := Good w ∧ accept beginCtx (w++[stop]) = true

theorem seed_admitted : Admitted [(8,6)] := ⟨by simp [Good],seed_word⟩

theorem root_closed (w : Word) (h : Admitted w) :
    ∃ w', trans (some 2) w = some w' ∧ Admitted w' := by
  obtain ⟨w',hr,hg,ha⟩ := closed_from ⟨beginCtx,beginCtx,some 2⟩ seed_state
    (by simp [PendingGood]) w h.1 h.2
  exact ⟨w',hr,hg,ha⟩

#print axioms cert_ok
#print axioms root_closed

end BB6.Agent34F344F1.ZeroRC2065
