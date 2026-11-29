import Std
namespace G16Bridge

-- Literal Lean port of upstream Spec.v (Nat.sub has the same truncation).
def top : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, p => if p % 2 = 0 then (p/2+1) :: top fuel (p/2-1)
                 else [(p+1)/2+3, (p+1)/2]

def specCarry : Nat → List Nat → List Nat × Option Nat
  | _, [] => ([], none)
  | r, a::t =>
    if r % 2 = 0 then
      match t with
      | [] => ((r/2+2)::top (a+r/2) (a+r/2), some (a+r/2))
      | _::_ => let (l,p) := specCarry (a+r/2-2) t; ((r/2+2)::l,p)
    else ([(r+9)/2, a+(r+3)/2]++t,none)

def specStep : List Nat → List Nat × Option Nat
  | [] => ([], none)
  | x::t => specCarry (x+2) t

inductive Event where
  | active (c : Nat)
  | bump (b : Nat)
  deriving DecidableEq, Repr

def drive : List Nat → Event → List Nat × Option Nat
  | [], _ => ([], none)
  | a::t, .bump b => ((a+b)::t, none)
  | [a], .active c => (top (a+c+2) (a+c+2), some (a+c+2))
  | a::b::t, .active c =>
    let r := a+c
    if r%2=0 then
      let (l,p) := drive (b::t) (.active (r/2-2))
      ((r/2+2)::l,p)
    else ([(r+9)/2,b+(r+3)/2]++t,none)

-- Every non-final cell has value at least three.
def good : List Nat → Prop
  | [] => True
  | [_] => True
  | a::b::t => 3 ≤ a ∧ good (b::t)

def prepend (v : Nat) (p : List Nat × Option Nat) : List Nat × Option Nat :=
  (v::p.1,p.2)

theorem drive_carry (r a : Nat) (t : List Nat) (h : 3 ≤ r) (hg : good (a::t)) :
    (if r%2=0 then prepend (r/2+2) (drive (a::t) (.active (r/2-2)))
               else prepend ((r+9)/2) (drive (a::t) (.bump ((r+3)/2)))) = specCarry r (a::t) := by
  induction t generalizing r a with
  | nil =>
    by_cases he : r%2=0
    · have heq : a+(r/2-2)+2 = a+r/2 := by omega
      simp [he,drive,specCarry,heq,prepend]
    · simp [he,drive,specCarry,prepend]
  | cons b t ih =>
    by_cases he : r%2=0
    · have heq : a+(r/2-2)=a+r/2-2 := by omega
      have ga : 3 ≤ a := hg.1
      have hb : good (b::t) := hg.2
      have hr : 3 ≤ a+r/2-2 := by omega
      have hi := ih (a+r/2-2) b hr hb
      rw [if_pos he]
      change prepend (r/2+2) (drive (a::b::t) (.active (r/2-2))) = _
      have eqdrive : drive (a::b::t) (.active (r/2-2)) = specCarry (a+r/2-2) (b::t) := by
        rw [drive,heq]
        by_cases h' : (a+r/2-2)%2=0
        · simpa [h',prepend] using hi
        · simpa [h',prepend,drive] using hi
      rw [eqdrive]
      simp only [specCarry,he,ite_true,prepend]
    · simp [he,drive,specCarry,prepend]

theorem drive_step (a b : Nat) (t : List Nat) (hg : good (a::b::t)) :
    drive (a::b::t) (.active 2) = specStep (a::b::t) := by
  have ha : 3 ≤ a := hg.1
  have hi := drive_carry (a+2) b t (by omega) hg.2
  rw [drive,specStep]
  by_cases he : (a+2)%2=0
  · simpa [he,prepend] using hi
  · simpa [he,prepend,drive] using hi

def noPower (p : Nat) : Prop := ¬ ∃ k : Nat, p+2 = 2^k

theorem noPower_even {p : Nat} (he : p%2=0) (hn : noPower p) :
    noPower (p/2-1) := by
  have hmin : 4 ≤ p := by
    by_cases h : 4 ≤ p
    · exact h
    · have hp : p = 0 ∨ p = 2 := by omega
      rcases hp with h0 | h2
      · exact False.elim (hn ⟨1, by simp [h0]⟩)
      · exact False.elim (hn ⟨2, by simp [h2]⟩)
  intro h
  obtain ⟨k,hk⟩ := h
  apply hn
  refine ⟨k+1,?_⟩
  rw [Nat.pow_succ]
  omega

theorem top_good (fuel p : Nat) (hf : p ≤ fuel) (hp : 1 ≤ p) (hn : noPower p) :
    good (top fuel p) ∧ 2 ≤ (top fuel p).length := by
  induction fuel generalizing p with
  | zero => omega
  | succ f ih =>
    rw [top]
    by_cases he : p%2=0
    · rw [if_pos he]
      have hmin : 4 ≤ p := by
        by_cases h : 4 ≤ p
        · exact h
        · have h2 : p=2 := by omega
          exact False.elim (hn ⟨2, by simp [h2]⟩)
      have hrec := ih (p/2-1) (by omega) (by omega) (noPower_even he hn)
      cases ht : top f (p/2-1) with
      | nil => simp [ht] at hrec
      | cons a t =>
        rw [ht] at hrec
        constructor
        · exact ⟨by omega,hrec.1⟩
        · simp
    · rw [if_neg he]
      constructor
      · exact ⟨by omega, trivial⟩
      · simp

def safe (p : Option Nat) : Prop := match p with
  | none => True
  | some x => noPower x

theorem good_bump (a b : Nat) (t : List Nat) (h : good (a::t)) :
    good ((a+b)::t) := by
  cases t with
  | nil => trivial
  | cons x xs => exact ⟨by have ha := h.1; omega,h.2⟩

theorem drive_safe (a : Nat) (t : List Nat) (c : Nat) (hg : good (a::t))
    (hs : safe (drive (a::t) (.active c)).2) :
    good (drive (a::t) (.active c)).1 ∧
      (a::t).length ≤ (drive (a::t) (.active c)).1.length := by
  induction t generalizing a c with
  | nil =>
    have hp : 1 ≤ a+c+2 := by omega
    have hn : noPower (a+c+2) := hs
    have h := top_good (a+c+2) (a+c+2) (Nat.le_refl _) hp hn
    exact ⟨h.1, Nat.le_trans (by simp) h.2⟩
  | cons b t ih =>
    have ha : 3 ≤ a := hg.1
    have hb : good (b::t) := hg.2
    by_cases he : (a+c)%2=0
    · simp only [drive,he,ite_true] at hs ⊢
      have h := ih b ((a+c)/2-2) hb hs
      cases hr : drive (b::t) (.active ((a+c)/2-2)) with
      | mk l p =>
        rw [hr] at h
        simp only [Prod.fst,List.length_cons] at h ⊢
        cases l with
        | nil => simp at h
        | cons v vs =>
          constructor
          · exact ⟨by omega,h.1⟩
          · omega
    · simp only [drive,he,ite_false,List.cons_append,List.nil_append,List.length_cons]
      exact ⟨⟨by omega,good_bump b ((a+c+3)/2) t hb⟩,Nat.le_refl _⟩

#print axioms drive_safe
#print axioms top_good
#print axioms drive_step
end G16Bridge
