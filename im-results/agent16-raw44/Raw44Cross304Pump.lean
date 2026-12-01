import CrossingHistoryCore

/-! Arbitrary-exponent crossing-history blocks, using the original Cell and Chain semantics. -/
namespace BB6Coverage.Agent16.Cross304Pump
open BB6Coverage Agent35.CrossingHistory

/-- Read one visit, consuming a prefix of the right-hand history. -/
def visit (p : PartialMachine) : Nat → Fin 6 → Bool → History → Option (Fin 6 × Bool × History)
  | 0, _, _, _ => none
  | n+1, q, x, rs =>
    match p (q,x) with
    | some (some ⟨y,false,q'⟩) => some (q',y,rs)
    | some (some ⟨y,true,a⟩) =>
      match rs with
      | (a',b)::rest => if a = a' then visit p n b y rest else none
      | [] => none
    | _ => none

theorem visit_valid {p : PartialMachine} {n : Nat} {q b : Fin 6} {x y : Bool}
    {rs rem : History} (h : visit p n q x rs = some (b,y,rem)) :
    ∃ used, rs = used ++ rem ∧ Visit p q x used b y := by
  induction n generalizing q x rs b y rem with
  | zero => simp [visit] at h
  | succ n ih =>
    unfold visit at h
    split at h
    · rename_i z q' hm
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨[],rfl,Visit.leave hm⟩
    · rename_i z a hm
      split at h
      · rename_i a' b' rest
        split at h
        · rename_i ha
          obtain ⟨used,hu,hv⟩ := ih h
          subst a'
          refine ⟨(a,b')::used,?_,Visit.call hm hv⟩
          simp [hu]
        · contradiction
      · contradiction
    · contradiction

/-- Check consecutive visits to a cell, consuming all right crossings. -/
def cell (p : PartialMachine) : History → Bool → History → Option Bool
  | [], x, [] => some x
  | [], _, _::_ => none
  | (a,b)::ls, x, rs =>
    match visit p (rs.length+1) a x rs with
    | some (c,z,rem) => if b = c then cell p ls z rem else none
    | none => none

theorem cell_valid {p : PartialMachine} {l r : History} {x y : Bool}
    (h : cell p l x r = some y) : Cell p l x r y := by
  induction l generalizing r x y with
  | nil =>
    cases r with
    | nil => simp [cell] at h; subst y; exact Cell.idle x
    | cons => simp [cell] at h
  | cons ab ls ih =>
    obtain ⟨a,b⟩ := ab
    simp only [cell] at h
    split at h
    · rename_i c z rem hv
      split at h
      · rename_i he
        obtain ⟨used,hr,hv'⟩ := visit_valid hv
        subst c
        rw [hr]
        exact Cell.more hv' (ih h)
      · contradiction
    · contradiction

theorem cell_append {p : PartialMachine} {l₁ r₁ l₂ r₂ : History} {x y z : Bool}
    (h₁ : Cell p l₁ x r₁ y) (h₂ : Cell p l₂ y r₂ z) :
    Cell p (l₁++l₂) x (r₁++r₂) z := by
  induction h₁ with
  | idle => exact h₂
  | more hv hc ih =>
    simpa only [List.cons_append,List.append_assoc] using Cell.more hv (ih h₂)

/-- A spatial block allows a nonempty right boundary, unlike a closed Chain. -/
inductive Block (p : PartialMachine) : History → Bits → History → Bits → Prop
  | nil (h : History) : Block p h [] h []
  | cons {l r t : History} {x y : Bool} {u v : Bits}
      (hc : Cell p l x r y) (hb : Block p r u t v) :
      Block p l (x::u) t (y::v)

theorem spatial {p : PartialMachine} {l r t : History} {u v w z : Bits}
    (h₁ : Block p l u r v) (h₂ : Block p r w t z) :
    Block p l (u++w) t (v++z) := by
  induction h₁ with
  | nil => exact h₂
  | cons hc hb ih => exact Block.cons hc (ih h₂)

theorem temporal {p : PartialMachine} {l₁ r₁ l₂ r₂ : History} {u v w : Bits}
    (h₁ : Block p l₁ u r₁ v) (h₂ : Block p l₂ v r₂ w) :
    Block p (l₁++l₂) u (r₁++r₂) w := by
  induction h₁ generalizing l₂ r₂ w with
  | nil => cases h₂; exact Block.nil _
  | cons hc hb ih =>
    cases h₂ with
    | cons hc₂ hb₂ => exact Block.cons (cell_append hc hc₂) (ih hb₂)

def pow {α : Type} (h : List α) : Nat → List α
  | 0 => []
  | n+1 => h ++ pow h n

theorem pow_add {α : Type} (h : List α) (n m : Nat) : pow h (n+m) = pow h n ++ pow h m := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [Nat.succ_add,pow,pow,ih,List.append_assoc]

theorem repeatTime {p : PartialMachine} {l r : History} {w : Bits}
    (h : Block p l w r w) (n : Nat) : Block p (pow l n) w (pow r n) w := by
  induction n with
  | zero =>
    simp only [pow]
    clear h
    induction w with
    | nil => exact Block.nil _
    | cons b w ih => exact Block.cons (Cell.idle _) ih
  | succ n ih => exact temporal h ih

theorem close {p : PartialMachine} {l : History} {u v : Bits}
    (h : Block p l u [] v) : Chain p l u v := by
  generalize he : ([] : History) = t at h
  induction h with
  | nil h => rw [←he]; exact Chain.nil
  | cons hc hb ih => exact Chain.cons hc (ih he)

/-- A compact finite block checker. Each row specifies its complete boundary histories. -/
def check (p : PartialMachine) : History → Bits → History → Bits → List History → Bool
  | l, [], r, [], [] => decide (l = r)
  | l, x::u, r, y::v, s::hs => cell p l x s == some y && check p s u r v hs
  | _,_,_,_,_ => false

theorem check_valid {p : PartialMachine} {l r : History} {u v : Bits} {hs : List History}
    (h : check p l u r v hs = true) : Block p l u r v := by
  induction u generalizing l v hs with
  | nil =>
    cases v <;> cases hs <;> simp [check] at h
    subst r
    exact Block.nil _
  | cons x u ih =>
    cases v with
    | nil => simp [check] at h
    | cons y v =>
      cases hs with
      | nil => simp [check] at h
      | cons s hs =>
        simp [check] at h
        exact Block.cons (cell_valid h.1) (ih h.2)

end BB6Coverage.Agent16.Cross304Pump
