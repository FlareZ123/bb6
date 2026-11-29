import F368FrontShape
namespace F368

-- Data for any token word over a and b: a = 1; b = 01.
inductive TokenData : List Bool → Prop where
  | nil : TokenData []
  | a {xs : List Bool} : TokenData xs → TokenData (true::xs)
  | b {xs : List Bool} : TokenData xs → TokenData (false::true::xs)

-- A turn either comes from the blank padding, or from an untouched
-- zero-bit pair and tail of the original data. The carry cannot cause
-- a turn until it has passed its rewritten leading two data bits.
def TurnOrigin (xs : List Bool) (s : ScanResult) : Prop :=
  (s.defect = false ∧ s.back = []) ∨
    ∃ p : List Bool, xs = p ++ false :: s.defect :: s.back

theorem origin_prepend (p xs : List Bool) (s : ScanResult)
    (h : TurnOrigin xs s) : TurnOrigin (p++xs) s := by
  rcases h with h | ⟨q,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨p++q,by rw [h,List.append_assoc]⟩

theorem origin_extend (xs : List Bool) (s : ScanResult) (out : List Bool) (c : Nat) :
    TurnOrigin xs (s.extend out c) ↔ TurnOrigin xs s := Iff.rfl

theorem pairScan_origin (xs : List Bool) : TurnOrigin xs (pairScan xs) ∧
    ∀ y zs, xs = true::y::zs → TurnOrigin zs (pairScan xs) := by
  cases xs with
  | nil => rw [pairScan]; exact ⟨Or.inl ⟨rfl,rfl⟩,by simp⟩
  | cons x xs =>
    cases x with
    | false =>
      cases xs with
      | nil => rw [pairScan]; exact ⟨Or.inl ⟨rfl,rfl⟩,by simp⟩
      | cons y ys => rw [pairScan]; exact ⟨Or.inr ⟨[],rfl⟩,by simp⟩
    | true =>
      cases xs with
      | nil => rw [pairScan]; exact ⟨Or.inl ⟨rfl,rfl⟩,by simp⟩
      | cons y ys =>
        cases ys with
        | nil =>
          cases y <;> rw [pairScan] <;> constructor
          all_goals first | exact Or.inl ⟨rfl,rfl⟩ | intro b zs h; exact Or.inl ⟨rfl,rfl⟩
        | cons z zs =>
          cases y with
          | false =>
            rw [pairScan]
            have h := (pairScan_origin (true::(!z)::zs)).2 (!z) zs rfl
            have h' := origin_prepend [z] zs _ h
            constructor
            · exact origin_prepend [true,false,z] zs _ h
            · intro b v he
              have hv : z::zs = v := by simpa using congrArg (List.drop 2) he
              rw [← hv]
              exact h'
          | true =>
            rw [pairScan]
            have h := (pairScan_origin zs).1
            have h' := origin_prepend [z] zs _ h
            constructor
            · exact origin_prepend [true,true,z] zs _ h
            · intro b v he
              have hv : z::zs = v := by simpa using congrArg (List.drop 2) he
              rw [← hv]
              exact h'
termination_by xs.length

theorem token_tail {x : Bool} {xs : List Bool} (h : TokenData (x::xs)) : TokenData xs := by
  cases h with
  | a h => exact h
  | b h => exact .a h

theorem token_suffix (p xs : List Bool) (h : TokenData (p++xs)) : TokenData xs := by
  induction p with
  | nil => exact h
  | cons x p ih => exact ih (token_tail h)

theorem token_no00 (xs : List Bool) (h : TokenData (false::false::xs)) : False := by
  cases h

/-- For any a/b token word, a zero defect is only blank padding; otherwise
    the defect is the single marker c=1, followed by untouched a/b data. -/
theorem pairScan_token_back (xs : List Bool) (h : TokenData xs) :
    ((pairScan xs).defect = false → (pairScan xs).back = []) ∧
      TokenData (pairScan xs).back := by
  rcases (pairScan_origin xs).1 with ⟨hd,hb⟩ | ⟨p,hp⟩
  · exact ⟨fun _ => hb,by rw [hb]; exact .nil⟩
  · have hs : TokenData (false :: (pairScan xs).defect :: (pairScan xs).back) := by
      apply token_suffix p
      rw [← hp]
      exact h
    constructor
    · intro hz
      rw [hz] at hs
      exact False.elim (token_no00 _ hs)
    · exact token_tail (token_tail hs)

#print axioms pairScan_origin
#print axioms pairScan_token_back
end F368
