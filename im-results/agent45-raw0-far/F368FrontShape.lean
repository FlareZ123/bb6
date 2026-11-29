import F368PairTransducer
namespace F368

-- a = 1 and b = 01 in pair-data notation.
def runData (n : Nat) : List Bool := List.replicate (n+1) true ++ [false,true]

inductive FrontShape : List Bool → Prop where
  | last : FrontShape [true,true]
  | more (n : Nat) (xs : List Bool) : FrontShape xs → FrontShape (runData n ++ xs)

def FrontPlus (xs : List Bool) : Prop :=
  ∃ (n : Nat) (ys : List Bool), FrontShape ys ∧ xs = runData n ++ ys

theorem frontPlus_shape {xs : List Bool} (h : FrontPlus xs) : FrontShape xs := by
  obtain ⟨n,ys,hy,e⟩ := h
  rw [e]
  exact .more n ys hy

theorem frontPlus_prepend {xs : List Bool} (h : FrontPlus xs) : FrontPlus (true::xs) := by
  obtain ⟨n,ys,hy,e⟩ := h
  exact ⟨n+1,ys,hy,by rw [e]; rfl⟩

theorem frontDouble : FrontPlus scanDouble.front :=
  ⟨0,[true,true],.last,rfl⟩

theorem frontSingle : FrontPlus scanSingle.front :=
  frontPlus_prepend frontDouble

/-- Every return front consists of positive a-runs terminated by b, followed
    by exactly two a's.  In particular, a newly inserted 1 marker can only
    appear directly after this last aa, never after an arbitrary a-run. -/
theorem pairScan_front (xs : List Bool) :
    FrontShape (pairScan xs).front ∧
    (xs.head? = some true → FrontPlus (pairScan xs).front) := by
  cases xs with
  | nil => rw [pairScan]; exact ⟨.last,by simp⟩
  | cons x xs =>
    cases x with
    | false =>
      cases xs with
      | nil => rw [pairScan]; exact ⟨.last,by simp⟩
      | cons y ys => rw [pairScan]; exact ⟨.last,by simp⟩
    | true =>
      cases xs with
      | nil => rw [pairScan]; exact ⟨frontPlus_shape frontSingle,fun _ => frontSingle⟩
      | cons y ys =>
        cases ys with
        | nil =>
          cases y with
          | false => rw [pairScan]; exact ⟨frontPlus_shape frontSingle,fun _ => frontSingle⟩
          | true => rw [pairScan]; exact ⟨frontPlus_shape frontDouble,fun _ => frontDouble⟩
        | cons z zs =>
          cases y with
          | false =>
            rw [pairScan]
            have h := (pairScan_front (true::(!z)::zs)).2 rfl
            have hp := frontPlus_prepend h
            exact ⟨frontPlus_shape hp,fun _ => hp⟩
          | true =>
            rw [pairScan]
            have h := (pairScan_front zs).1
            have hp : FrontPlus ((pairScan zs).extend [true,false,true] (if z then 8 else 10)).front :=
              ⟨0,(pairScan zs).front,h,rfl⟩
            exact ⟨frontPlus_shape hp,fun _ => hp⟩
termination_by xs.length

-- A convenient cost bound: a pair round needs at most 14 steps per
-- input data bit, plus a constant for the blank-padding cases.
theorem pairScan_cost (xs : List Bool) : (pairScan xs).ticks ≤ 14*xs.length + 23 := by
  cases xs with
  | nil => rw [pairScan]; decide
  | cons x xs =>
    cases x with
    | false =>
      cases xs with
      | nil => rw [pairScan]; decide
      | cons y ys => rw [pairScan]; simp [Nat.mul_add]
    | true =>
      cases xs with
      | nil => rw [pairScan]; decide
      | cons y ys =>
        cases ys with
        | nil => cases y <;> rw [pairScan] <;> decide
        | cons z zs =>
          cases y with
          | false =>
            rw [pairScan]
            have h := pairScan_cost (true::(!z)::zs)
            simp only [ScanResult.extend,List.length_cons,List.length_nil] at *
            omega
          | true =>
            rw [pairScan]
            have h := pairScan_cost zs
            cases z <;> simp only [ScanResult.extend,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true] <;> omega
termination_by xs.length

#print axioms pairScan_front
#print axioms pairScan_cost
end F368
