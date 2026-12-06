import Lean.Elab.Tactic.Omega

/-! Finite derivations of the exact segment calculus, and an all-time
    liveness proof. The primitive-machine transport is a separate theorem. -/
namespace BB6.Agent30F03Segment

def B (n : Nat) : List Bool := true :: List.replicate (n+1) false
def word (s : String) : List Bool := s.toList.map (· == '1')

inductive Eval : Nat → List Bool → List Bool → Prop
  | base (X : List Bool) : Eval 1 (false::X) (true::false::true::true::X)
  | ten (m j : Nat) (X V : List Bool) (h : Eval 1 X V) :
      Eval m ([true,false] ++ List.replicate j true ++ false::X) (B (m+j) ++ V)
  | eleven (m j : Nat) (X V : List Bool) (h : Eval 1 X V) :
      Eval m ([true,true,true] ++ List.replicate j true ++ false::X) (B (m+j+1) ++ V)
  | nest (m : Nat) (X V W : List Bool) (h : Eval 1 X V) (g : Eval (m+1) V W) :
      Eval m ([true,true,false,false] ++ X) W

inductive Path : Nat → List Bool → Prop
  | zero (X) : Path 0 X
  | succ {n X V} : Eval 1 X V → Path n V → Path (n+1) X

theorem path_down {n X} (h : Path (n+1) X) : Path n X := by
  induction n generalizing X with
  | zero => exact .zero _
  | succ n ih =>
    cases h with
    | succ h1 h2 => exact .succ h1 (ih h2)

theorem prefix100 {n X} (h : Path n X) : Path n (word "100" ++ X) := by
  induction h with
  | zero => exact .zero _
  | succ h1 h2 ih =>
    exact .succ (Eval.ten 1 0 _ _ h1) ih

theorem prefix00 {n X} (h : Path n X) : Path n (word "00" ++ X) := by
  induction h with
  | zero => exact .zero _
  | @succ n X V h1 h2 ih =>
    apply path_down
    apply Path.succ (Eval.base (false::X))
    exact Path.succ (Eval.ten 1 2 _ _ h1) (prefix100 ih)

inductive Strip : List Bool → List Bool → Prop
  | same (X) : Strip X X
  | ten {X Y} : Strip X Y → Strip (word "100" ++ X) Y
  | zero {X Y} : Strip X Y → Strip (word "00" ++ X) Y

theorem strip_path {X Y} (h : Strip X Y) {n} (g : Path n Y) : Path n X := by
  induction h with
  | same => exact g
  | ten _ ih => exact prefix100 (ih g)
  | zero _ ih => exact prefix00 (ih g)

def H (X Y : List Bool) : Prop := ∃ Z, Eval 1 X Z ∧ Strip Z Y

theorem H_path {X Y} (h : H X Y) {n} (g : Path n Y) : Path (n+1) X := by
  obtain ⟨Z,h1,h2⟩ := h
  exact .succ h1 (strip_path h2 g)

theorem H_any {X Y} (h : H X Y) (g : ∀ n, Path n Y) : ∀ n, Path n X := by
  intro n
  exact path_down (H_path h (g n))

theorem cycle0 (X : List Bool) :
    H (word "010000010000" ++ X) (word "101110000010000" ++ X) := by
  exact ⟨_, .base _, .same _⟩

theorem cycle1 (X : List Bool) :
    H (word "101110000010000" ++ X) (word "0101100010000" ++ X) := by
  exact ⟨_, .ten 1 3 _ _ (.base _), .ten (.zero (.same _))⟩

theorem cycle2 (X : List Bool) :
    H (word "0101100010000" ++ X) (word "1011101100010000" ++ X) := by
  exact ⟨_, .base _, .same _⟩

theorem cycle3 (X : List Bool) :
    H (word "1011101100010000" ++ X) (word "01000000101100" ++ X) := by
  exact ⟨_, .ten 1 3 _ _ (.nest 1 _ _ _ (.base _) (.ten 2 3 _ _ (.base _))), .ten (.zero (.same _))⟩

theorem cycle4 (X : List Bool) :
    H (word "01000000101100" ++ X) (word "10111000000101100" ++ X) := by
  exact ⟨_, .base _, .same _⟩

theorem cycle5 (X : List Bool) :
    H (word "10111000000101100" ++ X) (word "010110000101100" ++ X) := by
  exact ⟨_, .ten 1 3 _ _ (.base _), .ten (.zero (.same _))⟩

theorem cycle6 (X : List Bool) :
    H (word "010110000101100" ++ X) (word "101110110000101100" ++ X) := by
  exact ⟨_, .base _, .same _⟩

theorem cycle7 (X : List Bool) :
    H (word "101110110000101100" ++ X) (word "0100000100001011" ++ X) := by
  exact ⟨_, .ten 1 3 _ _ (.nest 1 _ _ _ (.base _) (.ten 2 2 _ _ (.ten 1 2 _ _ (.base _)))), .ten (.zero (.same _))⟩

theorem pump {n : Nat} (X : List Bool) (h : Path n (word "0100000100001011" ++ X)) :
    Path (n+8) (word "010000010000" ++ X) :=
  H_path (cycle0 X) (H_path (cycle1 X) (H_path (cycle2 X)
    (H_path (cycle3 X) (H_path (cycle4 X) (H_path (cycle5 X)
      (H_path (cycle6 X) (H_path (cycle7 X) h)))))))

theorem cycle_live (X : List Bool) (n : Nat) : Path n (word "010000010000" ++ X) := by
  induction n generalizing X with
  | zero => exact .zero _
  | succ n ih =>
    have h : Path n (word "0100000100001011" ++ X) := by
      simpa only [show word "0100000100001011" = word "010000010000" ++ word "1011" by rfl,
        List.append_assoc] using ih (word "1011" ++ X)
    have h' := pump X h
    exact path_down (path_down (path_down (path_down (path_down (path_down (path_down h'))))))

theorem seed0 : H (word "01011000000000000") (word "10111011000000000000") := by
  exact ⟨_, .base _, .same _⟩

theorem seed1 : H (word "10111011000000000000") (word "010000010110000000") := by
  exact ⟨_, .ten 1 3 _ _ (.nest 1 _ _ _ (.base _) (.ten 2 2 _ _ (.base _))), .ten (.zero (.same _))⟩

theorem seed2 : H (word "010000010110000000") (word "101110000010110000000") := by
  exact ⟨_, .base _, .same _⟩

theorem seed3 : H (word "101110000010110000000") (word "0101100010110000000") := by
  exact ⟨_, .ten 1 3 _ _ (.base _), .ten (.zero (.same _))⟩

theorem seed4 : H (word "0101100010110000000") (word "1011101100010110000000") := by
  exact ⟨_, .base _, .same _⟩

theorem seed5 : H (word "1011101100010110000000") (word "01000000100000101100") := by
  exact ⟨_, .ten 1 3 _ _ (.nest 1 _ _ _ (.base _) (.ten 2 3 _ _ (.nest 1 _ _ _ (.base _) (.ten 2 2 _ _ (.base _))))), .ten (.zero (.same _))⟩

theorem seed6 : H (word "01000000100000101100") (word "10111000000100000101100") := by
  exact ⟨_, .base _, .same _⟩

theorem seed7 : H (word "10111000000100000101100") (word "010110000100000101100") := by
  exact ⟨_, .ten 1 3 _ _ (.base _), .ten (.zero (.same _))⟩

theorem seed8 : H (word "010110000100000101100") (word "101110110000100000101100") := by
  exact ⟨_, .base _, .same _⟩

theorem seed9 : H (word "101110110000100000101100") (word "0100000100101100101100") := by
  exact ⟨_, .ten 1 3 _ _ (.nest 1 _ _ _ (.base _) (.ten 2 2 _ _ (.ten 1 0 _ _ (.base _)))), .ten (.zero (.same _))⟩

theorem seed10 : H (word "0100000100101100101100") (word "1011100000100101100101100") := by
  exact ⟨_, .base _, .same _⟩

theorem seed11 : H (word "1011100000100101100101100") (word "01011000100101100101100") := by
  exact ⟨_, .ten 1 3 _ _ (.base _), .ten (.zero (.same _))⟩

theorem seed12 : H (word "01011000100101100101100") (word "10111011000100101100101100") := by
  exact ⟨_, .base _, .same _⟩

theorem seed13 : H (word "10111011000100101100101100") (word "010000001011101100101100") := by
  exact ⟨_, .ten 1 3 _ _ (.nest 1 _ _ _ (.base _) (.ten 2 3 _ _ (.base _))), .ten (.zero (.same _))⟩

theorem seed14 : H (word "010000001011101100101100") (word "101110000001011101100101100") := by
  exact ⟨_, .base _, .same _⟩

theorem seed15 : H (word "101110000001011101100101100") (word "0101100001011101100101100") := by
  exact ⟨_, .ten 1 3 _ _ (.base _), .ten (.zero (.same _))⟩

theorem seed16 : H (word "0101100001011101100101100") (word "1011101100001011101100101100") := by
  exact ⟨_, .base _, .same _⟩

theorem seed17 : H (word "1011101100001011101100101100") (word "01000001000001000101101011") := by
  exact ⟨_, .ten 1 3 _ _ (.nest 1 _ _ _ (.base _) (.ten 2 2 _ _ (.ten 1 3 _ _ (.nest 1 _ _ _ (.ten 1 2 _ _ (.base _)) (.ten 2 0 _ _ (.base _)))))), .ten (.zero (.same _))⟩

theorem seed18 : H (word "01000001000001000101101011") (word "10111000001000001000101101011") := by
  exact ⟨_, .base _, .same _⟩

theorem seed19 : H (word "10111000001000001000101101011") (word "010110001000001000101101011") := by
  exact ⟨_, .ten 1 3 _ _ (.base _), .ten (.zero (.same _))⟩

theorem seed20 : H (word "010110001000001000101101011") (word "101110110001000001000101101011") := by
  exact ⟨_, .base _, .same _⟩

theorem seed21 : H (word "101110110001000001000101101011") (word "0100000010110001000101101011") := by
  exact ⟨_, .ten 1 3 _ _ (.nest 1 _ _ _ (.base _) (.ten 2 3 _ _ (.base _))), .ten (.zero (.same _))⟩

theorem seed22 : H (word "0100000010110001000101101011") (word "1011100000010110001000101101011") := by
  exact ⟨_, .base _, .same _⟩

theorem seed23 : H (word "1011100000010110001000101101011") (word "01011000010110001000101101011") := by
  exact ⟨_, .ten 1 3 _ _ (.base _), .ten (.zero (.same _))⟩

theorem seed24 : H (word "01011000010110001000101101011") (word "10111011000010110001000101101011") := by
  exact ⟨_, .base _, .same _⟩

theorem seed25 : H (word "10111011000010110001000101101011") (word "010000010000101101000101101011") := by
  exact ⟨_, .ten 1 3 _ _ (.nest 1 _ _ _ (.base _) (.ten 2 2 _ _ (.ten 1 2 _ _ (.base _)))), .ten (.zero (.same _))⟩

theorem seed26 : H (word "010000010000101101000101101011") (word "101110000010000101101000101101011") := by
  exact ⟨_, .base _, .same _⟩

theorem seed27 : H (word "101110000010000101101000101101011") (word "0101100010000101101000101101011") := by
  exact ⟨_, .ten 1 3 _ _ (.base _), .ten (.zero (.same _))⟩

theorem seed28 : H (word "0101100010000101101000101101011") (word "1011101100010000101101000101101011") := by
  exact ⟨_, .base _, .same _⟩

theorem seed29 : H (word "1011101100010000101101000101101011") (word "01000000101100101101000101101011") := by
  exact ⟨_, .ten 1 3 _ _ (.nest 1 _ _ _ (.base _) (.ten 2 3 _ _ (.base _))), .ten (.zero (.same _))⟩

theorem seed30 : H (word "01000000101100101101000101101011") (word "10111000000101100101101000101101011") := by
  exact ⟨_, .base _, .same _⟩

theorem seed31 : H (word "10111000000101100101101000101101011") (word "010110000101100101101000101101011") := by
  exact ⟨_, .ten 1 3 _ _ (.base _), .ten (.zero (.same _))⟩

theorem seed32 : H (word "010110000101100101101000101101011") (word "101110110000101100101101000101101011") := by
  exact ⟨_, .base _, .same _⟩

theorem seed33 : H (word "101110110000101100101101000101101011") (word "0100000100001011101101000101101011") := by
  exact ⟨_, .ten 1 3 _ _ (.nest 1 _ _ _ (.base _) (.ten 2 2 _ _ (.ten 1 2 _ _ (.base _)))), .ten (.zero (.same _))⟩

theorem seed_live (n : Nat) : Path n (word "01011000000000000") := by
  have h34 : ∀ k, Path k (word "0100000100001011101101000101101011") :=
    cycle_live (word "1011101101000101101011")
  have h33 := H_any seed33 h34
  have h32 := H_any seed32 h33
  have h31 := H_any seed31 h32
  have h30 := H_any seed30 h31
  have h29 := H_any seed29 h30
  have h28 := H_any seed28 h29
  have h27 := H_any seed27 h28
  have h26 := H_any seed26 h27
  have h25 := H_any seed25 h26
  have h24 := H_any seed24 h25
  have h23 := H_any seed23 h24
  have h22 := H_any seed22 h23
  have h21 := H_any seed21 h22
  have h20 := H_any seed20 h21
  have h19 := H_any seed19 h20
  have h18 := H_any seed18 h19
  have h17 := H_any seed17 h18
  have h16 := H_any seed16 h17
  have h15 := H_any seed15 h16
  have h14 := H_any seed14 h15
  have h13 := H_any seed13 h14
  have h12 := H_any seed12 h13
  have h11 := H_any seed11 h12
  have h10 := H_any seed10 h11
  have h9 := H_any seed9 h10
  have h8 := H_any seed8 h9
  have h7 := H_any seed7 h8
  have h6 := H_any seed6 h7
  have h5 := H_any seed5 h6
  have h4 := H_any seed4 h5
  have h3 := H_any seed3 h4
  have h2 := H_any seed2 h3
  have h1 := H_any seed1 h2
  have h0 := H_any seed0 h1
  exact h0 n

#print axioms seed_live
end BB6.Agent30F03Segment
