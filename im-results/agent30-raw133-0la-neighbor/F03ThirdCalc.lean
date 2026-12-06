import F03PairSegment

namespace BB6.Agent30F03ThirdCalc
open BB6.Agent30F03Segment (word)

def B (n : Nat) : List Bool := [true,true] ++ List.replicate n false

inductive Eval : Nat → List Bool → List Bool → Prop
  | base (X : List Bool) : Eval 1 (false::X) (true::false::true::true::X)
  | ten (m j : Nat) (X V : List Bool) (h : Eval 1 X V) :
      Eval m ([true,false] ++ List.replicate j true ++ false::X) (B (m+j) ++ V)
  | nest0 (m j : Nat) (X V W : List Bool) (h : Eval 1 X V) (g : Eval (m+j+1) V W) :
      Eval m ([true,true] ++ List.replicate j true ++ [false,false] ++ X) W
  | nest1 (m j : Nat) (X V W : List Bool) (h : Eval 1 X V) (g : Eval (m+j+2) V W) :
      Eval m ([true,true] ++ List.replicate j true ++ [false,true,false] ++ X) W

inductive Path : Nat → List Bool → Prop
  | zero (X) : Path 0 X
  | succ {n X V} : Eval 1 X V → Path n V → Path (n+1) X

theorem path_down {n X} (h : Path (n+1) X) : Path n X := by
  induction n generalizing X with
  | zero => exact .zero _
  | succ n ih =>
    cases h with
    | succ h1 h2 => exact .succ h1 (ih h2)

def P := word "110000"
def D := word "1100011000"
def U := word "0010110"
def V0 := word "1011010110"

theorem evalP {X V} (h : Eval 1 X V) : Eval 1 (P++X) (P++V) :=
  .nest0 1 0 _ _ _ (.base _) (.ten 2 2 _ _ h)

theorem evalD (X : List Bool) : Eval 1 (D++X) (P++(U++X)) :=
  .nest0 1 0 _ _ _ (.base _) (.ten 2 4 _ _ (.base _))

theorem evalU (X : List Bool) : Eval 1 (U++X) (V0++X) :=
  .base _

theorem evalV {X V} (h : Eval 1 X V) : Eval 1 (V0++X) (D++V) :=
  .ten 1 2 _ _ (.ten 1 2 _ _ h)

theorem prefixP {n X} (h : Path n X) : Path n (P++X) := by
  induction h with
  | zero => exact .zero _
  | succ h1 h2 ih => exact .succ (evalP h1) ih

theorem prefixD {n X} (h : Path n X) : Path n (D++X) := by
  induction h with
  | zero => exact .zero _
  | @succ n X V h1 h2 ih =>
    exact path_down (path_down (Path.succ (evalD X)
      (Path.succ (evalP (evalU X)) (Path.succ (evalP (evalV h1)) (prefixP ih)))))

inductive Strip : List Bool → List Bool → Prop
  | same (X) : Strip X X
  | p {X Y} : Strip X Y → Strip (P++X) Y
  | d {X Y} : Strip X Y → Strip (D++X) Y

theorem strip_path {X Y} (h : Strip X Y) {n} (g : Path n Y) : Path n X := by
  induction h with
  | same => exact g
  | p _ ih => exact prefixP (ih g)
  | d _ ih => exact prefixD (ih g)

def H (X Y : List Bool) : Prop := ∃ Z, Eval 1 X Z ∧ Strip Z Y

theorem H_path {X Y} (h : H X Y) {n} (g : Path n Y) : Path (n+1) X := by
  obtain ⟨Z,h1,h2⟩ := h
  exact .succ h1 (strip_path h2 g)

theorem H_keep {X Y} (h : H X Y) {n} (g : Path n Y) : Path n X :=
  path_down (H_path h g)

theorem cyc0 (X : List Bool) : H (word "011000101100000000000000" ++ X) (word "101111000101100000000000000" ++ X) := by
  exact ⟨_, .base _, .same _⟩

theorem cyc1 (X : List Bool) : H (word "101111000101100000000000000" ++ X) (word "010110101100000000000000" ++ X) := by
  exact ⟨_, .ten 1 4 _ _ (.base _), .p (.same _)⟩

theorem cyc2 (X : List Bool) : H (word "010110101100000000000000" ++ X) (word "101110110101100000000000000" ++ X) := by
  exact ⟨_, .base _, .same _⟩

theorem cyc3 (X : List Bool) : H (word "101110110101100000000000000" ++ X) (word "001100010110000000" ++ X) := by
  exact ⟨_, .ten 1 3 _ _ (.nest1 1 0 _ _ _ (.nest0 1 0 _ _ _ (.base _) (.ten 2 2 _ _ (.base _))) (.nest0 3 0 _ _ _ (.base _) (.ten 4 2 _ _ (.ten 1 2 _ _ (.base _))))), .p (.p (.same _))⟩

theorem cyc4 (X : List Bool) : H (word "001100010110000000" ++ X) (word "101101100010110000000" ++ X) := by
  exact ⟨_, .base _, .same _⟩

theorem cyc5 (X : List Bool) : H (word "101101100010110000000" ++ X) (word "00110000101100" ++ X) := by
  exact ⟨_, .ten 1 2 _ _ (.nest0 1 0 _ _ _ (.base _) (.ten 2 3 _ _ (.nest0 1 0 _ _ _ (.base _) (.ten 2 2 _ _ (.base _))))), .d (.same _)⟩

theorem cyc6 (X : List Bool) : H (word "00110000101100" ++ X) (word "10110110000101100" ++ X) := by
  exact ⟨_, .base _, .same _⟩

theorem cyc7 (X : List Bool) : H (word "10110110000101100" ++ X) (word "0110001011" ++ X) := by
  exact ⟨_, .ten 1 2 _ _ (.nest0 1 0 _ _ _ (.base _) (.ten 2 2 _ _ (.ten 1 2 _ _ (.base _)))), .d (.same _)⟩

theorem seed0 (X : List Bool) : H (word "11000000000000000000000" ++ X) (word "10110000000000000000" ++ X) := by
  exact ⟨_, .nest0 1 0 _ _ _ (.base _) (.ten 2 2 _ _ (.base _)), .p (.same _)⟩

theorem seed1 (X : List Bool) : H (word "10110000000000000000" ++ X) (word "11000101100000000000000" ++ X) := by
  exact ⟨_, .ten 1 2 _ _ (.base _), .same _⟩

theorem seed2 (X : List Bool) : H (word "11000101100000000000000" ++ X) (word "01100001011000000000" ++ X) := by
  exact ⟨_, .nest0 1 0 _ _ _ (.base _) (.ten 2 3 _ _ (.nest0 1 0 _ _ _ (.base _) (.ten 2 2 _ _ (.base _)))), .p (.same _)⟩

theorem seed3 (X : List Bool) : H (word "01100001011000000000" ++ X) (word "10111100001011000000000" ++ X) := by
  exact ⟨_, .base _, .same _⟩

theorem seed4 (X : List Bool) : H (word "10111100001011000000000" ++ X) (word "01011001011000000000" ++ X) := by
  exact ⟨_, .ten 1 4 _ _ (.base _), .p (.same _)⟩

theorem seed5 (X : List Bool) : H (word "01011001011000000000" ++ X) (word "10111011001011000000000" ++ X) := by
  exact ⟨_, .base _, .same _⟩

theorem seed6 (X : List Bool) : H (word "10111011001011000000000" ++ X) (word "00110000101100" ++ X) := by
  exact ⟨_, .ten 1 3 _ _ (.nest0 1 0 _ _ _ (.ten 1 2 _ _ (.base _)) (.nest0 2 0 _ _ _ (.base _) (.ten 3 3 _ _ (.nest0 1 0 _ _ _ (.base _) (.ten 2 2 _ _ (.base _)))))), .p (.p (.same _))⟩

theorem seed7 (X : List Bool) : H (word "00110000101100" ++ X) (word "10110110000101100" ++ X) := by
  exact ⟨_, .base _, .same _⟩

theorem seed8 (X : List Bool) : H (word "10110110000101100" ++ X) (word "0110001011" ++ X) := by
  exact ⟨_, .ten 1 2 _ _ (.nest0 1 0 _ _ _ (.base _) (.ten 2 2 _ _ (.ten 1 2 _ _ (.base _)))), .d (.same _)⟩

def S := word "0110001011"
def pad : Nat → List Bool
  | 0 => []
  | n+1 => word "00000000000000" ++ pad n

theorem cycle_live (n : Nat) (X : List Bool) : Path n (S++(pad n++X)) := by
  induction n with
  | zero => exact .zero _
  | succ n ih =>
    have h := H_path (cyc0 (pad n++X)) (H_keep (cyc1 (pad n++X)) (H_keep (cyc2 (pad n++X))
      (H_keep (cyc3 (pad n++X)) (H_keep (cyc4 (pad n++X)) (H_keep (cyc5 (pad n++X))
      (H_keep (cyc6 (pad n++X)) (H_keep (cyc7 (pad n++X)) ih)))))))
    simpa only [pad, S, show word "011000101100000000000000" = word "0110001011" ++ word "00000000000000" by rfl, List.append_assoc] using h

def seedWord (n : Nat) := word "11000000000000000000000" ++ pad n

theorem seed_live (n : Nat) : Path n (seedWord n) := by
  have h := cycle_live n []
  simp only [List.append_nil] at h
  have h8 := H_keep (seed8 (pad n)) h
  have h7 := H_keep (seed7 (pad n)) h8
  have h6 := H_keep (seed6 (pad n)) h7
  have h5 := H_keep (seed5 (pad n)) h6
  have h4 := H_keep (seed4 (pad n)) h5
  have h3 := H_keep (seed3 (pad n)) h4
  have h2 := H_keep (seed2 (pad n)) h3
  have h1 := H_keep (seed1 (pad n)) h2
  have h0 := H_keep (seed0 (pad n)) h1
  exact h0

#print axioms seed_live
end BB6.Agent30F03ThirdCalc
