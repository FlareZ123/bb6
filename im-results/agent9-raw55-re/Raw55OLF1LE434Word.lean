
import Raw55OLF1LE434Clock
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent9Raw55OLF1LE434
open BB6Coverage BB6Coverage.Agent31Pump
def W : List (Nat × Nat) → List Bool
  | [] => []
  | (n,s)::gs => rep u n ++ (ones s ++ W gs)
theorem rep_one (P : List Bool) : rep P 1 = P := by simp [rep]
theorem entry : run0 table 1 ⟨0,[],[]⟩ = some (B 1 (W [])) := by rfl
theorem pure0W (k : Nat) :
    run0 table (15+8*k) (B (3*k) (W [])) = some (B (3*k+5) (W [])) := pure0 k
theorem pure1W (k : Nat) :
    run0 table (30+10*k) (B (3*(k+1)+1) (W [])) = some (B 4 (W [(k+1,4)])) := by
  simpa only [W,List.append_nil] using pure1 k
theorem pure2W (k : Nat) :
    run0 table (28+10*k) (B (3*(k+1)+2) (W [])) = some (B 4 (W [(k+1,3)])) := by
  simpa only [W,List.append_nil] using pure2 k
theorem pairEvenW (k n s : Nat) (gs : List (Nat × Nat)) :
    run0 table (pairCost k n) (B (3*k+1) (W ((2*n,s)::gs))) =
      some (B (3*(k+3*n)+1+s) (W gs)) := by
  rw [←absorb (3*(k+3*n)+1) s (W gs)]
  exact pairMany k n (ones s++W gs)
theorem pairOddW (k n s : Nat) (gs : List (Nat × Nat)) :
    run0 table (pairCost k n) (B (3*k+1) (W ((2*n+1,s)::gs))) =
      some (B (3*(k+3*n)+1) (W ((1,s)::gs))) := by
  simp only [W,rep_add,List.append_assoc]
  exact pairMany k n (rep u 1++(ones s++W gs))
theorem oneOnlyW (k s : Nat) (gs : List (Nat × Nat)) :
    run0 table (28+10*k) (B (3*k+5) (W ((1,s)::gs))) =
      some (B 4 (W ((k+1,5+s)::gs))) := by
  simp only [W,rep_one,ones_add,List.append_assoc]
  simpa only [List.append_assoc] using onePacket k (ones s++W gs)
theorem oneMultipleW (k n s : Nat) (gs : List (Nat × Nat)) :
    run0 table (28+10*k) (B (3*k+5) (W ((1+(n+1),s)::gs))) =
      some (B 4 (W ((k+1,5)::(n+1,s)::gs))) := by
  simp only [W,rep_add u 1 (n+1),rep_one,List.append_assoc]
  simpa only [List.append_assoc] using onePacket k (rep u (n+1)++(ones s++W gs))
theorem secondary0W (k j : Nat) :
    run0 table (33+8*k+10*j) (B (3*k+1) (W [(1,3*(j+1))])) =
      some (B (3*k+5) (W [(j+1,3)])) := by
  simpa only [W,rep_one,List.append_nil] using secondary0 k j
theorem secondary1W (k j : Nat) :
    run0 table (38+10*k+8*j) (B (3*(k+1)+1) (W [(1,3*j+1)])) =
      some (B 4 (W [(k+1,3*j+7)])) := by
  simpa only [W,rep_one,List.append_nil] using secondary1 k j
theorem secondary2W (k j : Nat) :
    run0 table (35+8*k+10*j) (B (3*k+1) (W [(1,3*j+2)])) =
      some (B (3*k+5) (W [(j+1,4)])) := by
  simpa only [W,rep_one,List.append_nil] using secondary2 k j
theorem specialW (k : Nat) :
    run0 table (54+10*k) (B (3*(k+1)+1) (W [(1,5),(2,4)])) =
      some (B 4 (W [(k+1,19)])) := by
  simpa only [W,rep_one,List.append_nil,List.append_assoc,show rep u 2=u++u by rfl] using specialReturn k
end BB6.Agent9Raw55OLF1LE434
