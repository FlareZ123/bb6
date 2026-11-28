import D1PackedTree
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6D1PackedTable
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent50TNFPilot
open BB6.Agent6TNFGraph BB6.Agent6NormalizedPrefix BB6.Agent6D1PackedTree
open BB6Coverage.Agent13PackedZipper BB6.Agent3PackedCycle

def digit (x i : Nat) : Nat := (x >>> (5*i)) % 32

def setDigit (x i v : Nat) : Nat := x ^^^ ((digit x i ^^^ v) <<< (5*i))

theorem digit_lt (x i : Nat) : digit x i < 32 := Nat.mod_lt _ (by decide)

theorem digit_bit (x i j : Nat) : (digit x i).testBit j = (decide (j < 5) && x.testBit (5*i+j)) := by
  unfold digit
  change ((x >>> (5*i)) % 2^5).testBit j = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem digit_set (x i k v : Nat) (hv : v < 32) :
    digit (setDigit x i v) k = if k = i then v else digit x k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit]
  by_cases hj : j < 5
  · simp only [hj, decide_true, Bool.true_and]
    unfold setDigit
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hki : k = i
    · subst k
      simp only [if_pos rfl, if_true, show 5*i+j ≥ 5*i by omega, decide_true, Bool.true_and]
      rw [show 5*i+j-5*i = j by omega, Nat.testBit_xor, digit_bit]
      simp only [hj, decide_true, Bool.true_and]
      cases x.testBit (5*i+j) <;> cases v.testBit j <;> rfl
    · rw [if_neg hki, digit_bit]
      simp only [hj, decide_true, Bool.true_and]
      by_cases hbelow : 5*k+j < 5*i
      · simp [show ¬5*k+j ≥ 5*i by omega]
      · have hge : 5 ≤ 5*k+j-5*i := by omega
        simp only [show 5*k+j ≥ 5*i by omega, decide_true, Bool.true_and]
        rw [Nat.testBit_xor, digit_bit]
        have hno : ¬5*k+j-5*i < 5 := by omega
        have hpow : 32 ≤ 2^(5*k+j-5*i) := by
          change 2^5 ≤ 2^(5*k+j-5*i)
          exact Nat.pow_le_pow_right (by decide) hge
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv hpow)]
        simp [hno]
  · simp only [hj, decide_false, Bool.false_and]
    split
    · have hpow : 32 ≤ 2^j := by
        change 2^5 ≤ 2^j
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv hpow)).symm
    · simp [digit_bit, hj]

def idx (s : Slot) : Nat := 2*s.1.val+s.2.toNat

theorem idx_inj (a b : Slot) : idx a = idx b ↔ a = b := by
  rcases a with ⟨a,c⟩
  rcases b with ⟨b,d⟩
  cases c <;> cases d <;> simp [idx, Fin.ext_iff] <;> omega

def decode (v : Nat) : Option Transition :=
  if v < 24 then some (some ⟨(v/2)%2=1,v%2=1,⟨v/4 % 6, by omega⟩⟩) else none

def table (x : Nat) : PartialMachine := fun s => decode (digit x (idx s))

def moveCode (m : Move) : Nat := 4*m.next.val+2*m.write.toNat+m.right.toNat

theorem moveCode_lt (m : Move) : moveCode m < 24 := by
  rcases m with ⟨w,r,q⟩
  cases w <;> cases r <;> simp [moveCode] <;> omega

theorem decode_move (m : Move) : decode (moveCode m) = some (some m) := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with h|h|h|h|h|h <;> subst q <;> cases w <;> cases r <;> rfl

def update (x : Nat) (s : Slot) (m : Move) : Nat := setDigit x (idx s) (moveCode m)

theorem table_update (x : Nat) (s : Slot) (m : Move) :
    table (update x s m) = refine (table x) s (some m) := by
  funext t
  simp only [table, update, refine, digit_set _ _ _ _ (Nat.lt_trans (moveCode_lt m) (by decide : 24 < 32)), idx_inj]
  split
  · exact decode_move m
  · rfl

def fast (B : Nat) (x cut t : Nat) (z : H) : Tree B → Bool
  | .closed a => leafH B (table x) t z a
  | .graph n mask => match advanceH (table x) t z n with
    | none => false
    | some c => mask.testBit c.p.q.val && graphOK (table x) mask
  | .covered q _ => tableOK (table x) q
  | .split n s kids => match advanceH (table x) t z n with
    | none => false
    | some c => queryH B (table x) n s c && allMoves (fun mv =>
        if mv.next.val ≤ cut then fast B (update x s mv)
          (max cut (mv.next.val+1)) n c (kids mv) else true)
termination_by structural a => a

theorem fast_eq (B : Nat) (x cut t : Nat) (z : H) (a : Tree B) :
    fast B x cut t z a = BB6.Agent6D1PackedTree.fast B (table x) cut t z a := by
  induction a generalizing x cut t z with
  | closed a => rfl
  | graph n mask => rfl
  | covered q safe => rfl
  | split n s kids ih =>
    simp only [fast, BB6.Agent6D1PackedTree.fast]
    cases h : advanceH (table x) t z n with
    | none => rfl
    | some c =>
      simp only [h]
      congr 1
      apply congrArg allMoves
      funext mv
      split
      · rw [ih, table_update]
      · rfl

def fastRoot (B x cut : Nat) (tree : Tree B) : Bool := fast B x cut 0 startH tree

theorem cover (B : Nat) (xs : List Nat) (x cut : Nat) (tree : Tree B)
    (ht : tableOK (table x) (FAR.fromCodes xs) = true)
    (hs : BB6.Agent6D1TreeTools.supportOK (FAR.fromCodes xs) cut = true) (hc : 0 < cut)
    (hf : FAR.fromCodes xs initialSlot = some (some ⟨true,true,1⟩))
    (h : fastRoot B x cut tree = true) : Cover (WeightedBound B) (FAR.fromCodes xs) := by
  have he := tableOK_sound _ _ ht
  apply BB6.Agent6D1PackedTree.cover B xs cut tree hs hc hf
  simpa only [fastRoot, fast_eq, he, BB6.Agent6D1PackedTree.fastRoot] using h
#print axioms cover
end BB6.Agent6D1PackedTable
