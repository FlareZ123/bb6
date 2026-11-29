import F368ReciprocalStep
import F368Degree
namespace F368.ReciprocalCore
open F368.Grammar

theorem px_complement (p : Bool) (w : List Bool) : px (!p) w = complementXor p w := by
  induction w generalizing p with
  | nil => rfl
  | cons b bs ih =>
    have h0 : px true bs = complementXor false bs := ih false
    have h1 : px false bs = complementXor true bs := ih true
    cases p <;> cases b <;> simp [px,complementXor,h0,h1]

/-- Applies to every successful normalized source return, not only cap302. -/
theorem source_step {w v : List Bool} {s t : List Tok} (h : Degree.Step (w,s) (v,t)) :
    SafeWordStep w v := by
  obtain ⟨g,hg,he⟩ := h
  have hv : v = (blockScan false w).out ++ (splitBlocks g).1 := congrArg Prod.fst he
  have hscan := blockScan_linear false w
  rw [← px_complement] at hscan
  cases hp : (blockScan false w).phase
  · simp [hp,pending] at hscan
    exact ⟨(splitBlocks g).1, hv.trans (congrArg (· ++ (splitBlocks g).1) hscan)⟩
  · simp [hp,pending] at hscan hg
    obtain ⟨u,rfl,_⟩ := hg
    refine ⟨(splitBlocks u).1,?_⟩
    rw [hv]
    have hs : (splitBlocks (.u::u)).1 = false :: (splitBlocks u).1 := by
      cases he : splitBlocks u <;> simp [splitBlocks,he]
    rw [hs, ← List.singleton_append, ← List.append_assoc, hscan]

theorem source_path {n : Nat} {a b : List Bool × List Tok} (h : Degree.Path n a b) :
    WordPath n a.1 b.1 := by
  induction n generalizing a with
  | zero => change a=b at h; subst a; exact WordPath.nil _
  | succ n ih =>
    obtain ⟨c,hac,hcb⟩ := h
    exact WordPath.cons (source_step hac) (ih hcb)

theorem source_address {n : Nat} {a b : List Bool × List Tok} (h : Degree.Path n a b) (j : Nat) :
    Agree (a.1.length+1) (powY (j+n) (recip b.1)) (powY j (recip a.1)) :=
  wordPath_address (source_path h) j

theorem source_dyadic {k : Nat} {a b : List Bool × List Tok} (h : Degree.Path (2^k) a b)
    (i : Nat) (hi : i < a.1.length+1) (hk : i < 2^k) :
    (recip b.1).testBit i = (recip a.1).testBit i :=
  wordPath_dyadic (source_path h) i hi hk

#print axioms source_address
#print axioms source_dyadic
end F368.ReciprocalCore
