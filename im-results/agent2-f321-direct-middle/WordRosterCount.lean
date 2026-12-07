import WordRosterSource
namespace BB6.Agent2F321WordAffine

/-- Fibonacci enumeration size, with a shifted recurrence avoiding
subtraction in the induction. -/
def fib : Nat → Nat
 | 0 => 0
 | 1 => 1
 | n+2 => fib (n+1)+fib n

theorem boundedWords_count (n : Nat) :
    (boundedWords n).length+1=fib (n+3) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        have h1 := ih (n+1) (by omega)
        have h2 := ih n (by omega)
        simp only [boundedWords,List.length_append,List.length_cons,List.length_nil,List.length_map]
        rw [show n+1+1+3=(n+3)+2 by omega,fib]
        rw [show n+1+3=n+3+1 by omega] at h1
        omega

private theorem flat_bound {α β : Type} (f : α → List β) (xs : List α) (B : Nat)
    (h : ∀ a, (f a).length≤B) :
    (xs.flatMap f).length≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    have ha := h a
    omega

theorem generalFeederSums_count (m : Nat) (W L : Int) :
    (generalFeederSums m W L).length≤4*(fib (m+9)-1) := by
  unfold generalFeederSums
  have hh := flat_bound (fun w => generalSumCandidate w W (2^m) L ::
      if m+5≤wordWeight w then generalPrefixCandidates w W else [])
      (boundedWords (m+6)) 4 (by
        intro a
        by_cases h : m+5≤wordWeight a <;> simp [h,generalPrefixCandidates])
  have hc := boundedWords_count (m+6)
  rw [show m+6+3=m+9 by omega] at hc
  omega

theorem sourceAnchorRoster_count (k c : Nat) :
    (sourceAnchorRoster k c).length≤(24*k+23)*4*(fib (24*k+30)-1) := by
  let m := 24*k+21
  unfold sourceAnchorRoster
  dsimp only
  have hh := flat_bound (fun (h : Nat) =>
    (generalFeederSums m ((2:Int)^h*((c:Int)+3)) (42*(k:Int)+44)).map
      (fun B => B-((c:Int)+3+(h:Int))))
    (List.range (m+2)) (4*(fib (m+9)-1)) (by
      intro a
      rw [List.length_map]
      exact generalFeederSums_count _ _ _)
  rw [List.length_range,←Nat.mul_assoc] at hh
  change _≤(m+2)*4*(fib (m+9)-1)
  exact hh

#print axioms sourceAnchorRoster_count
#print axioms boundedWords_count
#print axioms generalFeederSums_count
end BB6.Agent2F321WordAffine
