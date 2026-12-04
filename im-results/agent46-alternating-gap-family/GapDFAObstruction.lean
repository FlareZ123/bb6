import GapObstruction
namespace BB6Coverage.Agent46Gap

def firstHalt (v : Variant) (G : List Nat) : Prop :=
  ∃ r c H d, OddTrace v r G c H ∧ canonical v H = .halted d

def firstEven (v : Variant) (G : List Nat) : Prop :=
  ∃ r c H d W, OddTrace v r G c H ∧ canonical v H = .live d (2::0::W)

theorem diagonal_firstHalt (v : Variant) (k : Nat) : firstHalt v (doubleRay (9*k+1) (2*k)) := by
  have h := (doubleRay_blocks v 0 1 0 k).join ((doubleRay_residual v).prefix (0+30*k))
  simp only [threes_zero,List.nil_append,Nat.zero_add,Nat.add_zero] at h
  have h0 : canonical v (threes 7++[1,0]) = .halted 31 := by simp [canonical,scan,bump,decode,First.val,afterFirst,threes]
  exact ⟨_,_,_,_,h,prefixN_halt v _ 31 _ h0⟩

theorem surplus_firstEven (v : Variant) (k l : Nat) : firstEven v (doubleRay (9*k+1) (2*k+(l+2))) := by
  obtain ⟨c,H,h,he,_⟩ := doubleRay_surplus v 0 k l
  simp only [threes_zero,List.nil_append] at h
  exact ⟨_,_,H,_,_,h,he⟩

/-- There are infinitely many distinguishable prefix classes, even when
    a classifier is only required to separate prepared first-halt and
    first-even configurations. -/
theorem distinguish_prefixes (v : Variant) (i j : Nat) (hij : i < j) :
    ∃ U, firstEven v ([2,0]++threes (9*i+1)++[2,0]++U) ∧
      firstHalt v ([2,0]++threes (9*j+1)++[2,0]++U) := by
  refine ⟨threes (2*j)++[2,0],?_,?_⟩
  · have h := surplus_firstEven v i (2*(j-i-1))
    rw [show 2*i+(2*(j-i-1)+2)=2*j by omega] at h
    simpa [doubleRay,List.append_assoc] using h
  · simpa [doubleRay,List.append_assoc] using diagonal_firstHalt v j

theorem no_first_phase_DFA (v : Variant) (N : Nat) (q : Fin N)
    (next : Fin N → Nat → Fin N) (acc : Fin N → Bool)
    (hh : ∀ G, firstHalt v G → acc (G.foldl next q) = true)
    (he : ∀ G, firstEven v G → acc (G.foldl next q) = false) : False := by
  let p := fun i : Nat => ([2,0]++threes (9*i+1)++[2,0]).foldl next q
  have sep (i j : Nat) (hij : i < j) : p i ≠ p j := by
    intro eq
    obtain ⟨U,hi,hj⟩ := distinguish_prefixes v i j hij
    have h1 := he _ hi
    have h2 := hh _ hj
    rw [List.foldl_append] at h1 h2
    change acc (U.foldl next (p i)) = false at h1
    change acc (U.foldl next (p j)) = true at h2
    rw [eq,h2] at h1
    contradiction
  have inj (i j : Nat) (h : p i = p j) : i = j := by
    by_cases hn : i = j
    · exact hn
    · exfalso
      rcases Nat.lt_or_gt_of_ne hn with hlt | hgt
      · exact sep i j hlt h
      · exact sep j i hgt h.symm
  have hn : ((List.range (N+1)).map p).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply List.Pairwise.imp (R := fun a b : Nat => a ≠ b) (fun h e => h (inj _ _ e))
    exact List.nodup_range
  have hb := hn.length_le_of_subset (l₂ := List.finRange N) (fun a _ => List.mem_finRange a)
  simp at hb
  omega

#print axioms no_first_phase_DFA
end BB6Coverage.Agent46Gap
