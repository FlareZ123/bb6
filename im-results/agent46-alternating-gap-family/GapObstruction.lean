import GapBorrow
namespace BB6Coverage.Agent46Gap

/-- The extra inner credit changes the first terminal event from a halt
    to an even return. The finite prefix computation is uniform in U. -/
theorem doubleRay_surplus_prefix (v : Variant) (U : List Nat) :
    OddTrace v 5 ([2,0,3,2,0,3,3]++U) 303 (threes 7++[2,3]++U) ∧
    canonical v (threes 7++[2,3]++U) = .live 107 ([2,0]++threes 8++[2,0]++U) := by
  have h1 : canonical v ([2,0,3,2,0,3,3]++U) = .live 35 ([3,2,0,2,2,0,3,3]++U) := by simp [canonical,scan,bump,decode,First.val,afterFirst,threes]
  have h2 : canonical v ([3,2,0,2,2,0,3,3]++U) = .live 45 ([3,3,2,0,1,2,0,3,3]++U) := by simp [canonical,scan,bump,decode,First.val,afterFirst,threes]
  have h3 : canonical v ([3,3,2,0,1,2,0,3,3]++U) = .live 55 ([3,3,3,2,0,0,2,0,3,3]++U) := by simp [canonical,scan,bump,decode,First.val,afterFirst,threes]
  have h4 : canonical v ([3,3,3,2,0,0,2,0,3,3]++U) = .live 89 ([3,3,3,3,2,1,2,0,2,3]++U) := by simp [canonical,scan,bump,decode,First.val,afterFirst,threes]
  have h5 : canonical v ([3,3,3,3,2,1,2,0,2,3]++U) = .live 79 (threes 7++[2,3]++U) := by simp [canonical,scan,bump,decode,First.val,afterFirst,threes]
  refine ⟨?_,?_⟩
  · exact OddTrace.cons h1 ⟨3,_,rfl,by decide⟩ (OddTrace.cons h2 ⟨3,_,rfl,by decide⟩ (OddTrace.cons h3 ⟨3,_,rfl,by decide⟩ (OddTrace.cons h4 ⟨3,_,rfl,by decide⟩ (OddTrace.cons h5 ⟨3,_,rfl,by decide⟩ (OddTrace.nil _)))))
  · simp [canonical,scan,bump,decode,First.val,afterFirst,threes]

/-- The off-diagonal family, with unbounded positive surplus, reaches its
    first even return after precisely 25*k+6 canonical returns. -/
theorem doubleRay_surplus (v : Variant) (n k l : Nat) :
    ∃ c H, OddTrace v (25*k+5) (threes n++doubleRay (9*k+1) (2*k+(l+2))) c H ∧
      canonical v H = .live (107+10*(n+30*k)) (doubleRay (n+30*k+8) l) ∧
      c+107+10*(n+30*k) = 3985*k*k+2614*k+250*n*k+60*n+10*l*k+410 := by
  have h := doubleRay_blocks v n 1 (l+2) k
  obtain ⟨h1,h2⟩ := doubleRay_surplus_prefix v (threes l++[2,0])
  have he : [2,0,3,2,0,3,3]++(threes l++[2,0]) = doubleRay 1 (l+2) := by
    simp [doubleRay,threes,List.replicate_succ]
  rw [he] at h1
  have hj := h.join (h1.prefix (n+30*k))
  refine ⟨_,_,hj,?_,?_⟩
  · have hh := prefixN_even v _ (threes 8++[2,0]++(threes l++[2,0])) 107 (n+30*k) h2
    rw [doubleRay]
    have he : threes (n+30*k+8) = threes (n+30*k) ++ threes 8 := threes_add _ _
    rw [he]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hh
  · simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] <;> omega

#print axioms doubleRay_surplus
end BB6Coverage.Agent46Gap
