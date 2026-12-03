import H081OddBurst

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- Candidate domain at the two-run blank-left renewal sections. -/
def BalancedPair (n m : Nat) : Prop :=
  0<n ∧ 0<m ∧ m%3=0 ∧ 100≤n+m ∧ m≤3*n+9 ∧ 3*n≤13*m+9

theorem finish_single (a : Nat) (R : List Nat) (ha : 0<a) :
    LiveAt (8+a) (sect [a] 3 R) (sect [] 1 (a::boostRuns 1 R)) := by
  have hp : ZEq (sect [a] 3 R) (sect [a,0] 3 R) := sect_pad_left [a] R 3 1
  have h := reset_out_live a 0 [] R
  have he : a≠0 := by omega
  have hh : (resetOut a 0 [] R).encode=sect [] 1 (a::boostRuns 1 R) := by
    cases R <;> simp only [resetOut,he,ite_false,Section.encode,boostRuns,Nat.mul_one,Nat.reduceAdd,Nat.one_ne_zero]
  rw [hh] at h
  exact live_adjust (zeq_symm hp) (zeq_refl _) (by simpa only [Nat.add_zero] using h)

theorem finish_even (a q : Nat) (R : List Nat) (ha : 0<a) :
    LiveAt (pairCost a q + (8+a+q))
      (sect (a::List.replicate (2*q) 1) 3 R)
      (sect [] 1 ((a+q)::boostRuns (q+1) R)) := by
  have h := live_join (sect_reset_pairs_any a q [] R)
    (finish_single (a+q) (boostRuns q R) (by omega))
  rw [boostRuns_succ,show 8+(a+q)=8+a+q by omega] at h
  simpa only [List.append_nil] using h

theorem finish_odd (a q : Nat) (R : List Nat) (ha : 0<a) :
    LiveAt (pairCost a q + (9+6*(a+q)) + (8+a+q))
      (sect (a::List.replicate (2*q+1) 1) 3 R)
      (sect [] 1 ((a+q)::boostRuns (q+2) R)) := by
  have h1 := sect_reset_pairs_any a q [1] R
  rw [← List.replicate_succ'] at h1
  have h2 := sect_reset_pair_any (a+q) 0 [] (boostRuns q R)
  have h2' : LiveAt (9+6*(a+q)) (sect [a+q,1] 3 (boostRuns q R))
      (sect [a+q] 3 (boostRuns (q+1) R)) := by
    rw [Nat.add_zero,boostRuns_succ] at h2
    exact live_adjust (zeq_symm (sect_pad_left [a+q,1] (boostRuns q R) 3 1)) (zeq_refl _) h2
  have h := live_join (live_join h1 h2') (finish_single (a+q) (boostRuns (q+1) R) (by omega))
  rw [boostRuns_succ,show 8+(a+q)=8+a+q by omega] at h
  exact h

theorem pair_odd_one (q b : Nat) (hb : 0<b) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [4*q+1,b+1])
      (sect [] 1 [b+q,3*(q+2)]) := by
  have h1 := sect_gap1_odd_inner (2*q) b 0 [] []
  rw [show 2*(2*q)+1=4*q+1 by omega,← List.replicate_succ'] at h1
  have h1' := live_adjust (zeq_symm (sect_pad_left [] [4*q+1,b+1] 1 1)) (zeq_refl _) h1
  have h := live_join h1' (finish_odd b q [] hb)
  refine ⟨6*(2*q)+6+5*b+(pairCost b q+(9+6*(b+q))+(8+b+q)),by omega,?_⟩
  simpa only [boostRuns,show q+2≠0 by omega,ite_false] using h

theorem pair_odd_three (q b : Nat) (hb : 0<b) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [4*q+3,b+1])
      (sect [] 1 [b+q+1,3*(q+2)]) := by
  have h1 := sect_gap1_odd_inner (2*q+1) b 0 [] []
  rw [show 2*(2*q+1)+1=4*q+3 by omega,← List.replicate_succ',
      show 2*q+1+1=2*(q+1) by omega] at h1
  have h1' := live_adjust (zeq_symm (sect_pad_left [] [4*q+3,b+1] 1 1)) (zeq_refl _) h1
  have h := live_join h1' (finish_even b (q+1) [] hb)
  refine ⟨6*(2*q+1)+6+5*b+(pairCost b (q+1)+(8+b+(q+1))),by omega,?_⟩
  simpa only [boostRuns,show q+1+1≠0 by omega,ite_false,
    show q+1+1=q+2 by omega,Nat.add_assoc] using h

theorem balanced_odd_one (q b : Nat) (h : BalancedPair (4*q+1) (b+1)) :
    BalancedPair (b+q) (3*(q+2)) := by
  unfold BalancedPair at *
  omega

theorem balanced_odd_three (q b : Nat) (h : BalancedPair (4*q+3) (b+1)) :
    BalancedPair (b+q+1) (3*(q+2)) := by
  unfold BalancedPair at *
  omega

/-- All odd-first pairs in the candidate cone return to the same cone. -/
theorem balanced_odd_return (n m : Nat) (h : BalancedPair n m) (ho : n%2=1) :
    ∃ t a b, 0<t ∧ BalancedPair a b ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b]) := by
  have hm : 1<m := by unfold BalancedPair at h; omega
  let q := n/4
  let c := m-1
  have hc : 0<c := by omega
  have hm' : m=c+1 := by omega
  by_cases hn : n%4=1
  · have hn' : n=4*q+1 := by omega
    rw [hn',hm'] at h ⊢
    obtain ⟨t,ht,hl⟩ := pair_odd_one q c hc
    exact ⟨t,_,_,ht,balanced_odd_one q c h,hl⟩
  · have hn' : n=4*q+3 := by omega
    rw [hn',hm'] at h ⊢
    obtain ⟨t,ht,hl⟩ := pair_odd_three q c hc
    exact ⟨t,_,_,ht,balanced_odd_three q c h,hl⟩

#print axioms balanced_odd_return
end BB6Coverage.Agent47H081
