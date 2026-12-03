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

/-- Even first run and bottom multiple of four: consume both sweeps and
erase the intervening zero, leaving a positive unary block. -/
theorem pair_double_even_prefix (h u : Nat) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [2*h+2,4*u+4])
      (sect ((4+u)::List.replicate (h+1) 1) 3 [3*(u+1)]) := by
  let W := List.replicate (h+1) 1
  have h1 := sect_gap1_even h 0 [] [4*u+4]
  rw [← List.replicate_succ'] at h1
  have h1' := live_adjust (zeq_symm (sect_pad_left [] [2*h+2,4*u+4] 1 1)) (zeq_refl _) h1
  have h2' : LiveAt (6*(2*u+1)+5) (sect (0::0::W) 1 [4*u+4])
      (sect (0::0::1::(List.replicate (2*u+1) 1 ++ 0::W)) 1 []) := by
    have he : List.replicate (2*u+1) 1 ++ 1::0::W =
        1::(List.replicate (2*u+1) 1 ++ 0::W) := by
      generalize 2*u+1=k
      induction k with
      | zero => rfl
      | succ k ih => simp only [List.replicate_succ,List.cons_append,ih]
    simpa only [he,show 2*(2*u+1)+2=4*u+4 by omega,Nat.zero_add] using sect_gap1_even (2*u+1) 0 (0::W) []
  have h3 := sect_reset_blank_zero 0 (1::(List.replicate (2*u+1) 1 ++ 0::W))
  have h3' := live_adjust (zeq_trans (zeq_symm (sect_blank_gap _ 3)) (sect_blank_gap _ 1))
    (zeq_refl _) h3
  have h4 := sect_gap2 1 3 (List.replicate (2*u+1) 1 ++ 0::W) []
  have h5 := sect_reset_pairs_any 4 u (1::0::W) []
  have h4' : LiveAt 15 (sect (1::(List.replicate (2*u+1) 1 ++ 0::W)) 2 [3])
      (sect (4::(List.replicate (2*u) 1 ++ 1::0::W)) 3 []) := by
    have he : List.replicate (2*u+1) 1 ++ 0::W = List.replicate (2*u) 1 ++ 1::0::W := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [he]
    exact h4 |> (fun x => by simpa only [he] using x)
  have h6 := sect_reset_pair_any (4+u) 0 W (boostRuns u [])
  rw [Nat.add_zero,boostRuns_succ] at h6
  have hj := live_join (live_join (live_join (live_join (live_join h1' h2') h3') h4') h5) h6
  refine ⟨(6*h+5)+(6*(2*u+1)+5)+8+15+pairCost 4 u+(9+6*(4+u)),by omega,?_⟩
  simpa only [W,boostRuns,show u+1≠0 by omega,ite_false,Nat.add_zero] using hj

theorem balanced_double_even_return (n m : Nat) (h : BalancedPair n m)
    (hn : n%2=0) (hm : m%4=0) :
    ∃ t a b, 0<t ∧ BalancedPair a b ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b]) := by
  let k := n/2-1
  let u := m/4-1
  have hnk : n=2*k+2 := by unfold BalancedPair at h; omega
  have hmu : m=4*u+4 := by unfold BalancedPair at h; omega
  obtain ⟨t,ht,hl⟩ := pair_double_even_prefix k u
  rw [← hnk,← hmu] at hl
  let v := (k+1)/2
  by_cases hk : (k+1)%2=0
  · have he : k+1=2*v := by omega
    rw [he] at hl
    have h2 := finish_even (4+u) v [3*(u+1)] (by omega)
    have hh := live_join hl h2
    have hb : BalancedPair (4+u+v) (3*(u+1)+3*(v+1)) := by
      unfold BalancedPair at *
      omega
    exact ⟨t+(pairCost (4+u) v+(8+(4+u)+v)),_,_,by omega,hb,hh⟩
  · have he : k+1=2*v+1 := by omega
    rw [he] at hl
    have h2 := finish_odd (4+u) v [3*(u+1)] (by omega)
    have hh := live_join hl h2
    have hb : BalancedPair (4+u+v) (3*(u+1)+3*(v+2)) := by
      unfold BalancedPair at *
      omega
    exact ⟨t+(pairCost (4+u) v+(9+6*((4+u)+v))+(8+(4+u)+v)),_,_,by omega,hb,hh⟩

#print axioms balanced_odd_return
#print axioms balanced_double_even_return
end BB6Coverage.Agent47H081
