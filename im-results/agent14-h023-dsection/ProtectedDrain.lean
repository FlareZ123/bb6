import ProtectedReset

namespace H023.Frontier

/-- Guarded termination of the entire odd-terminal counter drain.
The exact time is assembled from symbolic block identities, and the
left frontier extends by just the one blank after the alternating word. -/
theorem safe_odd_drain (j p m n : Nat) (hm : m%2=1) :
    ∃ t w, 0<t ∧
      (∃ q a, 0<a ∧ (w=unary q a ∨ (a%2=1 ∧ w=cons false (cons false (unary q a))))) ∧
      SafePath (D (alt j) false (unary p m)) (n+2*j+2) t (root w) n := by
  induction j using Nat.strongRecOn generalizing p m with
  | ind j ih =>
    by_cases h : m=1
    · subst m
      cases j with
      | zero =>
        refine ⟨4*p+12,unary 1 (2*p+3),by omega,⟨1,2*p+3,by omega,Or.inl rfl⟩,?_⟩
        simpa [alt,root] using safe_reset p n zero
      | succ j =>
        obtain ⟨t,w,ht,hw,hpath⟩ := ih j (by omega) 1 (2*p+3) (by omega)
        have h1 := safe_reset p (n+2*j+2) (alt j)
        refine ⟨4*p+12+t,w,by omega,hw,?_⟩
        simpa only [alt,pair_succ,show n+2*j+2+2=n+2*(j+1)+2 by omega] using SafePath.join h1 hpath
    · have h3 : 3≤m := by omega
      let a := m-3
      have he : m=a+3 := by omega
      rw [he]
      cases j with
      | zero =>
        let w := cons false (cons false (unary (p+1) (a+1)))
        refine ⟨6*p+10,w,by omega,⟨p+1,a+1,by omega,Or.inr ⟨by omega,rfl⟩⟩,?_⟩
        have h1 := safe_triple p (n+2) (cons true zero) (rep true a zero)
        have h2 := safe_d11 zero (cons false (pair true false p (cons true (rep true a zero)))) true false n
        have h2' : SafePath (D (cons true zero) true (pair true false (p+1) (cons true (rep true a zero)))) (n+2) 4
          (D zero false (cons false (cons false (pair true false (p+1) (cons true (rep true a zero)))))) n := by
          simpa only [zero_cons,pair_succ,Bool.not_true] using h2
        have hpath := SafePath.join h1 h2'
        simpa [alt,unary,root,w,show a+3=a+1+1+1 by omega,show 6*p+6+4=6*p+10 by omega] using hpath
      | succ j =>
        cases j with
        | zero =>
          refine ⟨6*p+18,unary (p+3) (a+1),by omega,⟨p+3,a+1,by omega,Or.inl rfl⟩,?_⟩
          simpa [alt,unary,root,show a+3=a+1+1+1 by omega] using safe_counter_round p n zero (rep true a zero)
        | succ j =>
          obtain ⟨t,w,ht,hw,hpath⟩ := ih j (by omega) (p+3) (a+1) (by omega)
          have h1 := safe_counter_round p (n+2*j+2) (alt j) (rep true a zero)
          refine ⟨6*p+18+t,w,by omega,hw,?_⟩
          simpa [alt,unary,show a+3=a+1+1+1 by omega,show n+2*j+2+4=n+2*(j+1+1)+2 by omega] using SafePath.join h1 hpath

#print axioms safe_odd_drain
end H023.Frontier
