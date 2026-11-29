import Q0CommonBlock
import RankGapOrder

namespace BB429Q0Macro

/-- For a common factor, the rank gap and terminal height difference must
have large eventual multiplicative order. The parameter `s` removes the
radix-supported part, while `a` is any positive period of the residues. -/
theorem common_block_terminal_order_bound {p y q z d N P t s a}
    (h : FiniteInterior p y d N) (h' : FiniteInterior q z d N)
    (hgap : p 0 < q 0) (hP : p N ≤ P ∧ q N ≤ P) (hpow : P < 16^t)
    (ha : 0<a)
    (hd : (q 0-p 0) ∣ 16^s*(16^a-1)*(((z N:Int)-(y N:Int)).toNat)) :
    N < s+2*t+2*a := by
  apply Classical.byContradiction
  intro hlong
  let M := N-t-s
  let L := q 0-p 0
  let f := fun i => ((z i:Int)-(y i:Int)).toNat
  have hM : t+M+s=N := by dsimp [M]; omega
  have hqP := finite_rank_mono h' 0 N (by omega) (by omega)
  have hc := RankGapOrder.shared_affine_cone (b:=16) (N:=N) (P:=P) (t:=t)
    (by decide) p y q z (fun i => digit (d i)) (fun i => cost (d i))
    (fun i => offset (d i)) h.pstep h'.pstep h.ystep h'.ystep
    (fun i _ => by cases d i <;> decide) hgap (by omega)
    (h.interior 0 (by omega)).2 (h'.interior 0 (by omega)).2 hpow
  change (∀ i, t≤i → i≤N → 3*f i≤L) ∧
    (∀ i, t≤i → i<N → 16*f (i+1)=f i+L*digit (d i)) at hc
  have hp := RankGapOrder.period_of_terminal (b:=16) (L:=L) (t:=t) (N:=N)
    (s:=s) (a:=a) (by decide) (by dsimp [L]; omega) f (fun i => digit (d i)) hc.1 hc.2 hd
  have hper : PeriodicOn (fun i => d (t+i)) a M := by
    intro i hi
    change d (t+(i+a))=d (t+i)
    have he := hp.2 (t+i) (by omega) (by omega)
    rw [show t+(i+a)=t+i+a by omega]
    cases h1 : d (t+i) <;> cases h2 : d (t+i+a) <;> simp_all [digit]
  have hsub := finite_shift h t M (by omega)
  have hbound := finite_period_bound hsub hper ha (by dsimp [M]; omega)
  have hmono := finite_rank_mono h (t+M) N (by omega) (by omega)
  have hle : 16^t≤16^(M-2*a) := Nat.pow_le_pow_right (by decide) (by dsimp [M]; omega)
  change 16^(M-2*a)<p (t+M) at hbound
  omega

/-- The simpler gap-only test avoids knowing the terminal heights. -/
theorem common_block_gap_order_bound {p y q z d N P t s a}
    (h : FiniteInterior p y d N) (h' : FiniteInterior q z d N)
    (hgap : p 0 < q 0) (hP : p N ≤ P ∧ q N ≤ P) (hpow : P < 16^t)
    (ha : 0<a) (hd : (q 0-p 0) ∣ 16^s*(16^a-1)) :
    N < s+2*t+2*a := by
  apply common_block_terminal_order_bound h h' hgap hP hpow ha
  exact Nat.dvd_trans hd (Nat.dvd_mul_right ..)

/-- Apply the order restriction to any two matching factors of one path. -/
theorem finite_factor_gap_order_bound {p y d N P t s a i j m}
    (h : FiniteInterior p y d N) (hij : p i < p j)
    (hi : i+m≤N) (hj : j+m≤N) (hP : p N≤P) (hpow : P<16^t)
    (ha : 0<a) (hm : ∀ k, k<m → d (i+k)=d (j+k))
    (hd : (p j-p i) ∣ 16^s*(16^a-1)) : m<s+2*t+2*a := by
  have h1 := finite_shift h i m hi
  have h2 := finite_shift h j m hj
  have h2' : FiniteInterior (fun k => p (j+k)) (fun k => y (j+k)) (fun k => d (i+k)) m := by
    constructor
    · intro k hk
      have hs := h2.pstep k hk
      rw [hm k hk]
      exact hs
    · intro k hk
      have hs := h2.ystep k hk
      rw [hm k hk]
      exact hs
    · exact h2.interior
  have hp1 := finite_rank_mono h (i+m) N hi (by omega)
  have hp2 := finite_rank_mono h (j+m) N hj (by omega)
  exact common_block_gap_order_bound h1 h2' (by simpa using hij)
    (by simpa using (show p (i+m)≤P ∧ p (j+m)≤P by omega)) hpow ha (by simpa using hd)

/-- The exact q0 source interface transfers the obstruction to every
matching-factor pair in the forced macro ancestry. -/
theorem q0_rank_gap_constraint {Reach : Nat → Nat → Prop} (src : Source Reach)
    (u n a b t : Nat) (hn : n=23+32*u) (ha : a+24*u+19=13*2^n)
    (hb : b+13=2*a) (hr : Reach a b) (hpow : 72*u+52<16^t) :
    ∃ ps ys ds, FiniteInterior ps ys ds (8*u+5) ∧
      ps 0=24*u+22 ∧ ys 0=6*u+4 ∧
      ∀ i j m s r, ps i<ps j → i+m≤8*u+5 → j+m≤8*u+5 → 0<r →
        (∀ k, k<m → ds (i+k)=ds (j+k)) →
        (ps j-ps i) ∣ 16^s*(16^r-1) → m<s+2*t+2*r := by
  obtain ⟨ps,ys,ds,hfin,hp0,hy0⟩ := path_finite_interior
    (q0_path src u n a b hn ha hb hr) (by omega) (by omega)
  refine ⟨ps,ys,ds,hfin,hp0,hy0,?_⟩
  intro i j m s r hij hi hj hr hm hd
  have hupper := finite_rank_upper hfin (8*u+5) (by omega)
  exact finite_factor_gap_order_bound hfin hij hi hj (P:=72*u+52)
    (by omega) hpow hr hm hd

#print axioms common_block_terminal_order_bound
#print axioms common_block_gap_order_bound
#print axioms finite_factor_gap_order_bound
#print axioms q0_rank_gap_constraint
end BB429Q0Macro
