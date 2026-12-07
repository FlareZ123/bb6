import GuardIntervals
namespace BB6.Agent2F321WordAffine
def gridMin (I : Interval) (M rho : Int) : Int :=
  I.lo+(rho-I.lo)%M

def gridEmpty (I : Interval) (M rho : Int) : Bool :=
  decide (I.hi<gridMin I M rho)

theorem gridMin_residue (I : Interval) (M rho : Int) :
    gridMin I M rho % M = rho % M := by
  unfold gridMin
  rw [Int.add_emod, Int.emod_emod]
  rw [←Int.add_emod]
  congr 1
  omega

theorem gridMin_le (I : Interval) (M rho B : Int) (hm : 0<M)
    (hl : I.lo≤B) (hr : B%M=rho%M) : gridMin I M rho≤B := by
  have he : (B-I.lo)%M=(rho-I.lo)%M := by
    rw [Int.sub_emod,Int.sub_emod rho,hr]
  have hdiv := Int.mul_ediv_add_emod (B-I.lo) M
  have hn : 0≤(B-I.lo)/M := Int.ediv_nonneg (by omega) (by omega)
  have hprod : 0≤M*((B-I.lo)/M) := Int.mul_nonneg (by omega) hn
  unfold gridMin
  omega

theorem grid_empty_iff (I : Interval) (M rho : Int) (hm : 0<M) :
    gridEmpty I M rho=true ↔ ¬∃ B, I.Contains B ∧ B%M=rho%M := by
  simp only [gridEmpty,decide_eq_true_eq]
  constructor
  · intro h ⟨B,hB,hr⟩
    have hl := gridMin_le I M rho B hm hB.1 hr
    exact (by have := hB.2; omega)
  · intro h
    by_cases hlt : I.hi<gridMin I M rho
    · exact hlt
    · have hle : gridMin I M rho≤I.hi := by omega
      exfalso
      apply h
      refine ⟨gridMin I M rho,⟨?_,hle⟩,gridMin_residue I M rho⟩
      unfold gridMin
      have hn := Int.emod_nonneg (rho-I.lo) (by omega : M≠0)
      omega

/-- All feasible guarded prefixes of length N are absent. An empty
interval may be pruned regardless of remaining fuel. -/
def noLong (W M rho : Int) : Nat → Coeff → Interval → Bool
  | 0,_,I => gridEmpty I M rho
  | n+1,c,I =>
    if gridEmpty I M rho then true else
      noLong W M rho n (advance c .high) (constrain W I c .high) &&
      noLong W M rho n (advance c .far) (constrain W I c .far)

theorem noLong_iff (W M rho : Int) (n : Nat) (c : Coeff) (I : Interval)
    (hm : 0<M) (hp : 1≤c.p) :
    noLong W M rho n c I=true ↔
      ¬∃ B w, I.Contains B ∧ B%M=rho%M ∧ w.length=n ∧
        IntGuarded w (eval c (B-W) W) := by
  induction n generalizing c I with
  | zero =>
    rw [noLong,grid_empty_iff _ _ _ hm]
    constructor
    · intro h ⟨B,w,hB,hr,_,_⟩
      exact h ⟨B,hB,hr⟩
    · intro h ⟨B,hB,hr⟩
      exact h ⟨B,[],hB,hr,rfl,trivial⟩
  | succ n ih =>
    simp only [noLong]
    split
    · rename_i he
      simp only [true_iff]
      intro ⟨B,w,hB,hr,_,_⟩
      exact (grid_empty_iff I M rho hm).mp he ⟨B,hB,hr⟩
    · rw [Bool.and_eq_true,ih _ _ (advance_p_pos c .high hp),ih _ _ (advance_p_pos c .far hp)]
      constructor
      · intro ⟨hH,hF⟩ ⟨B,w,hB,hr,hlen,hg⟩
        cases w with
        | nil => simp at hlen
        | cons l ws =>
          have hn : ws.length=n := by simpa using hlen
          have hg' : GuardOK l (eval c (B-W) W) ∧
              IntGuarded ws (eval (advance c l) (B-W) W) := by
            rw [advance_eval]
            exact hg
          have hI := (constrain_iff W B I c l hp).mpr ⟨hB,hg'.1⟩
          cases l
          · exact hH ⟨B,ws,hI,hr,hn,hg'.2⟩
          · exact hF ⟨B,ws,hI,hr,hn,hg'.2⟩
      · intro h
        constructor
        · intro ⟨B,w,hB,hr,hn,hg⟩
          have h' := (constrain_iff W B I c .high hp).mp hB
          rw [advance_eval] at hg
          exact h ⟨B,.high::w,h'.1,hr,by simp [hn],⟨h'.2,hg⟩⟩
        · intro ⟨B,w,hB,hr,hn,hg⟩
          have h' := (constrain_iff W B I c .far hp).mp hB
          rw [advance_eval] at hg
          exact h ⟨B,.far::w,h'.1,hr,by simp [hn],⟨h'.2,hg⟩⟩

theorem intGuarded_take (w : List Letter) (z : Int×Int) (n : Nat)
    (hg : IntGuarded w z) : IntGuarded (w.take n) z := by
  induction w generalizing z n with
  | nil => simp [IntGuarded]
  | cons l ws ih =>
    cases n
    · simp [IntGuarded]
    · exact ⟨hg.1,ih _ _ hg.2⟩

theorem noLong_bound {W M rho : Int} {n : Nat} {I : Interval} {B : Int}
    (hm : 0<M) (h : noLong W M rho n initial I=true)
    (hB : I.Contains B) (hr : B%M=rho%M)
    {w : List Letter} (hg : IntGuarded w (B-W,W)) :
    w.length<n := by
  by_cases hh : w.length<n
  · exact hh
  · have hlen : n≤w.length := by omega
    exfalso
    have h' := (noLong_iff W M rho n initial I hm (by decide)).mp h
    apply h'
    refine ⟨B,w.take n,hB,hr,?_,?_⟩
    · simp [List.length_take, Nat.min_eq_left hlen]
    · rw [initial_eval]
      exact intGuarded_take w _ n hg

#print axioms grid_empty_iff
#print axioms noLong_iff
#print axioms noLong_bound
end BB6.Agent2F321WordAffine
