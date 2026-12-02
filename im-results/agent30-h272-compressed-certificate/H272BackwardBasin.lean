import H272ResetSweep

/- A reusable backward-basin proof layer. No orbit search or external oracle
   enters the statement of the soundness lemmas. -/
namespace H272BackwardBasin

open H272Region

def atDeficit (T : Int) (n : Nat) : Point :=
  resetPoint 22 (T-4*(n:Int))

def Good (T : Int) (n : Nat) : Prop :=
  Rch (atDeficit T n) (atDeficit T 0)

/-- Half-open interval of certified members of the basin. -/
def GoodBand (T : Int) (lo hi : Nat) : Prop :=
  ∀ n : Nat, lo≤n → n<hi → Good T n

theorem good_zero (T : Int) : Good T 0 := rch_refl _

theorem good_band_one {T : Int} {n : Nat} (h : Good T n) :
    GoodBand T n (n+1) := by
  intro k hk hk'
  have e : k=n := by omega
  rwa [e]

theorem good_band_join {T : Int} {lo mid hi : Nat}
    (h₁ : GoodBand T lo mid) (h₂ : GoodBand T mid hi) :
    GoodBand T lo hi := by
  intro n hn hn'
  by_cases hm : n<mid
  · exact h₁ n hn hm
  · exact h₂ n (by omega) hn'

/-- The word encoded by the summary translates a deficit downward by d. -/
def summary (T : Int) (lo hi d : Nat) : ResetSummary :=
  ⟨22,22,T-4*(hi:Int),T-4*(lo:Int),4*(d:Int)⟩

theorem row_step {T : Int} {lo hi d n : Nat}
    (h : (summary T lo hi d).Sound)
    (hl : lo≤n) (hh : n≤hi) (hd : d≤n) :
    Rch (atDeficit T n) (atDeficit T (n-d)) := by
  have hm : (summary T lo hi d).Dom (T-4*(n:Int)) := by
    unfold summary ResetSummary.Dom
    dsimp
    omega
  have hp := h _ hm
  have e : T-4*(n:Int)+4*(d:Int) = T-4*((n-d:Nat):Int) := by omega
  simpa [summary,atDeficit,e] using hp

/-- Prove an entire row from its lower exit window. In particular its
    length need not appear in the proof size or computational checker.
    The summary itself is checked once by sweep_sound. -/
theorem row_good {T : Int} {lo hi d : Nat}
    (h : (summary T lo hi d).Sound) (hd : 0<d) (hl : d≤lo)
    (base : GoodBand T (lo-d) lo) :
    GoodBand T lo (hi+1) := by
  have aux (fuel : Nat) :
      ∀ n : Nat, n≤fuel → lo-d≤n → n≤hi → Good T n := by
    induction fuel with
    | zero =>
      intro n hnf hnlow hnh
      exact base n hnlow (by omega)
    | succ fuel ih =>
      intro n hnf hnlow hnh
      by_cases hn : n<lo
      · exact base n hnlow hn
      · have hstep := row_step h (show lo≤n by omega) hnh (show d≤n by omega)
        have htail := ih (n-d) (by omega) (by omega) (by omega)
        exact rch_trans hstep htail
  intro n hn hh
  exact aux n n (by omega) (by omega) (by omega)

/-- A single certified exit suffices for every index reached by translating
    back through a row. This avoids a proof for every individual reset. -/
theorem repeated_exit {T : Int} {lo hi d n e q : Nat}
    (h : (summary T lo hi d).Sound)
    (hc : resetUse (summary T lo hi d) 22 (T-4*(n:Int))
      22 (T-4*(e:Int)) q = true)
    (he : Good T e) : Good T n :=
  rch_trans (reset_use_sound h hc) he

#print axioms row_good
#print axioms repeated_exit
#print axioms good_band_join

end H272BackwardBasin
