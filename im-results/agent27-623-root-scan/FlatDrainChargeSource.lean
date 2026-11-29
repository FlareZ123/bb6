import Agent49FlatDrainSource

namespace BB6.Agent27FlatDrainChargeSource
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA
open BB6.Agent49FlatDrainSource

/-- Counts of residues 0, 1, positive-budget 2, and zero-budget 2. -/
structure Charge where
  u : Nat
  v : Nat
  w : Nat
  z : Nat
  deriving Repr, DecidableEq

def Charge.len (c : Charge) : Nat := c.u+c.v+c.w+c.z
def Charge.drift (c : Charge) : Int := (c.u : Int)-c.v-c.w
def Charge.excess (c : Charge) : Int := 4*(c.v : Int)+2*c.w+c.z

theorem charge_bounds (c : Charge) (ell : Nat) (h : c.len ≤ ell) :
    -(ell : Int) ≤ c.drift ∧ c.drift ≤ ell ∧
    0 ≤ c.excess ∧ c.excess ≤ 4*(ell : Int) ∧
    -5*(ell : Int) ≤ c.drift-c.excess ∧ c.drift-c.excess ≤ ell := by
  rcases c with ⟨u,v,w,z⟩
  simp [Charge.len,Charge.drift,Charge.excess] at *
  omega

/-- No cone or sufficient-budget assumption; the exceptional zero-budget
    residue-2 path has its own charge. The depth condition is the exact
    half-power bound rather than a full-power bound. -/
theorem flat_charge (ell : Nat) : ∀ a b d aa dd : Nat,
    2*b ≤ 3^ell → flatB a b d = some (.D aa dd) →
    ∃ c : Charge, c.len ≤ ell ∧
      (aa : Int) = (a : Int)+c.drift ∧
      (dd : Int) = (d : Int)+3*(b : Int)+c.excess := by
  induction ell with
  | zero =>
    intro a b d aa dd hp hs
    simp at hp
    have hb : b=0 := by omega
    subst b
    rw [flatB] at hs
    simp at hs
    rcases hs with ⟨ha,hd⟩
    subst aa; subst dd
    exact ⟨⟨0,0,0,0⟩,by decide,by simp [Charge.drift],by simp [Charge.excess]⟩
  | succ n ih =>
    intro a b d aa dd hp hs
    rw [Nat.pow_succ] at hp
    rw [flatB] at hs
    by_cases hb : b=0
    · subst b
      simp at hs
      rcases hs with ⟨ha,hd⟩
      subst aa; subst dd
      exact ⟨⟨0,0,0,0⟩,by simp [Charge.len],by simp [Charge.drift],by simp [Charge.excess]⟩
    · simp only [if_neg hb] at hs
      by_cases h0 : b%3=0
      · simp only [if_pos h0] at hs
        obtain ⟨⟨u,v,w,z⟩,hl,ha,hd⟩ := ih (a+1) (b/3-1) (d+2*b+3) aa dd (by omega) hs
        refine ⟨⟨u+1,v,w,z⟩,?_,?_,?_⟩ <;>
          simp [Charge.len,Charge.drift,Charge.excess] at * <;> omega
      · simp only [if_neg h0] at hs
        by_cases h1 : b%3=1
        · simp only [if_pos h1] at hs
          by_cases ha0 : a=0
          · simp [ha0] at hs
          · simp only [if_neg ha0] at hs
            obtain ⟨⟨u,v,w,z⟩,hl,ha,hd⟩ := ih (a-1) (b/3) (d+2*b+5) aa dd (by omega) hs
            refine ⟨⟨u,v+1,w,z⟩,?_,?_,?_⟩ <;>
              simp [Charge.len,Charge.drift,Charge.excess] at * <;> omega
        · simp only [if_neg h1] at hs
          have h2 : b%3=2 := by omega
          by_cases ha0 : a=0
          · simp only [if_pos ha0] at hs
            obtain ⟨⟨u,v,w,z⟩,hl,ha,hd⟩ := ih 0 (b/3) (d+2*b+3) aa dd (by omega) hs
            refine ⟨⟨u,v,w,z+1⟩,?_,?_,?_⟩ <;>
              simp [Charge.len,Charge.drift,Charge.excess] at * <;> omega
          · simp only [if_neg ha0] at hs
            obtain ⟨⟨u,v,w,z⟩,hl,ha,hd⟩ := ih (a-1) (b/3+1) (d+2*b+1) aa dd (by omega) hs
            refine ⟨⟨u,v,w+1,z⟩,?_,?_,?_⟩ <;>
              simp [Charge.len,Charge.drift,Charge.excess] at * <;> omega

theorem original_charge (ell a b d aa dd : Nat) (hp : 2*b ≤ 3^ell)
    (hs : drainB a b d = some (.D aa dd)) :
    ∃ c : Charge, c.len ≤ ell ∧
      (aa : Int) = (a : Int)+c.drift ∧
      (dd : Int) = (d : Int)+3*(b : Int)+c.excess := by
  rw [←flatB_eq_drainB b a d] at hs
  exact flat_charge ell a b d aa dd hp hs

/-- The right-even first evaluator is a full B drain, also on failure.
    This is the same normalization as Agent49FatalDiagonalSource.drain_bundle,
    with only the flat-drain dependency needed here. -/
theorem full_bundle (A a : Nat) :
    drainB A (a+1) 0 = (evalA A a (2*a+5)).bind fun p => drainB p.1 p.2.1 p.2.2 := by
  conv => lhs; rw [drainB]
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
  have h : 0+2*(a+1)+3=2*a+5 := by omega
  rw [h]
  cases he : evalA A a (2*a+5) with
  | none => rfl
  | some p =>
    rcases p with ⟨a1,b1,d1⟩
    simp only [Option.bind_some]
    have hh := evalA_second_le A a (2*a+5) a1 b1 d1 he
    rw [if_pos (show b1<a+1 by omega)]

#print axioms flat_charge
#print axioms original_charge
#print axioms full_bundle
end BB6.Agent27FlatDrainChargeSource
