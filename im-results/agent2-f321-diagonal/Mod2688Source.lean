import Mod2688Product
import Mod384Source
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2F321Mod2688

open BB6.Agent31F321Mod384
open BB6.Agent31F321Density

private theorem high_first_mod7 (a d : Nat) (hg : d+2 ≤ a) :
    (a-d-2)%7 = (H7 (a%7) (d%7)).1 := by
  simp [H7]
  omega

private theorem high_second_mod7 (d : Nat) :
    (2*d+3)%7 = (H7 (0) (d%7)).2 := by
  simp [H7]
  omega

private theorem far_first_mod7 (a : Nat) :
    (4*a+6)%7 = (F7 (a%7) 0).1 := by
  simp [F7]
  omega

private theorem far_second_mod7 (a d : Nat) :
    (d-3*a)%7 = (F7 (a%7) (d%7)).2 := by
  simp [F7]
  omega

private theorem equal_first_mod7 (a : Nat) :
    (2*a+4)%7 = (E7 (a%7)).1 := by
  simp [E7]
  omega

private theorem hit2688_of_mods {a d x y z w : Nat}
    (hax : a%384 = x%384) (hdy : d%384 = y%384)
    (haz : a%7 = z%7) (hdw : d%7 = w%7)
    (hp : productHit x y z w = true) :
    hit2688 a d = true := by
  simpa [hit2688, productHit, hax, hdy, haz, hdw] using hp

/-- Every genuine source-counter move preserves the compact product
    quotient.  The modulo-384 coordinate is the accepted source graph;
    the seven-state fibre refines only its 226 exceptional rows. -/
theorem source_closed {a d A D : Nat}
    (h : CounterMove a d A D) (hl : hit2688 a d = true) :
    hit2688 A D = true := by
  let x : Fin 384 := ⟨a%384,Nat.mod_lt _ (by decide)⟩
  let y : Fin 384 := ⟨d%384,Nat.mod_lt _ (by decide)⟩
  let z : Fin 7 := ⟨a%7,Nat.mod_lt _ (by decide)⟩
  let w : Fin 7 := ⟨d%7,Nat.mod_lt _ (by decide)⟩
  have hp : productHit x.val y.val z.val w.val = true := by
    simpa [hit2688,productHit,x,y,z,w] using hl
  have hx : hit x.val y.val = true := (Bool.and_eq_true.mp hp).1
  have hc := closed_graph x y hx z w hp
  cases h with
  | high d hg =>
      have hH := hc.1
      apply hit2688_of_mods
      · simpa only [H,Prod.fst,Nat.mod_mod] using high_first_mod a d hg
      · simpa only [H,Prod.snd,Nat.mod_mod] using high_second_mod d
      · simpa only [H7,Prod.fst,Nat.mod_mod] using high_first_mod7 a d hg
      · simpa only [H7,Prod.snd,Nat.mod_mod] using high_second_mod7 d
      · exact hH
  | equal =>
      have hE := hc.2.2.2.2 rfl rfl
      apply hit2688_of_mods
      · simpa only [E,Prod.fst,Nat.mod_mod] using equal_first_mod a
      · simp [E]
      · simpa only [E7,Prod.fst,Nat.mod_mod] using equal_first_mod7 a
      · simp [E7]
      · exact hE
  | far d h1 h2 =>
      have hF := hc.2.1
      apply hit2688_of_mods
      · simpa only [F,Prod.fst,Nat.mod_mod] using far_first_mod a
      · simpa only [F,Prod.snd,Nat.mod_mod] using far_second_mod a d h2
      · simpa only [F7,Prod.fst,Nat.mod_mod] using far_first_mod7 a
      · simpa only [F7,Prod.snd,Nat.mod_mod] using far_second_mod7 a d
      · exact hF
  | middleEven d h1 h2 hp0 =>
      have hpFin : (x.val+y.val)%2=0 := by
        dsimp [x,y]
        omega
      have hM := hc.2.2.2.1 hpFin
      apply hit2688_of_mods
      · simpa only [M2,Prod.fst,Nat.mod_mod] using far_first_mod a
      · simp [M2]
      · simpa only [M27,Prod.fst,Nat.mod_mod] using far_first_mod7 a
      · simp [M27]
      · exact hM
  | middleOdd d h1 h2 hp0 =>
      have hpFin : (x.val+y.val)%2=1 := by
        dsimp [x,y]
        omega
      have hM := hc.2.2.1 hpFin
      apply hit2688_of_mods
      · simpa only [M1,Prod.fst,Nat.mod_mod] using far_first_mod a
      · simp [M1]
      · simpa only [M17,Prod.fst,Nat.mod_mod] using far_first_mod7 a
      · simp [M17]
      · exact hM

/-- The only source state outside the product quotient is the true seed. -/
theorem source_reached_live_or_seed {n a d : Nat}
    (hr : CounterReach 1 1 n a d) :
    (a=1 ∧ d=1) ∨ hit2688 a d = true := by
  induction hr with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | @step n a d A D hr hm ih =>
      rcases ih with ⟨ha,hd⟩ | hl
      · have hn : A=6 ∧ D=1 :=
          BB6.Agent31F321Mod384.seed_only_equal (by simpa [ha,hd] using hm)
        exact Or.inr (by simpa only [hn.1,hn.2] using seed_live)
      · exact Or.inr (source_closed hm hl)

#print axioms source_closed
#print axioms source_reached_live_or_seed

end BB6.Agent2F321Mod2688
