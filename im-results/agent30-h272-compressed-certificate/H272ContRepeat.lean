import H272ContApply

/- Arbitrary repetition of a certified parametric continuation, not just
   of a terminal leaf. The two region endpoint checks suffice because all
   constraints are affine in the shift and residues are fixed. -/
namespace H272ContRepeat
open H272Region H272Continuation H272Guard3 H272ContApply

theorem poly_shift_between {r : Poly} {l : Line} {n i : Nat}
    (h0 : r.Holds l) (hn : r.Holds (shift l n)) (hi : i≤n) :
    r.Holds (shift l i) := by
  obtain ⟨hq,hs,hb,hf⟩ := h0
  obtain ⟨_,_,_,hnf⟩ := hn
  obtain ⟨hms,hmb⟩ := line_mod l i
  refine ⟨hq,hms.trans hs,hmb.trans hb,?_⟩
  intro f hmem
  let g : Lin := ⟨f.x,f.y,f.g*l.slope+f.c⟩
  have hleft : 0≤g.val l.base := by
    simpa [g,Lin.val,Lin3.val,Int.add_assoc] using hf f hmem
  have hright : 0≤g.val (l.at n) := by
    simpa [g,Lin.val,Lin3.val,shift,Int.add_assoc] using hnf f hmem
  have h := nonneg_between (p:=l.base) (ds:=4) (db:=4*l.slope)
    (f:=g) hi hleft hright
  simpa [g,Lin.val,Lin3.val,shift,Line.at,Int.add_assoc] using h

theorem repeat_cont {r : Poly} {z B c ds res A a : Int}
    {l : Line} {N n off j q : Nat}
    (h : Cont r.Holds z c ds res n j a)
    (hc : l.base.s=B+c)
    (h0 : r.Holds (shift l off))
    (h1 : r.Holds (shift l (off+(q-1)*j)))
    (hp : Prefix z B l N) (hd : Detour z B ds res A)
    (hn : off+(q-1)*j+n≤N)
    (ha : a<0 ∨ 4*((off+(q-1)*j:Nat):Int)+a≤A) :
    Rch (resetPoint z (B+4*(off:Int)))
      (resetPoint z (B+4*((off+q*j:Nat):Int))) := by
  have hs : ∀ k, shift (shift l off) k = shift l (off+k) := by
    intro k
    change Line.mk ((shift l off).at k) l.slope = Line.mk (l.at (off+k)) l.slope
    rw [shift_at]
  have hend : r.Holds (shift (shift l off) ((q-1)*j)) := by rwa [hs]
  have round (i : Nat) (hi : i<q) :
      Rch (resetPoint z (B+4*((off+i*j:Nat):Int)))
          (resetPoint z (B+4*((off+(i+1)*j:Nat):Int))) := by
    have him := Nat.mul_le_mul_right j (show i≤q-1 by omega)
    have hreg := poly_shift_between h0 hend him
    rw [hs] at hreg
    have hdet : a<0 ∨ 4*((off+i*j:Nat):Int)+a≤A := by
      rcases ha with ha' | ha'
      · exact Or.inl ha'
      · exact Or.inr (by omega)
    have ht := cont_at (off:=off+i*j) h hc hreg hp hd (by omega) hdet
    simpa [Nat.add_mul,Nat.add_assoc] using ht
  have all (i : Nat) (hi : i≤q) :
      Rch (resetPoint z (B+4*(off:Int)))
          (resetPoint z (B+4*((off+i*j:Nat):Int))) := by
    induction i with
    | zero => simpa using rch_refl _
    | succ i ih => exact rch_trans (ih (by omega)) (round i (by omega))
  exact all q (by omega)

#print axioms repeat_cont
end H272ContRepeat
