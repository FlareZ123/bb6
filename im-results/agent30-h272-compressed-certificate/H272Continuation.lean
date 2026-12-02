import H272ResetSweep

/- Parameterized continuation calculus: a proof can be reused at another
   absolute rank and slope if its exact guards and prepath are supplied.
   No concrete reset itinerary is assumed in the combinators. -/
namespace H272Continuation

open H272Region

def Prefix (z B : Int) (l : Line) (n : Nat) : Prop :=
  ∀ j : Nat, j≤n → Rch (resetPoint z (B+4*(j:Int))) (l.at j)

/-- Optional opposite-reset bridge, indexed by root-relative rank. A
    negative upper endpoint makes the obligation vacuous. -/
def Detour (z B ds res hi : Int) : Prop :=
  ∀ y : Int, 0≤y → y≤hi → y%4=res →
    Rch (resetPoint (28-z) (B+y)) (resetPoint z (B+y+ds))

def shift (l : Line) (j : Nat) : Line := ⟨l.at j,l.slope⟩

theorem shift_at (l : Line) (j k : Nat) :
    (shift l j).at k = l.at (j+k) := by
  rcases l with ⟨⟨s,b⟩,m⟩
  simp [shift,Line.at,advance,Int.natCast_add,Int.mul_add,Int.add_mul,Int.mul_assoc]
  constructor <;> omega

theorem prefix_shrink {z B : Int} {l : Line} {n m : Nat}
    (h : Prefix z B l n) (hm : m≤n) : Prefix z B l m :=
  fun j hj => h j (by omega)

theorem prefix_shift {z B : Int} {l : Line} {n j m : Nat}
    (h : Prefix z B l n) (hm : j+m≤n) :
    Prefix z (B+4*(j:Int)) (shift l j) m := by
  intro k hk
  rw [shift_at]
  have hp := h (j+k) (by omega)
  simpa [Int.natCast_add,Int.mul_add,Int.add_assoc] using hp

theorem prefix_map {z B : Int} {l : Line} {n : Nat} {t : Tr}
    (h : Prefix z B l n)
    (ht : ∀ j : Nat, j≤n → Rch (l.at j) ((l.map t).at j)) :
    Prefix z B (l.map t) n :=
  fun j hj => rch_trans (h j hj) (ht j hj)

theorem root_prefix (z B : Int) (n : Nat) : Prefix z B (resetLine z B) n := by
  intro j hj
  rw [reset_line_at]
  exact rch_refl _

theorem detour_shrink {z B ds res hi h : Int}
    (hd : Detour z B ds res hi) (hh : h≤hi) : Detour z B ds res h :=
  fun y hy h' hr => hd y hy (by omega) hr

theorem detour_shift {z B ds res hi h : Int} {j : Nat}
    (hd : Detour z B ds res hi) (hh : 4*(j:Int)+h≤hi) :
    Detour z (B+4*(j:Int)) ds res h := by
  intro y hy hy' hr
  have hp := hd (4*(j:Int)+y) (by omega) (by omega) (by omega)
  simpa [Int.add_assoc] using hp

/-- A summary is universally quantified in the absolute root rank B and
    affine line. R can be a checked polyhedron or any sound guard predicate. -/
def Cont (R : Line → Prop) (z c ds res : Int)
    (need jump : Nat) (altNeed : Int) : Prop :=
  ∀ B l, l.base.s=B+c → R l → Prefix z B l need →
    Detour z B ds res altNeed →
    Rch (resetPoint z B) (resetPoint z (B+4*(jump:Int)))

theorem cont_weaken {R Q : Line → Prop} {z c ds res alt : Int} {n j : Nat}
    (hf : Cont R z c ds res n j alt) (h : ∀ l, Q l → R l) :
    Cont Q z c ds res n j alt :=
  fun B l hc hq hp hd => hf B l hc (h l hq) hp hd

/-- Composition rebases a whole prepath, not only its first point.
    The second child is allowed to be a previously proved parametric block. -/
theorem cont_seq {R Q : Line → Prop} {z c ds res af ag : Int}
    {nf ng jf jg : Nat}
    (hf : Cont R z c ds res nf jf af)
    (hg : Cont Q z c ds res ng jg ag) :
    Cont (fun l => R l ∧ Q (shift l jf)) z c ds res
      (max nf (jf+ng)) (jf+jg) (max af (4*(jf:Int)+ag)) := by
  intro B l hc hreg hp hd
  have h₁ := hf B l hc hreg.1
    (prefix_shrink hp (Nat.le_max_left _ _))
    (detour_shrink hd (Int.le_max_left _ _))
  have hs : (shift l jf).base.s=B+4*(jf:Int)+c := by
    simp [shift,Line.at,advance]
    omega
  have h₂ := hg (B+4*(jf:Int)) (shift l jf) hs hreg.2
    (prefix_shift hp (Nat.le_max_right _ _))
    (detour_shift hd (Int.le_max_right _ _))
  have ht := rch_trans h₁ h₂
  simpa [Int.natCast_add,Int.mul_add,Int.add_assoc] using ht

/-- Descend through a checked source-word operation simultaneously for
    every prepath index required by a child. -/
theorem cont_child {R Q : Line → Prop} {z c ds res alt : Int}
    {n j : Nat} {op : ROp}
    (h : Cont Q z (c+op.map.ds) ds res n j alt)
    (hg : ∀ l, R l → op.check l n = true ∧ Q (l.map op.map)) :
    Cont R z c ds res n j alt := by
  intro B l hc hr hp hd
  obtain ⟨hv,hq⟩ := hg l hr
  have hs : (l.map op.map).base.s=B+(c+op.map.ds) := by
    simp [Line.map,Tr.app]
    omega
  exact h B (l.map op.map) hs hq
    (prefix_map hp (fun k hk => op_line_sound hv hk)) hd

def terminalType : Letter → Option Int
  | .A | .C | .F | .W => some 6
  | .B | .X => some 22
  | _ => none

theorem terminal_line {l : Line} {a : Letter} {z : Int}
    (h : terminalType a = some z) :
    l.map a.map = resetLine z (l.base.s+a.map.ds) := by
  rcases l with ⟨⟨s,b⟩,g⟩
  cases a <;> simp [terminalType] at h
  all_goals subst z
  all_goals simp [Line.map,Letter.map,Tr.app,resetLine,resetPoint]
  all_goals omega

theorem repeat_direct {z B : Int} {n d q : Nat}
    (hp : Prefix z B (resetLine z (B+4*(d:Int))) n)
    (hn : (q-1)*d≤n) :
    Rch (resetPoint z B) (resetPoint z (B+4*((q*d:Nat):Int))) := by
  have round (i : Nat) (hi : i<q) :
      Rch (resetPoint z (B+4*((i*d:Nat):Int)))
          (resetPoint z (B+4*(((i+1)*d:Nat):Int))) := by
    have him : i*d≤n :=
      Nat.le_trans (Nat.mul_le_mul_right d (show i≤q-1 by omega)) hn
    have h := hp (i*d) him
    rw [reset_line_at] at h
    simpa [Nat.add_mul,Int.natCast_add,Int.mul_add,Int.add_assoc,Int.add_comm,
      Int.add_left_comm] using h
  have all (i : Nat) (hi : i≤q) :
      Rch (resetPoint z B) (resetPoint z (B+4*((i*d:Nat):Int))) := by
    induction i with
    | zero => simpa using rch_refl (resetPoint z B)
    | succ i ih => exact rch_trans (ih (by omega)) (round i (by omega))
  exact all q (by omega)

theorem repeat_alternate {z B delta ds res alt : Int} {n d q : Nat}
    (hp : Prefix z B (resetLine (28-z) (B+delta)) n)
    (hd : Detour z B ds res alt)
    (hn : (q-1)*d≤n)
    (hdelta : 0≤delta) (hr : delta%4=res)
    (hcost : delta+ds=4*(d:Int))
    (ha : delta+4*(((q-1)*d:Nat):Int)≤alt) :
    Rch (resetPoint z B) (resetPoint z (B+4*((q*d:Nat):Int))) := by
  have round (i : Nat) (hi : i<q) :
      Rch (resetPoint z (B+4*((i*d:Nat):Int)))
          (resetPoint z (B+4*(((i+1)*d:Nat):Int))) := by
    have him := Nat.mul_le_mul_right d (show i≤q-1 by omega)
    have h := hp (i*d) (by omega)
    rw [reset_line_at] at h
    have h₁ := hd (delta+4*((i*d:Nat):Int)) (by omega) (by omega) (by omega)
    rw [show B+(delta+4*((i*d:Nat):Int))=B+delta+4*((i*d:Nat):Int) by omega] at h₁
    have h₂ := rch_trans h h₁
    simp only [Nat.add_mul,Nat.one_mul,Int.natCast_add,Int.mul_add]
    rw [show B+delta+4*((i*d:Nat):Int)+ds=B+4*((i*d:Nat):Int)+4*(d:Int) by omega] at h₂
    simpa [Int.add_assoc] using h₂
  have all (i : Nat) (hi : i≤q) :
      Rch (resetPoint z B) (resetPoint z (B+4*((i*d:Nat):Int))) := by
    induction i with
    | zero => simpa using rch_refl (resetPoint z B)
    | succ i ih => exact rch_trans (ih (by omega)) (round i (by omega))
  exact all q (by omega)

/-- Direct terminal leaves are reusable for an arbitrary number of
    repeated rounds, with a single endpoint guard obligation. -/
theorem cont_stop_same {R : Line → Prop} {z c ds res alt : Int}
    {n d q : Nat} {a : Letter}
    (ht : terminalType a = some z)
    (hcost : c+a.map.ds=4*(d:Int))
    (hn : (q-1)*d≤n)
    (hg : ∀ l, R l → lineLetter l n a = true) :
    Cont R z c ds res n (q*d) alt := by
  intro B l hc hr hp hd
  have hv := hg l hr
  have h := prefix_map hp (fun k hk => line_letter_sound hv hk)
  rw [terminal_line ht] at h
  rw [show l.base.s+a.map.ds=B+4*(d:Int) by omega] at h
  exact repeat_direct h hn

theorem cont_stop_alt {R : Line → Prop} {z c ds res alt : Int}
    {n d q : Nat} {a : Letter}
    (ht : terminalType a = some (28-z))
    (hcost : c+a.map.ds+ds=4*(d:Int))
    (hdelta : 0≤c+a.map.ds)
    (hres : (c+a.map.ds)%4=res)
    (hn : (q-1)*d≤n)
    (ha : c+a.map.ds+4*(((q-1)*d:Nat):Int)≤alt)
    (hg : ∀ l, R l → lineLetter l n a = true) :
    Cont R z c ds res n (q*d) alt := by
  intro B l hc hr hp hd
  have hv := hg l hr
  have h := prefix_map hp (fun k hk => line_letter_sound hv hk)
  rw [terminal_line ht] at h
  rw [show l.base.s+a.map.ds=B+(c+a.map.ds) by omega] at h
  exact repeat_alternate h hd hn hdelta hres hcost ha

theorem cont_root {R : Line → Prop} {z B ds res alt : Int} {n j : Nat}
    (h : Cont R z 0 ds res n j alt)
    (hr : R (resetLine z B)) (hd : Detour z B ds res alt) :
    Rch (resetPoint z B) (resetPoint z (B+4*(j:Int))) :=
  h B (resetLine z B) (by simp [resetLine,resetPoint]) hr
    (root_prefix z B n) hd

#print axioms cont_seq
#print axioms cont_child
#print axioms cont_stop_same
#print axioms cont_stop_alt
#print axioms cont_root

end H272Continuation
