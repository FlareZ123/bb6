import H272Continuation

/- Exact guards on the three affine-line parameters (S,b,g).
   Rectangular bounds are encoded by integer cross products, never division.
   The checker is deliberately incomplete, but every accepted implication
   is a theorem for every line in its region. -/
namespace H272Guard3
open H272Region H272Continuation

structure Lin3 where
  x : Int
  y : Int
  g : Int
  c : Int
  deriving Repr, DecidableEq

def Lin3.val (f : Lin3) (l : Line) : Int :=
  f.x*l.base.s+f.y*l.base.b+f.g*l.slope+f.c

def Lin3.scale (f : Lin3) (k : Int) : Lin3 :=
  ⟨k*f.x,k*f.y,k*f.g,k*f.c⟩

theorem scale_val (f : Lin3) (k : Int) (l : Line) :
    (f.scale k).val l = k*f.val l := by
  simp [Lin3.scale,Lin3.val,Int.mul_add,Int.mul_assoc]

def Lin3.mass (f : Lin3) : Nat :=
  f.x.natAbs+f.y.natAbs+f.g.natAbs+f.c.natAbs

def proportional (f h : Lin3) : Bool :=
  decide (0 < f.mass ∧ f.scale (h.mass:Int)=h.scale (f.mass:Int))

theorem proportional_sound {f h : Lin3} {l : Line}
    (hc : proportional f h = true) (hf : 0≤f.val l) :
    0≤h.val l := by
  obtain ⟨hm,he⟩ := of_decide_eq_true hc
  have hv := congrArg (fun g : Lin3 => g.val l) he
  rw [scale_val,scale_val] at hv
  have hp := Int.mul_nonneg (show 0≤(h.mass:Int) by omega) hf
  rw [hv,Int.mul_comm] at hp
  exact Int.nonneg_of_mul_nonneg_left hp (by omega)

def Lin3.pull (f : Lin3) (t : Tr) : Lin3 :=
  ⟨f.x+f.y*t.x,f.y*t.y,f.g*t.y,f.c+f.x*t.ds+f.y*t.c+f.g*t.x⟩

def Lin3.pullShift (f : Lin3) (j : Nat) : Lin3 :=
  ⟨f.x,f.y,f.g+f.y*(4*(j:Int)),f.c+f.x*(4*(j:Int))⟩

def Lin3.atGuard (f : Lin) (j : Nat) : Lin3 :=
  ⟨f.x,f.y,f.y*(4*(j:Int)),f.c+f.x*(4*(j:Int))⟩

theorem pull_val (f : Lin3) (t : Tr) (l : Line) :
    (f.pull t).val l=f.val (l.map t) := by
  simp [Lin3.pull,Lin3.val,Line.map,Tr.app,Int.add_mul,Int.mul_add,Int.mul_assoc]
  ac_rfl

theorem pull_shift_val (f : Lin3) (l : Line) (j : Nat) :
    (f.pullShift j).val l=f.val (shift l j) := by
  simp [Lin3.pullShift,Lin3.val,shift,Line.at,advance,Int.add_mul,Int.mul_add,Int.mul_assoc]
  ac_rfl

theorem at_guard_val (f : Lin) (l : Line) (j : Nat) :
    (Lin3.atGuard f j).val l=f.val (l.at j) := by
  simp [Lin3.atGuard,Lin3.val,Lin.val,Line.at,advance,Int.add_mul,Int.mul_add,Int.mul_assoc]
  ac_rfl

structure Box3 where
  q : Int
  sl : Int
  sh : Int
  bl : Int
  bh : Int
  gl : Int
  gh : Int
  deriving Repr, DecidableEq

def Box3.lines (b : Box3) : List Lin3 :=
  [⟨b.q,0,-b.sl,0⟩,⟨-b.q,0,b.sh,0⟩,
   ⟨0,b.q,-b.bl,0⟩,⟨0,-b.q,b.bh,0⟩,
   ⟨0,0,1,-b.gl⟩,⟨0,0,-1,b.gh⟩]

def Box3.Holds (b : Box3) (l : Line) : Prop :=
  0<b.q ∧ ∀ f ∈ b.lines, 0≤f.val l

def Box3.corner (b : Box3) (f : Lin3) : Int :=
  f.x*(if 0≤f.x then b.sl else b.sh)+
    f.y*(if 0≤f.y then b.bl else b.bh)+f.g*b.q

def Box3.check (b : Box3) (f : Lin3) : Bool :=
  let v := b.corner f
  decide (0≤v*(if 0≤v then b.gl else b.gh)+f.c*b.q)

theorem box_sound {b : Box3} {f : Lin3} {l : Line}
    (hb : b.Holds l) (hc : b.check f = true) :
    0≤f.val l := by
  obtain ⟨hq,hl⟩ := hb
  have h1 := hl ⟨b.q,0,-b.sl,0⟩ (by simp [Box3.lines])
  have h2 := hl ⟨-b.q,0,b.sh,0⟩ (by simp [Box3.lines])
  have h3 := hl ⟨0,b.q,-b.bl,0⟩ (by simp [Box3.lines])
  have h4 := hl ⟨0,-b.q,b.bh,0⟩ (by simp [Box3.lines])
  have h5 := hl ⟨0,0,1,-b.gl⟩ (by simp [Box3.lines])
  have h6 := hl ⟨0,0,-1,b.gh⟩ (by simp [Box3.lines])
  simp [Lin3.val,Int.neg_mul] at h1 h2 h3 h4 h5 h6
  let sw := if 0≤f.x then b.sl else b.sh
  let bw := if 0≤f.y then b.bl else b.bh
  have hs : f.x*(sw*l.slope) ≤ f.x*(b.q*l.base.s) := by
    unfold sw
    split
    next hx => exact Int.mul_le_mul_of_nonneg_left (by omega) hx
    next hx => exact Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
  have ht : f.y*(bw*l.slope) ≤ f.y*(b.q*l.base.b) := by
    unfold bw
    split
    next hy => exact Int.mul_le_mul_of_nonneg_left (by omega) hy
    next hy => exact Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
  have hv : b.corner f = f.x*sw+f.y*bw+f.g*b.q := rfl
  have hleft : b.corner f*l.slope+f.c*b.q ≤ b.q*f.val l := by
    rw [hv]
    simp only [Int.add_mul,Lin3.val,Int.mul_add,Int.mul_assoc]
    have e1 : f.x*(b.q*l.base.s)=b.q*(f.x*l.base.s) := by ac_rfl
    have e2 : f.y*(b.q*l.base.b)=b.q*(f.y*l.base.b) := by ac_rfl
    have e3 : f.g*(b.q*l.slope)=b.q*(f.g*l.slope) := by ac_rfl
    have e4 : f.c*b.q=b.q*f.c := by ac_rfl
    rw [e1] at hs
    rw [e2] at ht
    rw [e3,e4]
    omega
  have hcorner := of_decide_eq_true hc
  change 0≤b.corner f*(if 0≤b.corner f then b.gl else b.gh)+f.c*b.q at hcorner
  have hp : b.corner f*(if 0≤b.corner f then b.gl else b.gh) ≤ b.corner f*l.slope := by
    split
    next h => exact Int.mul_le_mul_of_nonneg_left (by omega) h
    next h => exact Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
  have hh : 0≤b.q*f.val l := by omega
  rw [Int.mul_comm] at hh
  exact Int.nonneg_of_mul_nonneg_left hh hq

/-- Eliminate b using nonnegative cross-multipliers. If the box proves
    the rank/slope residual, one retained half-plane implies another. -/
def Lin3.sub (f h : Lin3) : Lin3 :=
  ⟨f.x-h.x,f.y-h.y,f.g-h.g,f.c-h.c⟩

theorem sub_val (f h : Lin3) (l : Line) :
    (f.sub h).val l=f.val l-h.val l := by
  simp [Lin3.sub,Lin3.val,Int.sub_mul]
  omega

def dominanceCheck (b : Box3) (f h : Lin3) : Bool :=
  decide (0<f.y.natAbs) &&
    b.check ((h.scale (f.y.natAbs:Int)).sub (f.scale (h.y.natAbs:Int)))

theorem dominance_sound {b : Box3} {f h : Lin3} {l : Line}
    (hb : b.Holds l) (hc : dominanceCheck b f h = true)
    (hf : 0≤f.val l) : 0≤h.val l := by
  obtain ⟨hn,hc'⟩ := Bool.and_eq_true_iff.mp hc
  have hn' := of_decide_eq_true hn
  have he := box_sound hb hc'
  rw [sub_val,scale_val,scale_val] at he
  have hp := Int.mul_nonneg (show 0≤(h.y.natAbs:Int) by omega) hf
  have hq : 0≤(f.y.natAbs:Int)*h.val l := by omega
  rw [Int.mul_comm] at hq
  exact Int.nonneg_of_mul_nonneg_left hq (by omega)

structure Poly where
  box : Box3
  rs : Int
  rb : Int
  extra : List Lin3
  deriving Repr, DecidableEq

def Poly.residue (r : Poly) : Point := ⟨r.rs,r.rb⟩
def Poly.lines (r : Poly) : List Lin3 := r.box.lines ++ r.extra

def Poly.Holds (r : Poly) (l : Line) : Prop :=
  0<r.box.q ∧ l.base.s%4=r.rs ∧ l.base.b%4=r.rb ∧
  ∀ f ∈ r.lines, 0≤f.val l

def Poly.mem (r : Poly) (l : Line) : Bool :=
  decide (0<r.box.q ∧ l.base.s%4=r.rs ∧ l.base.b%4=r.rb) &&
    r.lines.all (fun f => decide (0≤f.val l))

theorem mem_sound {r : Poly} {l : Line} (h : r.mem l = true) :
    r.Holds l := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hq,hs,hb⟩ := of_decide_eq_true h0
  exact ⟨hq,hs,hb,fun f hf => of_decide_eq_true (List.all_eq_true.mp h1 f hf)⟩

def Poly.entails (r : Poly) (f : Lin3) : Bool :=
  r.box.check f || r.lines.any (fun h => proportional h f || dominanceCheck r.box h f)

theorem entails_sound {r : Poly} {l : Line} {f : Lin3}
    (h : r.entails f = true) (hr : r.Holds l) : 0≤f.val l := by
  obtain ⟨hq,_,_,hl⟩ := hr
  rcases Bool.or_eq_true_iff.mp h with hc | hc
  · exact box_sound ⟨hq,fun g hg => hl g (List.mem_append_left _ hg)⟩ hc
  · obtain ⟨g,hg,hc⟩ := List.any_eq_true.mp hc
    rcases Bool.or_eq_true_iff.mp hc with hp | hd
    · exact proportional_sound hp (hl g hg)
    · exact dominance_sound ⟨hq,fun k hk => hl k (List.mem_append_left _ hk)⟩ hd (hl g hg)

theorem residue_mod {r : Poly} {l : Line} (hr : r.Holds l) :
    l.base.s%4=r.residue.s%4 ∧ l.base.b%4=r.residue.b%4 := by
  obtain ⟨_,hs,hb,_⟩ := hr
  simp [Poly.residue,←hs,←hb]

def Poly.shiftCheck (r t : Poly) (j : Nat) : Bool :=
  decide (0<t.box.q ∧ r.rs=t.rs ∧ r.rb=t.rb) &&
    t.lines.all (fun f => r.entails (f.pullShift j))

theorem shift_sound {r t : Poly} {l : Line} {j : Nat}
    (h : r.shiftCheck t j = true) (hr : r.Holds l) :
    t.Holds (shift l j) := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hq,hs,hb⟩ := of_decide_eq_true h0
  obtain ⟨hms,hmb⟩ := line_mod l j
  refine ⟨hq,?_,?_,?_⟩
  · exact hms.trans (hr.2.1.trans hs)
  · exact hmb.trans (hr.2.2.1.trans hb)
  · intro f hf
    have hp := entails_sound (List.all_eq_true.mp h1 f hf) hr
    rwa [pull_shift_val] at hp

def Poly.imageCheck (r t : Poly) (tr : Tr) : Bool :=
  let z := tr.app r.residue
  decide (0<t.box.q ∧ z.s%4=t.rs ∧ z.b%4=t.rb) &&
    t.lines.all (fun f => r.entails (f.pull tr))

theorem image_sound {r t : Poly} {l : Line} {tr : Tr}
    (h : r.imageCheck t tr = true) (hr : r.Holds l) :
    t.Holds (l.map tr) := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hq,hs,hb⟩ := of_decide_eq_true h0
  obtain ⟨hms,hmb⟩ := residue_mod hr
  obtain ⟨hS,hB⟩ := tr_mod4 tr l.base r.residue hms hmb
  refine ⟨hq,hS.trans hs,hB.trans hb,?_⟩
  intro f hf
  have hp := entails_sound (List.all_eq_true.mp h1 f hf) hr
  rwa [pull_val] at hp

def Poly.guardCheck (r : Poly) (n : Nat) (f : Lin) : Bool :=
  r.entails (Lin3.atGuard f 0) && r.entails (Lin3.atGuard f n)

theorem guard_sound {r : Poly} {l : Line} {n : Nat} {f : Lin}
    (h : r.guardCheck n f = true) (hr : r.Holds l) :
    lineGuard l n f = true := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  have hp := entails_sound h0 hr
  have ht := entails_sound h1 hr
  rw [at_guard_val,line_at_zero] at hp
  rw [at_guard_val] at ht
  exact decide_eq_true ⟨hp,ht⟩

def Poly.letterCheck (r : Poly) (n : Nat) (a : Letter) : Bool :=
  a.need.all (r.guardCheck n) && a.mods.all (fun g => g.check r.residue)

theorem letter_check_sound {r : Poly} {l : Line} {n : Nat} {a : Letter}
    (h : r.letterCheck n a = true) (hr : r.Holds l) :
    lineLetter l n a = true := by
  obtain ⟨hg,hm⟩ := Bool.and_eq_true_iff.mp h
  unfold lineLetter
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact List.all_eq_true.mpr (fun f hf => guard_sound (List.all_eq_true.mp hg f hf) hr)
  · apply List.all_eq_true.mpr
    intro g hg
    obtain ⟨hs,hb⟩ := residue_mod hr
    have hc := cong_transfer hs hb (cong_check_sound (List.all_eq_true.mp hm g hg))
    cases g <;> simpa [Cong.Holds,Cong.check] using hc

#print axioms dominance_sound
#print axioms box_sound
#print axioms entails_sound
#print axioms shift_sound
#print axioms image_sound
#print axioms letter_check_sound
end H272Guard3
