import H272Guard3

/- Each action is checked directly against the parent region, including its
   absolute offset. This avoids constructing intermediate conjunctions of
   guard predicates or rechecking a child proof at its new position. -/
namespace H272ContApply
open H272Region H272Continuation H272Guard3

def letterAtCheck (r : Poly) (off n : Nat) (a : Letter) : Bool :=
  a.need.all (fun f =>
    r.entails (Lin3.atGuard f off) && r.entails (Lin3.atGuard f (off+n))) &&
  a.mods.all (fun g => g.check r.residue)

theorem letter_at_sound {r : Poly} {l : Line} {off n : Nat} {a : Letter}
    (h : letterAtCheck r off n a = true) (hr : r.Holds l) :
    lineLetter (shift l off) n a = true := by
  obtain ⟨hg,hm⟩ := Bool.and_eq_true_iff.mp h
  unfold lineLetter
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro f hf
    obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hg f hf)
    have h₀ := entails_sound h0 hr
    have h₁ := entails_sound h1 hr
    rw [at_guard_val] at h₀ h₁
    exact decide_eq_true ⟨h₀,by rwa [shift_at]⟩
  · apply List.all_eq_true.mpr
    intro g hg
    obtain ⟨hs,hb⟩ := H272Guard3.residue_mod hr
    obtain ⟨hs',hb'⟩ := line_mod l off
    have hc := cong_transfer (hs'.trans hs) (hb'.trans hb)
      (cong_check_sound (List.all_eq_true.mp hm g hg))
    cases g <;> simpa [Cong.Holds,Cong.check,shift,decide_eq_true_eq] using hc

def imageAtCheck (r t : Poly) (off : Nat) (tr : Tr) : Bool :=
  let z := tr.app r.residue
  decide (0<t.box.q ∧ z.s%4=t.rs ∧ z.b%4=t.rb) &&
    t.lines.all (fun f => r.entails ((f.pull tr).pullShift off))

theorem image_at_sound {r t : Poly} {l : Line} {off : Nat} {tr : Tr}
    (h : imageAtCheck r t off tr = true) (hr : r.Holds l) :
    t.Holds ((shift l off).map tr) := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hq,hs,hb⟩ := of_decide_eq_true h0
  obtain ⟨hms,hmb⟩ := H272Guard3.residue_mod hr
  obtain ⟨hs',hb'⟩ := line_mod l off
  obtain ⟨hS,hB⟩ := tr_mod4 tr (l.at off) r.residue (hs'.trans hms) (hb'.trans hmb)
  refine ⟨hq,hS.trans hs,hB.trans hb,?_⟩
  intro f hf
  have hp := entails_sound (List.all_eq_true.mp h1 f hf) hr
  rwa [pull_shift_val,H272Guard3.pull_val] at hp

theorem detour_shift_optional {z B ds res A a : Int} {off : Nat}
    (hd : Detour z B ds res A) (ha : a<0 ∨ 4*(off:Int)+a≤A) :
    Detour z (B+4*(off:Int)) ds res a := by
  rcases ha with h | h
  · intro y hy hy' hr
    omega
  · exact detour_shift hd h

theorem cont_at {R : Line → Prop} {z B c ds res A a : Int}
    {l : Line} {N n off j : Nat}
    (h : Cont R z c ds res n j a) (hc : l.base.s=B+c)
    (hr : R (shift l off)) (hp : Prefix z B l N) (hd : Detour z B ds res A)
    (hn : off+n≤N) (ha : a<0 ∨ 4*(off:Int)+a≤A) :
    Rch (resetPoint z (B+4*(off:Int))) (resetPoint z (B+4*((off+j:Nat):Int))) := by
  have hs : (shift l off).base.s=B+4*(off:Int)+c := by
    simp [shift,Line.at,advance]
    omega
  have ht := h (B+4*(off:Int)) (shift l off) hs hr
    (prefix_shift hp hn) (detour_shift_optional hd ha)
  simpa [Int.natCast_add,Int.mul_add,Int.add_assoc] using ht

theorem child_at {r t : Poly} {z B c ds res A alt : Int}
    {l : Line} {N n off j : Nat} {a : Letter}
    (h : Cont t.Holds z (c+a.map.ds) ds res n j alt)
    (hg : letterAtCheck r off n a = true)
    (hi : imageAtCheck r t off a.map = true)
    (hn : off+n≤N) (ha : alt<0 ∨ 4*(off:Int)+alt≤A)
    (hc : l.base.s=B+c) (hr : r.Holds l)
    (hp : Prefix z B l N) (hd : Detour z B ds res A) :
    Rch (resetPoint z (B+4*(off:Int))) (resetPoint z (B+4*((off+j:Nat):Int))) := by
  have h' : Cont (fun l' => lineLetter l' n a=true ∧ t.Holds (l'.map a.map))
      z c ds res n j alt :=
    cont_child (op := .one a) h (fun l' hl => hl)
  exact cont_at h' hc ⟨letter_at_sound hg hr,image_at_sound hi hr⟩ hp hd hn ha

theorem same_at {r : Poly} {z B c ds res A : Int}
    {l : Line} {N off d q : Nat} {a : Letter}
    (ht : terminalType a = some z)
    (hcost : c+a.map.ds=4*(d:Int))
    (hg : letterAtCheck r off ((q-1)*d) a = true)
    (hn : off+(q-1)*d≤N)
    (hc : l.base.s=B+c) (hr : r.Holds l)
    (hp : Prefix z B l N) (hd : Detour z B ds res A) :
    Rch (resetPoint z (B+4*(off:Int))) (resetPoint z (B+4*((off+q*d:Nat):Int))) := by
  have h : Cont (fun l' => lineLetter l' ((q-1)*d) a=true)
      z c ds res ((q-1)*d) (q*d) (-1) :=
    cont_stop_same ht hcost (Nat.le_refl _) (fun _ h => h)
  exact cont_at h hc (letter_at_sound hg hr) hp hd hn (Or.inl (by decide))

theorem alt_at {r : Poly} {z B c ds res A : Int}
    {l : Line} {N off d q : Nat} {a : Letter}
    (ht : terminalType a = some (28-z))
    (hcost : c+a.map.ds+ds=4*(d:Int))
    (hdelta : 0≤c+a.map.ds)
    (hres : (c+a.map.ds)%4=res)
    (hg : letterAtCheck r off ((q-1)*d) a = true)
    (hn : off+(q-1)*d≤N)
    (ha : 4*(off:Int)+c+a.map.ds+4*(((q-1)*d:Nat):Int)≤A)
    (hc : l.base.s=B+c) (hr : r.Holds l)
    (hp : Prefix z B l N) (hd : Detour z B ds res A) :
    Rch (resetPoint z (B+4*(off:Int))) (resetPoint z (B+4*((off+q*d:Nat):Int))) := by
  let alt := c+a.map.ds+4*(((q-1)*d:Nat):Int)
  have h : Cont (fun l' => lineLetter l' ((q-1)*d) a=true)
      z c ds res ((q-1)*d) (q*d) alt :=
    cont_stop_alt ht hcost hdelta hres (Nat.le_refl _) (Int.le_refl _) (fun _ h => h)
  exact cont_at h hc (letter_at_sound hg hr) hp hd hn (Or.inr (by dsimp [alt]; omega))

/-- The receiving root need only supply a single sound interval detour;
    the proof does not replay the opposite reset sweep in each child. -/
def detourCheck (r : ResetSummary) (z B ds res hi : Int) : Bool :=
  decide (hi<0 ∨ (r.fromA=28-z ∧ r.toA=z ∧ r.ds=ds ∧
    0≤res ∧ res<4 ∧ r.lo≤B+res ∧ B+hi≤r.hi ∧ (B+res)%4=r.lo%4))

theorem detour_of_summary {r : ResetSummary} {z B ds res hi : Int}
    (hr : r.Sound) (hc : detourCheck r z B ds res hi = true) :
    Detour z B ds res hi := by
  intro y hy hh hm
  rcases of_decide_eq_true hc with hn | ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  · omega
  · have hdom : r.Dom (B+y) := ⟨by omega,by omega,by omega⟩
    have h := hr (B+y) hdom
    rwa [h1,h2,h3] at h

theorem no_detour {z B ds res hi : Int} (h : hi<0) :
    Detour z B ds res hi := by
  intro y hy hy' hr
  omega

#print axioms child_at
#print axioms same_at
#print axioms alt_at
#print axioms detour_of_summary
end H272ContApply
