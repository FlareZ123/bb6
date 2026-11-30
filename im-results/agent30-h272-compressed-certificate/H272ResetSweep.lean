import H272ResetLine

namespace H272Region

def resetPoint (a s : Int) : Point := ⟨s,s-a⟩

structure ResetSummary where
  fromA : Int
  toA : Int
  lo : Int
  hi : Int
  ds : Int
  deriving Repr, DecidableEq

def ResetSummary.Dom (r : ResetSummary) (s : Int) : Prop :=
  r.lo≤s ∧ s≤r.hi ∧ s%4=r.lo%4

def ResetSummary.Sound (r : ResetSummary) : Prop :=
  ∀ s, r.Dom s → Rch (resetPoint r.fromA s) (resetPoint r.toA (s+r.ds))

instance (r : ResetSummary) (s : Int) : Decidable (r.Dom s) := by
  unfold ResetSummary.Dom
  infer_instance

def ResetSummary.mem (r : ResetSummary) (s : Int) : Bool :=
  decide (r.Dom s)

def resetLine (a s : Int) : Line := ⟨resetPoint a s,1⟩

theorem reset_line_at (a s : Int) (j : Nat) :
    (resetLine a s).at j = resetPoint a (s+4*(j:Int)) := by
  simp [resetLine,Line.at,advance,resetPoint]
  omega

/-- Check a source word once, on the entire reset interval.
    The end line must be another reset line, with the advertised rank change. -/
def sweepCheck (r : ResetSummary) (w : List ROp) : Bool :=
  lineWord ((r.hi-r.lo)/4).toNat (resetLine r.fromA r.lo) w ==
    some (resetLine r.toA (r.lo+r.ds))

theorem sweep_sound {r : ResetSummary} {w : List ROp}
    (h : sweepCheck r w = true) : r.Sound := by
  have he := beq_iff_eq.mp h
  intro s hs
  obtain ⟨hl,hh,hm⟩ := hs
  let j := ((s-r.lo)/4).toNat
  have hj : j ≤ ((r.hi-r.lo)/4).toNat := by dsimp [j]; omega
  have hs' : s=r.lo+4*(j:Int) := by dsimp [j]; omega
  have hp := line_word_sound he hj
  rw [reset_line_at,reset_line_at] at hp
  rw [←hs',show r.lo+r.ds+4*(j:Int)=s+r.ds by omega] at hp
  exact hp

/-- Containment of one reset interval in another with a rank shift. -/
def resetContain (r f : ResetSummary) (d : Int) : Bool :=
  decide (f.lo≤r.lo+d ∧ r.hi+d≤f.hi ∧ (r.lo+d)%4=f.lo%4)

theorem reset_contain_sound {r f : ResetSummary} {d s : Int}
    (h : resetContain r f d = true) (hs : r.Dom s) : f.Dom (s+d) := by
  obtain ⟨hl,hh,hm⟩ := of_decide_eq_true h
  obtain ⟨hl',hh',hm'⟩ := hs
  refine ⟨by omega,by omega,?_⟩
  rw [Int.add_emod s d,hm',←Int.add_emod]
  exact hm

def resetJoin (r f g : ResetSummary) : Bool :=
  decide (r.fromA=f.fromA ∧ f.toA=g.fromA ∧ r.toA=g.toA ∧ r.ds=f.ds+g.ds) &&
    resetContain r f 0 && resetContain r g f.ds

theorem reset_join_sound {r f g : ResetSummary}
    (hf : f.Sound) (hg : g.Sound) (h : resetJoin r f g = true) : r.Sound := by
  simp only [resetJoin,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨e1,e2,e3,e4⟩,h1⟩,h2⟩ := h
  intro s hs
  have hfd := reset_contain_sound h1 hs
  rw [Int.add_zero] at hfd
  have hgd := reset_contain_sound h2 hs
  have hp := hf s hfd
  have hq := hg (s+f.ds) hgd
  rw [e1,e3,e4]
  rw [e2] at hp
  rw [Int.add_assoc] at hq
  exact rch_trans hp hq

/-- Repeat a reset sweep of constant rank stride without replaying it. -/
theorem reset_repeat {r : ResetSummary} (hr : r.Sound) {s : Int} {n : Nat}
    (ha : r.fromA=r.toA) (hd : 0≤r.ds) (hm : r.ds%4=0)
    (h0 : r.Dom s) (hn : r.Dom (s+r.ds*((n-1:Nat):Int))) :
    Rch (resetPoint r.fromA s) (resetPoint r.fromA (s+r.ds*(n:Int))) := by
  have rounds (j : Nat) (hj : j<n) :
      Rch (resetPoint r.fromA (s+r.ds*(j:Int)))
          (resetPoint r.fromA (s+r.ds*((j+1:Nat):Int))) := by
    have hj' : (j:Int)≤((n-1:Nat):Int) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hj' hd
    have hpos := Int.mul_nonneg hd (show 0≤(j:Int) by omega)
    have hmod : (s+r.ds*(j:Int))%4=s%4 := by
      rw [Int.add_emod s _,Int.mul_emod r.ds _,hm]
      simp
    have hh : r.Dom (s+r.ds*(j:Int)) :=
      ⟨by have h:=h0.1; omega,by have h:=hn.2.1; omega,hmod.trans h0.2.2⟩
    have hp := hr _ hh
    rw [←ha] at hp
    simpa [Int.natCast_add,Int.mul_add,Int.add_assoc] using hp
  have all (j : Nat) (hj : j≤n) :
      Rch (resetPoint r.fromA s) (resetPoint r.fromA (s+r.ds*(j:Int))) := by
    induction j with
    | zero => simpa using rch_refl _
    | succ j ih => exact rch_trans (ih (by omega)) (rounds j (by omega))
  exact all n (by omega)

def resetLoop (r f : ResetSummary) (n : Nat) : Bool :=
  decide (r.fromA=f.fromA ∧ f.fromA=f.toA ∧ r.toA=r.fromA ∧
    0≤f.ds ∧ f.ds%4=0 ∧ r.ds=f.ds*(n:Int)) &&
  resetContain r f 0 && resetContain r f (f.ds*((n-1:Nat):Int))

theorem reset_loop_sound {r f : ResetSummary} {n : Nat}
    (hf : f.Sound) (h : resetLoop r f n = true) : r.Sound := by
  simp only [resetLoop,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1,h2,h3,h4,h5,h6⟩,h7⟩,h8⟩ := h
  intro s hs
  have h0 := reset_contain_sound h7 hs
  rw [Int.add_zero] at h0
  have hn := reset_contain_sound h8 hs
  have hr := reset_repeat hf h2 h4 h5 h0 hn
  rw [h3,h1,h6]
  exact hr

/-- Single point use: the output endpoint is not inferred from an unchecked hint. -/
def resetUse (r : ResetSummary) (a s c t : Int) (n : Nat) : Bool :=
  if n=1 then decide (a=r.fromA ∧ c=r.toA ∧ t=s+r.ds) && r.mem s
  else decide (a=r.fromA ∧ c=a ∧ r.fromA=r.toA ∧
      0≤r.ds ∧ r.ds%4=0 ∧ t=s+r.ds*(n:Int)) &&
    r.mem s && r.mem (s+r.ds*((n-1:Nat):Int))

theorem reset_use_sound {r : ResetSummary} {a s c t : Int} {n : Nat}
    (hr : r.Sound) (h : resetUse r a s c t n = true) :
    Rch (resetPoint a s) (resetPoint c t) := by
  unfold resetUse at h
  split at h
  · simp only [Bool.and_eq_true,decide_eq_true_eq,ResetSummary.mem] at h
    obtain ⟨⟨h1,h2,h3⟩,h4⟩ := h
    rw [h1,h2,h3]
    exact hr s h4
  · simp only [Bool.and_eq_true,decide_eq_true_eq,ResetSummary.mem] at h
    obtain ⟨⟨⟨h1,h2,h3,h4,h5,h6⟩,h7⟩,h8⟩ := h
    rw [h2,h1,h6]
    exact reset_repeat hr h3 h4 h5 h7 h8

#print axioms sweep_sound
#print axioms reset_join_sound
#print axioms reset_loop_sound
#print axioms reset_use_sound
end H272Region
