import H272RegionBlocks

namespace H272Region

def advance (p : Point) (ds db : Int) (j : Nat) : Point :=
  ⟨p.s+ds*(j:Int),p.b+db*(j:Int)⟩

@[simp] theorem advance_zero (p : Point) (ds db : Int) : advance p ds db 0 = p := by
  rcases p with ⟨s,b⟩
  simp [advance]

theorem advance_succ (p : Point) (ds db : Int) (j : Nat) :
    advance p ds db (j+1) = (Tr.shift ds db).app (advance p ds db j) := by
  simp [advance,Tr.shift,Tr.app,Int.natCast_add,Int.mul_add]
  constructor <;> omega

theorem advance_shift (p : Point) (ds db : Int) (j : Nat) :
    advance p ds db j = (Tr.shift (ds*(j:Int)) (db*(j:Int))).app p := by
  simp [advance,Tr.shift,Tr.app]

theorem lin_advance (f : Lin) (p : Point) (ds db : Int) (j : Nat) :
    f.val (advance p ds db j) = f.val p+(f.x*ds+f.y*db)*(j:Int) := by
  simp [Lin.val,advance,Int.mul_add,Int.add_mul,Int.mul_assoc]
  omega

/-- The same affine guard at both endpoints certifies every lattice point
    of the whole progression, not merely its sampled repetitions. -/
theorem nonneg_between {f : Lin} {p : Point} {ds db : Int} {n j : Nat}
    (hj : j ≤ n) (h0 : 0 ≤ f.val p) (hn : 0 ≤ f.val (advance p ds db n)) :
    0 ≤ f.val (advance p ds db j) := by
  rw [lin_advance] at hn ⊢
  by_cases hx : 0 ≤ f.x*ds+f.y*db
  · have hp := Int.mul_nonneg hx (show 0 ≤ (j:Int) by omega)
    omega
  · have hp := Int.mul_le_mul_of_nonpos_left (show f.x*ds+f.y*db ≤ 0 by omega)
      (show (j:Int) ≤ n by omega)
    omega

theorem eq_between {f : Lin} {p : Point} {ds db : Int} {n j : Nat}
    (hj : j ≤ n) (h0 : f.val p = 0) (hn : f.val (advance p ds db n) = 0) :
    f.val (advance p ds db j) = 0 := by
  have h1 := nonneg_between (f:=f) (p:=p) (ds:=ds) (db:=db) hj (by omega) (by omega)
  have h2 := nonneg_between (f:=f.neg) (p:=p) (ds:=ds) (db:=db) hj
    (by simp [h0]) (by simp [hn])
  simp only [neg_val] at h2
  omega

theorem advance_mod (p : Point) (ds db : Int) (j : Nat)
    (hs : ds%4=0) (hb : db%4=0) :
    (advance p ds db j).s%4=p.s%4 ∧ (advance p ds db j).b%4=p.b%4 := by
  simp only [advance]
  constructor
  · rw [Int.add_emod p.s (ds*(j:Int)),Int.mul_emod ds (j:Int),hs]
    simp
  · rw [Int.add_emod p.b (db*(j:Int)),Int.mul_emod db (j:Int),hb]
    simp

theorem holds_between {r : Region} {p : Point} {ds db : Int} {n j : Nat}
    (hs : ds%4=0) (hb : db%4=0) (hj : j ≤ n)
    (h0 : r.Holds p) (hn : r.Holds (advance p ds db n)) :
    r.Holds (advance p ds db j) := by
  have hlo := nonneg_between (f:=⟨1,0,-r.lo⟩) (p:=p) (ds:=ds) (db:=db) hj
    (by have h := h0.1; simp [Lin.val]; omega)
    (by have h := hn.1; simp [Lin.val]; omega)
  have hhi := nonneg_between (f:=⟨-1,0,r.hi⟩) (p:=p) (ds:=ds) (db:=db) hj
    (by have h := h0.2.1; simp [Lin.val]; omega)
    (by have h := hn.2.1; simp [Lin.val]; omega)
  have hmod := advance_mod p ds db j hs hb
  refine ⟨?_,?_,hmod.1.trans h0.2.2.1,hmod.2.trans h0.2.2.2.1,?_⟩
  · simp [Lin.val] at hlo; omega
  · simp [Lin.val] at hhi; omega
  · intro f hf
    exact nonneg_between hj (h0.2.2.2.2 f hf) (hn.2.2.2.2 f hf)

def shiftDiff (t : Tr) (db : Int) : Lin := ⟨t.x,t.y-1,t.c-db⟩

theorem shiftDiff_val (t : Tr) (db : Int) (p : Point) :
    (shiftDiff t db).val p = (t.app p).b-(p.b+db) := by
  simp [shiftDiff,Lin.val,Tr.app,Int.sub_mul]
  omega

theorem shift_eq {t : Tr} {db : Int} {p : Point}
    (h : (shiftDiff t db).val p=0) :
    t.app p = (Tr.shift t.ds db).app p := by
  rw [shiftDiff_val] at h
  simp [Tr.app,Tr.shift] at h ⊢
  omega

theorem shift_eq_iff (t : Tr) (db : Int) (p : Point) :
    t.app p = (Tr.shift t.ds db).app p ↔ (shiftDiff t db).val p=0 := by
  constructor
  · intro h
    rw [shiftDiff_val,h]
    simp [Tr.app,Tr.shift]
  · exact shift_eq

/-- A table entry may describe an affine (not necessarily translation)
    map. A repeated use is sound when its two endpoint applications
    agree with the proposed translation and all guards hold there. -/
theorem repeat_from_ends {f : Summary} (hf : f.Sound)
    {p : Point} {db : Int} {n : Nat}
    (hs : f.map.ds%4=0) (hb : db%4=0)
    (h0 : f.dom.Holds p)
    (hn : f.dom.Holds (advance p f.map.ds db (n-1)))
    (e0 : (shiftDiff f.map db).val p=0)
    (en : (shiftDiff f.map db).val (advance p f.map.ds db (n-1))=0) :
    Rch p (advance p f.map.ds db n) := by
  have rounds (j : Nat) (hj : j < n) :
      Rch (advance p f.map.ds db j) (advance p f.map.ds db (j+1)) := by
    have hdom := holds_between hs hb (show j ≤ n-1 by omega) h0 hn
    have he := eq_between (show j ≤ n-1 by omega) e0 en
    have hstep := hf _ hdom
    rw [shift_eq he,←advance_succ] at hstep
    exact hstep
  have all (j : Nat) (hj : j ≤ n) : Rch p (advance p f.map.ds db j) := by
    induction j with
    | zero => simpa using rch_refl p
    | succ j ih => exact rch_trans (ih (by omega)) (rounds j (by omega))
  exact all n (by omega)

/-- Concrete point application: repeat without expanding the macro word
    or even iterating its count. -/
def applyN (f : Summary) (p : Point) (n : Nat) (db : Int) : Option Point :=
  if n=0 then some p
  else if n=1 then if f.dom.mem p then some (f.map.app p) else none
  else
    let last := advance p f.map.ds db (n-1)
    if decide (f.map.ds%4=0 ∧ db%4=0) &&
       f.dom.mem p && f.dom.mem last &&
       decide ((shiftDiff f.map db).val p=0 ∧ (shiftDiff f.map db).val last=0)
    then some (advance p f.map.ds db n) else none

theorem applyN_sound {f : Summary} (hf : f.Sound) {p q : Point} {n : Nat} {db : Int}
    (h : applyN f p n db = some q) : Rch p q := by
  unfold applyN at h
  split at h
  · cases h; exact rch_refl p
  · split at h
    · split at h
      next hm => cases h; exact hf p (mem_sound hm)
      next => contradiction
    · dsimp only at h
      split at h
      next hc =>
        cases h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
        exact repeat_from_ends hf hc.1.1.1.1 hc.1.1.1.2
          (mem_sound hc.1.1.2) (mem_sound hc.1.2) hc.2.1 hc.2.2
      next => contradiction

def eqCheck (r : Region) (f : Lin) : Bool := entails r f && entails r f.neg

theorem eqCheck_sound {r : Region} {f : Lin} {p : Point}
    (h : eqCheck r f = true) (hp : r.Holds p) : f.val p=0 := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have h1' := entails_sound h1 hp
  have h2' := entails_sound h2 hp
  rw [neg_val] at h2'
  omega

/-- Nested repetition, certified over a whole proposed input region.
    This is distinct from repeating a word at one concrete point. -/
def loop (r : Region) (f : Summary) (n : Nat) (db : Int) : Option Summary :=
  if n=0 then some ⟨r,Tr.id⟩
  else if n=1 then if imageCheck r Tr.id f.dom then some ⟨r,f.map⟩ else none
  else
    let t := Tr.shift (f.map.ds*((n-1:Nat):Int)) (db*((n-1:Nat):Int))
    let g := shiftDiff f.map db
    if decide (f.map.ds%4=0 ∧ db%4=0) &&
      imageCheck r Tr.id f.dom && imageCheck r t f.dom &&
      eqCheck r g && eqCheck r (g.pull t)
    then some ⟨r,Tr.shift (f.map.ds*(n:Int)) (db*(n:Int))⟩ else none

theorem loop_sound {r : Region} {f t : Summary} {n : Nat} {db : Int}
    (hf : f.Sound) (h : loop r f n db = some t) : t.Sound := by
  unfold loop at h
  split at h
  · cases h
    intro p _
    simpa using rch_refl p
  · split at h
    · split at h
      next hc =>
        cases h
        intro p hp
        have hr := image_sound hc hp
        rw [app_id] at hr
        exact hf p hr
      next => contradiction
    · dsimp only at h
      split at h
      next hc =>
        cases h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
        intro p hp
        have h0 := image_sound hc.1.1.1.2 hp
        rw [app_id] at h0
        have hn := image_sound hc.1.1.2 hp
        rw [←advance_shift] at hn
        have e0 := eqCheck_sound hc.1.2 hp
        have en := eqCheck_sound hc.2 hp
        rw [pull_val,←advance_shift] at en
        rw [←advance_shift]
        exact repeat_from_ends hf hc.1.1.1.1.1 hc.1.1.1.1.2 h0 hn e0 en
      next => contradiction

#print axioms holds_between
#print axioms repeat_from_ends
#print axioms applyN_sound
#print axioms loop_sound
end H272Region
