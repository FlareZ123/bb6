import F126RunModel

namespace BB6.Agent26F126RunOrbit
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain
open BB6.Agent26F126RightPass BB6.Agent26F126LeftPass
open BB6.Agent26F126Section BB6.Agent26F126Normalized BB6.Agent26F126FreshBlocks
open BB6.Agent26F126HeadArithmetic BB6.Agent26F126RunModel

structure Word where
  u : Nat
  mode : Bool
  rs : Runs
  deriving DecidableEq, Repr

def render (w : Word) : List Bool := encode (tip w.u w.mode) w.rs

/-- Only the first pair is needed for the leading-run identity. The
    uninspected suffix stays shared rather than being revalidated at every
    section; the source scan itself checks every pair it actually crosses. -/
def proper : Runs → Bool
  | [] => true
  | (g,x)::_ => decide (0<g ∧ 0<x)

private theorem ones_add (a b : Nat) : ones (a+b)=ones a++ones b := by
  induction a with
  | zero => simp [ones,rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change true::ones (a+b)=(true::ones a)++ones b
    rw [ih]
    rfl

private theorem pair_ones (k : Nat) : rep pair k=ones (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,ih,show 2*(k+1)=2*k+2 by omega]; rfl

private theorem lead_ones (n : Nat) (L : List Bool) :
    lead (ones n++L)=n+lead L := by
  induction n with
  | zero => simp [ones,rep]
  | succ n ih =>
    change lead (true::(ones n++L))=n+1+lead L
    rw [lead,ih]
    omega

theorem lead_encode (y : Nat) (rs : Runs) (h : proper rs=true) :
    lead (encode y rs)=y := by
  rw [encode,lead_ones]
  cases rs with
  | nil => simp [tapeTail,lead]
  | cons gx rs =>
    rcases gx with ⟨g,x⟩
    cases g with
    | zero => simp [proper] at h
    | succ g => rfl

/-- Only compact natural-number computations occur in this ordinary evaluator. -/
def ordinary (w : Word) : Option (Nat × Runs) :=
  match scan w.mode (2*w.u-5) [] w.rs with
  | none => none
  | some t => if 0<t.y then some (right t.phase t.buf t.y t.rs) else none

theorem ordinary_sound (w : Word) (y : Nat) (rs : Runs)
    (hu : 4≤w.u) (h : ordinary w=some (y,rs)) :
    Section (render w) (encode y rs) := by
  unfold ordinary at h
  split at h
  next he => simp at h
  next t he =>
    split at h
    next ht =>
      have hr := right_sound t.phase t.buf t.y t.rs ht
        (left_atoms (scan_sound w.mode (2*w.u-5) [] w.rs t he)
          (by intro n hn; simp at hn; omega))
      have hl := scan_sound w.mode (2*w.u-5) [] w.rs t he
      have hres : right t.phase t.buf t.y t.rs=(y,rs) := Option.some.inj h
      rw [hres] at hr
      let k := w.u-4
      have hn : 2*w.u-5=2*k+3 := by dsimp [k]; omega
      rw [hn] at hl
      cases w with
      | mk u mode runs =>
        cases mode
        · have hi : render ⟨u,false,runs⟩=one4++rep pair k++tapeTail runs := by
            simp only [render,tip,Bool.false_eq_true,if_false,encode,pair_ones]
            rw [show one4=ones 4 by rfl, ←ones_add]
            have hnum : 2*u-4=4+2*k := by
              change 4≤u at hu
              dsimp [k]
              omega
            rw [hnum]
          rw [hi]
          exact .even k _ _ _ _ _ hl hr
        · have hi : render ⟨u,true,runs⟩=one3++rep pair k++tapeTail runs := by
            simp only [render,tip,if_true,encode,pair_ones]
            rw [show one3=ones 3 by rfl,←ones_add]
            have hnum : 2*u-5=3+2*k := by
              change 4≤u at hu
              dsimp [k]
              omega
            rw [hnum]
          rw [hi]
          exact .odd k _ _ _ _ _ hl hr
    next ht => simp at h

private theorem tip_inverse (y : Nat) (hy : 3≤y) :
    tip (coordinate y) (y%2==1)=y := by
  by_cases h : y%2=1
  · simp [tip,coordinate,h]; omega
  · simp [tip,coordinate,h]; omega

/-- The guarded deterministic normalized transition. Every guard is a compact
    arithmetic test; none invokes the unary tape interpreter. In particular
    reset gap 1 versus 3 is forced by the actual head coordinate. -/
def next (w : Word) : Option Word :=
  if 12≤w.u ∧ proper w.rs=true then
    match ordinary w with
    | none => none
    | some (y,rs) =>
      if y=3 then
        match rs with
        | [] => none
        | (g,x)::rest =>
          if g=2*w.u-7 ∧ 0<x then
            some ⟨3*(w.u/2),false,(1+2*(w.u%2),x)::rest⟩
          else none
      else if tip w.u w.mode+2≤y ∧ proper rs=true then
        some ⟨coordinate y,y%2==1,rs⟩
      else none
  else none

/-- Compact successful evaluation is a theorem about the original source
    normalized relation, not about an independent abstract transition system. -/
theorem next_sound (w v : Word) (h : next w=some v) :
    OddNormalized (render w) (render v) := by
  unfold next at h
  split at h
  next hw =>
    have hlead : lead (render w)=tip w.u w.mode := lead_encode _ _ hw.2
    split at h
    next ho => simp at h
    next y rs ho =>
      have hs := ordinary_sound w y rs (by omega) ho
      split at h
      next hy =>
        subst y
        cases rs with
        | nil => simp at h
        | cons gx rest =>
          rcases gx with ⟨g,x⟩
          simp only at h
          split at h
          next hg =>
            have hv := Option.some.inj h
            subst v
            let n := 2*w.u-5
            let L := ones (x-1)++tapeTail rest
            have hx : ones x=true::ones (x-1) := by
              cases x with
              | zero => omega
              | succ x => rfl
            have he : encode 3 ((g,x)::rest)=one3++zeros (n-2)++true::L := by
              have hg' : g=n-2 := by dsimp [n]; omega
              rw [hg']
              simp only [encode,tapeTail,hx,L,List.append_assoc]
              rfl
            have hv : render ⟨3*(w.u/2),false,(1+2*(w.u%2),x)::rest⟩=resetOut n L := by
              rw [show n=2*w.u-5 by rfl,reset_parameter w.u L (by omega)]
              simp only [render,encode,tapeTail,hx,L,List.append_assoc]
              rfl
            rw [hv]
            refine .reset _ n L hs ?_ ?_ ?_ he
            · rw [hlead]
              cases w.mode <;> simp [tip,n] <;> omega
            · dsimp [n]; omega
            · dsimp [n]; omega
          next hg => simp at h
      next hy =>
        split at h
        next hg =>
          have hv := Option.some.inj h
          subst v
          have htip : 3≤y := by
            have hu := hw.1
            cases hm : w.mode <;> simp [tip,hm] at hg <;> omega
          have hren : render ⟨coordinate y,y%2==1,rs⟩=encode y rs := by
            unfold render
            rw [tip_inverse y htip]
          rw [hren]
          refine .direct _ hs ?_
          rw [hlead,lead_encode _ _ hg.2]
          exact hg.1
        next hg => simp at h
  next hw => simp at h

def walk : Nat → Word → Option Word
  | 0,w => some w
  | n+1,w => (next w).bind (walk n)

theorem walk_sound (k : Nat) (w v : Word) (h : walk k w=some v) :
    ∃ t, k≤t ∧ run0 p t (rightBlank (render w)) = some (rightBlank (render v)) := by
  induction k generalizing w with
  | zero =>
    simp [walk] at h
    subst w
    exact ⟨0,by omega,rfl⟩
  | succ k ih =>
    simp only [walk] at h
    cases he : next w with
    | none => simp [he] at h
    | some w' =>
      have h' : walk k w'=some v := by simpa [he] using h
      obtain ⟨t,ht,hr⟩ := ih w' h'
      obtain ⟨s,hs,hsr⟩ := normalized_sound (next_sound w w' he).toNormalized
      exact ⟨s+t,by omega,join0 hsr hr⟩

def rootWord : Word := ⟨12,false,[(1,14)]⟩

theorem rootWord_render : render rootWord=root20 := by rfl

theorem root_walk_sound (k : Nat) (v : Word) (h : walk k rootWord=some v) :
    ∃ t, 374+k≤t ∧ run0 p t ⟨0,[],[]⟩ = some (rightBlank (render v)) := by
  obtain ⟨t,ht,hr⟩ := walk_sound k rootWord v h
  rw [rootWord_render] at hr
  exact ⟨374+t,by omega,join0 root20_live hr⟩

#print axioms ordinary_sound
#print axioms next_sound
#print axioms walk_sound
#print axioms root_walk_sound
end BB6.Agent26F126RunOrbit
