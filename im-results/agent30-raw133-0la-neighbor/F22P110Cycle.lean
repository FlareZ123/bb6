import F22P110MacroCore

namespace BB6.Agent10F22P110Cycle
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.Agent10F22P110Macro
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- A finite window that refuses to read beyond either specified side.
def window (w : W) : Z0 := ⟨1,[true,true],false::(w++List.replicate 16 false)⟩

-- Search only: its results are checked by the separate runP interpreter.
def findReturn : Nat → Nat → Z0 → Option (Nat × W)
  | 0,_,_ => none
  | fuel+1,t,z =>
    if z.q == 0 && z.l == [true] then some (t,z.r) else
      (stepP parent z).bind (findReturn fuel (t+1))

def stripQ : Nat → Nat → W → Nat × W
  | 0,n,w => (n,w)
  | fuel+1,n,true::false::false::w => stripQ fuel (n+1) w
  | _,n,w => (n,w)

def trim (w : W) : W := (w.reverse.dropWhile (fun b => !b)).reverse

def coreStep (w : W) : Option (Nat × W) := do
  let (t,r) ← findReturn 600 0 (window w)
  let (g,v) := stripQ r.length 0 (trim r)
  let pad := r.length - (3*g+v.length)
  if 0 < t && (runP parent t (window w) == some ⟨0,[true],r⟩) &&
      (r == rep Q g ++ v ++ List.replicate pad false) then
    some (g,v)
  else none

theorem coreStep_sound (w v : W) (g : Nat) (h : coreStep w = some (g,v)) :
    ∃ t pad, 0<t ∧ ∀ L, run0 parent t (B L ([true,false]++w++List.replicate 16 false)) =
      some (A L (rep Q g ++ v ++ List.replicate pad false)) := by
  unfold coreStep at h
  cases hf : findReturn 600 0 (window w) with
  | none => simp [hf] at h
  | some pair =>
    rcases pair with ⟨t,r⟩
    simp only [hf] at h
    change (let (g,v) := stripQ r.length 0 (trim r); let pad := r.length - (3*g+v.length); if 0 < t && (runP parent t (window w) == some ⟨0,[true],r⟩) && (r == rep Q g ++ v ++ List.replicate pad false) then some (g,v) else none) = some (g,v) at h
    cases hs : stripQ r.length 0 (trim r) with
    | mk a b =>
      simp only [hs] at h
      split at h
      next hc =>
        simp only [Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        simp only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at hc
        refine ⟨t,r.length-(3*a+b.length),hc.1.1,?_⟩
        intro L
        have hr := runP_sound parent t hc.1.2 L []
        have hr' : run0 parent t (B L ([true,false]++w++List.replicate 16 false)) = some (A L r) := by
          simp only [extend,List.append_nil] at hr
          exact hr
        exact hr'.trans (congrArg (fun x => some (A L x)) hc.2)
      next hc => contradiction

def cfg (n : Nat) (w : W) : Z0 := B (rep P n) ([true,false]++w)

theorem rep_add (U : W) (a b : Nat) : rep U (a+b) = rep U a ++ rep U b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [show a+1+b=(a+b)+1 by omega]; simp [rep,ih,List.append_assoc]

theorem core_progress (n g : Nat) (w v : W) (h : coreStep w = some (g,v)) :
    ∀ z, ZEq z (cfg n w) → ∃ t z', 0<t ∧ run0 parent t z = some z' ∧ ZEq z' (cfg (n+g) v) := by
  intro z hz
  obtain ⟨t,pad,ht,hcore⟩ := coreStep_sound w v g h
  have hpad : ZEq (cfg n w) (B (rep P n) ([true,false]++w++List.replicate 16 false)) :=
    ⟨rfl,stack_refl _,stack_pad (false::w) 16⟩
  obtain ⟨z1,h1,he1⟩ := run_congr parent t (z_symm (z_trans hz hpad)) (hcore (rep P n))
  have hpad2 : ZEq (A (rep P n) (rep Q g++v)) (A (rep P n) (rep Q g++v++List.replicate pad false)) :=
    ⟨rfl,stack_refl _,stack_pad _ pad⟩
  have he2 := z_trans hpad2 he1
  have hp := popN n [] (rep Q g++v)
  simp only [List.append_nil,← List.append_assoc,← rep_add] at hp
  have hq := retEnd (rep Q (n+g)++v)
  have hr := pushN (n+g) [] v
  simp only [List.append_nil] at hr
  have hfinish : run0 parent (5*n+3+5*(n+g)) (A (rep P n) (rep Q g++v)) = some (cfg (n+g) v) :=
    join0 (join0 hp hq) hr
  obtain ⟨z2,h2,he3⟩ := run_congr parent _ he2 hfinish
  exact ⟨_,z2,by omega,join0 h1 h2,z_symm he3⟩

-- Each edge is independently checked, and composition retains the unbounded prefix.
def iterate : Nat → Nat → W → Option (Nat × W)
  | 0,n,w => some (n,w)
  | k+1,n,w => do
    let (g,v) ← coreStep w
    iterate k (n+g) v

theorem iterate_sound (k n m : Nat) (w v : W) (h : iterate k n w = some (m,v)) :
    ∀ z, ZEq z (cfg n w) → ∃ t z', k ≤ t ∧ run0 parent t z = some z' ∧ ZEq z' (cfg m v) := by
  induction k generalizing n w with
  | zero =>
    simp only [iterate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    intro z hz
    exact ⟨0,z,by omega,rfl,hz⟩
  | succ k ih =>
    simp only [iterate] at h
    cases hs : coreStep w with
    | none => simp [hs] at h
    | some p =>
      rcases p with ⟨g,u⟩
      simp only [hs] at h
      intro z hz
      obtain ⟨t,z1,ht,h1,he1⟩ := core_progress n g w u hs z hz
      obtain ⟨s,z2,hsk,h2,he2⟩ := ih (n+g) u h z1 he1
      exact ⟨t+s,z2,by omega,join0 h1 h2,he2⟩

theorem iterate_shift (k n m : Nat) (w v : W) (h : iterate k n w = some (m,v)) (a : Nat) :
    iterate k (a+n) w = some (a+m,v) := by
  induction k generalizing n w with
  | zero =>
    simp only [iterate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  | succ k ih =>
    simp only [iterate] at h ⊢
    cases hs : coreStep w with
    | none => simp [hs] at h
    | some p =>
      rcases p with ⟨g,u⟩
      simp only [hs] at h ⊢
      change iterate k (n+g) u = some (m,v) at h
      change iterate k (a+n+g) u = some (a+m,v)
      rw [Nat.add_assoc]
      exact ih (n+g) u h

theorem iterate_append (a b n : Nat) (w : W) :
    iterate (a+b) n w = (iterate a n w).bind (fun x => iterate b x.1 x.2) := by
  induction a generalizing n w with
  | zero => simp [iterate]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega]
    simp only [iterate]
    cases hs : coreStep w with
    | none => rfl
    | some p => exact ih _ _

theorem iterate_join (a b n m f : Nat) (w v u : W)
    (ha : iterate a n w = some (m,v)) (hb : iterate b m v = some (f,u)) :
    iterate (a+b) n w = some (f,u) := by
  rw [iterate_append,ha]
  exact hb

def bits (s : String) : W := s.toList.map (· == '1')
def seed : W := bits "001"
def cyclic : W := bits "001000001001001000001001001000001010001001101001"

#print axioms core_progress
#print axioms iterate_sound
#print axioms iterate_shift
end BB6.Agent10F22P110Cycle
