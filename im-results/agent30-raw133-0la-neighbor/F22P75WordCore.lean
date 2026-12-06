import BinaryGrowthCore

namespace BB6.Agent10F22Word75
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

inductive St where
  | s | z | zz | zzo | zzoo | o | copy | fail
  deriving DecidableEq, Repr, BEq

abbrev W := List Bool

def step : St → Bool → St × W
  | .s, false => (.z, [])
  | .s, true => (.o, [])
  | .z, _ => (.zz, [])
  | .zz, false => (.copy, [false,false,true])
  | .zz, true => (.zzo, [])
  | .zzo, false => (.o, [false,true,false])
  | .zzo, true => (.zzoo, [])
  | .zzoo, false => (.z, [false,false,true,false])
  | .zzoo, true => (.fail, [])
  | .o, false => (.s, [true,false])
  | .o, true => (.copy, [true,false])
  | .copy, b => (.copy, [b])
  | .fail, _ => (.fail, [])

def finish : St → Option W
  | .s | .z | .zz => some [false,false,true]
  | .zzo => some [false,true,false,true,false,false,false,true]
  | .zzoo => some [false,false,true,false,false,false,true]
  | .o => some [true,false,false,false,true]
  | .copy => some []
  | .fail => none

def feed : St → W → St × W
  | s, [] => (s, [])
  | s, b::bs =>
    let (t,u) := step s b
    let (v,w) := feed t bs
    (v,u++w)

def eval (s : St) (w : W) : Option W :=
  let (t,u) := feed s w
  (finish t).map (u++·)

def T := eval .s

theorem feed_append (s : St) (a b : W) :
    feed s (a++b) =
      let (t,u) := feed s a
      let (v,w) := feed t b
      (v,u++w) := by
  induction a generalizing s with
  | nil => simp [feed]
  | cons c cs ih =>
    simp only [List.cons_append,feed,ih]
    rcases step s c with ⟨t,u⟩
    rcases feed t cs with ⟨v,w⟩
    rcases feed v b with ⟨x,y⟩
    simp [List.append_assoc]

theorem eval_append (s : St) (a b : W) :
    eval s (a++b) =
      let (t,u) := feed s a
      (eval t b).map (u++·) := by
  unfold eval
  rw [feed_append]
  rcases feed s a with ⟨t,u⟩
  simp [Function.comp_def,List.append_assoc]

theorem feed_copy (w : W) : feed .copy w = (.copy,w) := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [feed,step,ih]

theorem eval_copy (w : W) : eval .copy w = some w := by
  simp [eval,feed_copy,finish]

theorem feed_fail (w : W) : feed .fail w = (.fail,[]) := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [feed,step,ih]

theorem eval_fail (w : W) : eval .fail w = none := by
  simp [eval,feed_fail,finish]

def pipefeed : List St → W → List St × W
  | [], w => ([],w)
  | s::ss, w =>
    let (t,u) := feed s w
    let (ts,v) := pipefeed ss u
    (t::ts,v)

def pipe : List St → W → Option W
  | [], w => some w
  | s::ss, w => (eval s w).bind (pipe ss)

theorem pipe_append (ss : List St) (a b : W) :
    pipe ss (a++b) =
      let (ts,u) := pipefeed ss a
      (pipe ts b).map (u++·) := by
  induction ss generalizing a b with
  | nil => rfl
  | cons s ss ih =>
    simp only [pipe,pipefeed,eval_append]
    rcases feed s a with ⟨t,u⟩
    rcases hp : pipefeed ss u with ⟨ts,v⟩
    cases h : eval t b with
    | none => rfl
    | some w =>
      have hh := ih u w
      rw [hp] at hh
      simpa using hh

theorem pipe_concat (ss ts : List St) (w : W) :
    pipe (ss++ts) w = (pipe ss w).bind (pipe ts) := by
  induction ss generalizing w with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.cons_append,pipe]
    cases eval s w <;> simp [ih]

def iterate (n : Nat) (w : W) : Option W := pipe (List.replicate n .s) w

theorem iterate_zero (w : W) : iterate 0 w = some w := rfl
theorem iterate_succ (n : Nat) (w : W) :
    iterate (n+1) w = (T w).bind (iterate n) := rfl

theorem iterate_add (n m : Nat) (w : W) :
    iterate (n+m) w = (iterate n w).bind (iterate m) := by
  unfold iterate
  have hr : List.replicate (n+m) St.s = List.replicate n St.s ++ List.replicate m St.s := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih]; rfl
  rw [hr, pipe_concat]

theorem erase_copies (n : Nat) (ss : List St) (w : W) :
    pipe (List.replicate n .copy ++ ss) w = pipe ss w := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,pipe,eval_copy,ih]


def P : W := [false,false,true,false,false]
def D : W := [false,true,true,false,false]
def K : W := [false,false,true,false]
def Q : W := [false]
def J : W := [false,false,true,false,false,false,true,true,false]
def I : W := [false,false,true,false,false,true,false,true,false,false]

theorem P_split : P = K++Q := rfl
theorem PD_split : P++D = J++Q := rfl

theorem feed3 :
    pipefeed (List.replicate 3 .s) P = ([.s,.copy,.z], K) := by decide +kernel

theorem feed6 :
    pipefeed (List.replicate 6 .s) (P++D) =
      ([.s,.copy,.copy,.z,.copy,.copy], J) := by decide +kernel

theorem feed3D :
    pipefeed (List.replicate 3 .s) (P++D) =
      ([.s,.copy,.copy], I) := by decide +kernel

theorem eval3 (r : W) :
    iterate 3 (P++r) = (pipe [.s,.z] r).map (K++·) := by
  unfold iterate
  rw [pipe_append,feed3]
  simp [pipe,eval_copy]

theorem eval6 (r : W) :
    iterate 6 (P++D++r) = (pipe [.s,.z] r).map (J++·) := by
  unfold iterate
  rw [pipe_append,feed6]
  simp [pipe,eval_copy]

theorem eval3D (r : W) :
    iterate 3 (P++D++r) = (eval .s r).map (I++·) := by
  unfold iterate
  rw [pipe_append,feed3D]
  simp [pipe,eval_copy]

attribute [irreducible] iterate

def H (r s : W) : Prop := iterate 3 (P++r) = some (P++s)

theorem lift_block (r s : W) (h : H r s) :
    (∃ u, iterate 3 (P++D++r) = some (P++u)) ∧
    iterate 6 (P++D++r) = some (P++D++s) := by
  unfold H at h
  rw [eval3,P_split] at h
  cases hh : pipe [.s,.z] r with
  | none => simp [hh] at h
  | some t =>
    rw [hh] at h
    simp only [Option.map_some,Option.some.injEq,List.append_assoc,List.append_cancel_left_eq] at h
    have ht : t = Q++s := h
    have he : ∃ v, eval .s r = some v := by
      cases h' : eval .s r with
      | none => simp [pipe,h'] at hh
      | some v => exact ⟨v,rfl⟩
    obtain ⟨v,hv⟩ := he
    refine ⟨?_,?_⟩
    · refine ⟨[true,false,true,false,false]++v,?_⟩
      rw [eval3D,hv]
      rfl
    · rw [eval6,hh,ht,PD_split]
      simp [List.append_assoc]

theorem iter_tail (n m : Nat) (x y z : W)
    (h : iterate n x = some y) (g : iterate (n+m) x = some z) :
    iterate m y = some z := by
  rw [iterate_add,h] at g
  exact g

theorem lift_H (r s : W) (h : H r s) :
    ∃ u, H (D++r) u ∧ H u (D++s) := by
  obtain ⟨⟨u,hu⟩,hw⟩ := lift_block r s h
  have h1 : H (D++r) u := by unfold H; rw [← List.append_assoc]; exact hu
  have h2 := iter_tail 3 3 (P++D++r) (P++u) (P++D++s) hu hw
  have h3 : H u (D++s) := by unfold H; rw [← List.append_assoc]; exact h2
  exact ⟨u,h1,h3⟩

def a : W := [false,true,true]
def b : W := [true,false,true,false,false,false,false,true]

theorem H_a : H a b := by unfold H; rw [eval3]; decide +kernel
theorem H_b : H b (D++a) := by unfold H; rw [eval3]; decide +kernel

inductive Path : Nat → W → W → Prop
  | nil (r : W) : Path 0 r r
  | cons {n r s t} : H r s → Path n s t → Path (n+1) r t

theorem path_lift {n : Nat} {r s : W} (h : Path n r s) :
    Path (2*n) (D++r) (D++s) := by
  induction h with
  | nil => exact .nil _
  | @cons n r s t hr _ ih =>
    obtain ⟨u,h1,h2⟩ := lift_H r s hr
    rw [show 2*(n+1)=2*n+1+1 by omega]
    exact .cons h1 (.cons h2 ih)

theorem path_trim {n : Nat} {r s : W} (h : Path n r s) (k : Nat) (hk : k≤n) :
    ∃ t, Path k r t := by
  induction h generalizing k with
  | nil =>
    have he : k=0 := by omega
    subst k
    exact ⟨_,.nil _⟩
  | @cons n r s t hr _ ih =>
    cases k with
    | zero => exact ⟨_,.nil _⟩
    | succ k =>
      obtain ⟨v,hv⟩ := ih k (by omega)
      exact ⟨v,.cons hr hv⟩

theorem unbounded_H (n : Nat) : ∃ r, Path n a r := by
  induction n with
  | zero => exact ⟨_,.nil _⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih
    have h : Path (2*n+2) a (D++r) := .cons H_a (.cons H_b (path_lift hr))
    exact path_trim h _ (by omega)

theorem path_run {n : Nat} {r s : W} (h : Path n r s) :
    iterate (3*n) (P++r) = some (P++s) := by
  induction h with
  | nil => exact iterate_zero _
  | @cons n r s t hr _ ih =>
    rw [show 3*(n+1)=3+3*n by omega,iterate_add,hr]
    exact ih

theorem start_to_P : iterate 3 [false,false,true] = some (P++a) := by
  rw [iterate_succ, show T [false,false,true] = some [false,true,false,true,false,false,false,true] by decide +kernel, Option.bind_some]
  rw [iterate_succ, show T [false,true,false,true,false,false,false,true] = some [false,false,true,true,false,false,false,true] by decide +kernel, Option.bind_some]
  rw [iterate_succ, show T [false,false,true,true,false,false,false,true] = some (P++a) by decide +kernel, Option.bind_some]
  exact iterate_zero _

theorem arbitrary_iterate (n : Nat) : ∃ v, iterate n [false,false,true] = some v := by
  obtain ⟨s,hs⟩ := unbounded_H n
  have hh : iterate (3+3*n) [false,false,true] = some (P++s) := by
    rw [iterate_add,start_to_P]
    exact path_run hs
  rw [show 3+3*n=n+(3+2*n) by omega,iterate_add] at hh
  cases h : iterate n [false,false,true] with
  | none => simp [h] at hh
  | some v => exact ⟨v,rfl⟩

#print axioms lift_block
#print axioms lift_H
#print axioms unbounded_H
#print axioms arbitrary_iterate
end BB6.Agent10F22Word75
