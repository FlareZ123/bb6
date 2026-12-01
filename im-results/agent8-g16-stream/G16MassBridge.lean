import G16MassWords
import UniformCascade

namespace G16MassBridge
open Agent27.G16
open G16MassWords

/-- Drop quiet phases, accumulating each passive mass into the next carry.
Trailing passive mass is irrelevant for subsequent carry outputs. -/
def groups (a : Nat) : List Signal → List Nat
  | [] => []
  | .quiet::es => groups a es
  | .add n::es => groups (a+n) es
  | .carry c::es => (a+c+4)::groups 0 es

theorem groups_head_floor (a : Nat) (w : List Signal) (u : Nat)
    (h : (groups a w).head?=some u) : a+4≤u := by
  induction w generalizing a with
  | nil => simp [groups] at h
  | cons e es ih =>
    cases e with
    | quiet => exact ih a (by simpa [groups] using h)
    | add n =>
      have hh := ih (a+n) (by simpa [groups] using h)
      omega
    | carry c => simp [groups] at h; omega

theorem groups_head_zero (w : List Signal) :
    (groups 0 w).head?=some 4 ↔ firstActivation w=some (.carry 0) := by
  induction w with
  | nil => simp [groups,firstActivation]
  | cons e es ih =>
    cases e with
    | quiet => simpa [groups,firstActivation] using ih
    | add n =>
      cases n with
      | zero => simpa [groups,firstActivation] using ih
      | succ n =>
        constructor
        · intro h
          have hh := groups_head_floor (0+(n+1)) es 4 (by simpa [groups] using h)
          omega
        · simp [firstActivation]
    | carry c =>
      simp [groups,firstActivation] <;> omega

theorem runUniform_groups_safe (w : List Signal) :
    runUniform 0 w=none ↔ (groups 0 w).head?=some 4 := by
  rw [runUniform_zero_iff,groups_head_zero]

/-- At each carry the grouped recurrence agrees with the raw transducer,
including a virgin state provided the raw step succeeds. -/
theorem step_even_uniform (x a c : Nat) (hp : 0<x+a+c) (he : (x+a+c)%2=0) :
    G16MassWords.step x (a+c+4)=((x+a+c)/2+1,false,(x+a+c)/2+3) := by
  have hh : (x+(a+c+4))%2=0 := by omega
  unfold G16MassWords.step
  simp [hh]
  omega

theorem step_odd_uniform (x a c : Nat) (he : (x+a+c)%2≠0) :
    G16MassWords.step x (a+c+4)=((x+a+c+7)/2,true,(x+a+c+1)/2) := by
  have hh : (x+(a+c+4))%2=1 := by omega
  unfold G16MassWords.step
  simp [hh]
  omega

/-- Exact grouped output, independent of quiet positions or trailing
additions. Both the input and output pending masses may be arbitrary. -/
theorem groups_runUniform (w : List Signal) (x a b y : Nat) (out : List Signal)
    (h : runUniform (x+a) w=some (y,out)) :
    groups b out=(G16MassWords.run x b (groups a w)).2.2 := by
  induction w generalizing x a b y out with
  | nil =>
    simp [runUniform] at h
    obtain ⟨_,rfl⟩ := h
    simp [groups,G16MassWords.run]
  | cons e es ih =>
    cases e with
    | quiet =>
      simp only [runUniform,uniformOrd] at h
      cases hr : runUniform (x+a) es with
      | none => simp [hr] at h
      | some p =>
        rcases p with ⟨z,zs⟩
        simp [hr] at h
        obtain ⟨rfl,rfl⟩ := h
        simpa [groups] using ih x a b z zs hr
    | add n =>
      simp only [runUniform,uniformOrd] at h
      have ha : x+a+n=x+(a+n) := by omega
      rw [ha] at h
      cases hr : runUniform (x+(a+n)) es with
      | none => simp [hr] at h
      | some p =>
        rcases p with ⟨z,zs⟩
        simp [hr] at h
        obtain ⟨rfl,rfl⟩ := h
        simpa [groups] using ih x (a+n) b z zs hr
    | carry c =>
      by_cases hz : x+a+c=0
      · simp [runUniform,uniformOrd,hz] at h
      · by_cases he : (x+a+c)%2=0
        · let z := (x+a+c)/2+1
          let d := (x+a+c)/2-1
          have hp : d+4=(x+a+c)/2+3 := by dsimp [d]; omega
          simp only [runUniform,uniformOrd,hz,if_false,he,if_true] at h
          change (runUniform z es).map (fun r => (r.1,.carry d::r.2))=some (y,out) at h
          cases hr : runUniform z es with
          | none => simp [hr] at h
          | some p =>
            rcases p with ⟨t,ts⟩
            simp [hr] at h
            obtain ⟨rfl,rfl⟩ := h
            have hh := ih z 0 0 t ts (by simpa using hr)
            have hs := step_even_uniform x a c (by omega) he
            simp only [groups,G16MassWords.run,hs,Bool.false_eq_true,if_false]
            change (b+d+4)::groups 0 ts =
              (b+((x+a+c)/2+3))::(G16MassWords.run z 0 (groups 0 es)).2.2
            rw [hh]
            congr 1
            omega
        · let z := (x+a+c+7)/2
          let d := (x+a+c+1)/2
          simp only [runUniform,uniformOrd,hz,if_false,he] at h
          change (runUniform z es).map (fun r => (r.1,.add d::r.2))=some (y,out) at h
          cases hr : runUniform z es with
          | none => simp [hr] at h
          | some p =>
            rcases p with ⟨t,ts⟩
            simp [hr] at h
            obtain ⟨rfl,rfl⟩ := h
            have hh := ih z 0 (b+d) t ts (by simpa using hr)
            have hs := step_odd_uniform x a c he
            simpa [groups,G16MassWords.run,hs,z,d] using hh

def massNext (w : List Nat) : List Nat := (G16MassWords.run 0 0 w).2.2

def massSafe : Nat → List Nat → Prop
  | 0,_ => True
  | n+1,w => w.head?≠some 4 ∧ massSafe n (massNext w)

/-- Process columns, one input stream at a time; the final output stream
is not truncated at the first positive state of a virgin layer. -/
def columns : List Nat → List Signal → Option (List Nat × List Signal)
  | [],w => some ([],w)
  | x::xs,w => do
    let (y,out) ← runUniform x w
    let (ys,z) ← columns xs out
    pure (y::ys,z)

theorem virgin_columns_safe (n : Nat) (w : List Signal) :
    (∃ ys z, columns (List.replicate n 0) w=some (ys,z)) ↔ massSafe n (groups 0 w) := by
  induction n generalizing w with
  | zero => simp [columns,massSafe]
  | succ n ih =>
    simp only [List.replicate_succ,columns,massSafe]
    cases hr : runUniform 0 w with
    | none =>
      have hh := (runUniform_groups_safe w).mp hr
      simp [hr,hh]
    | some p =>
      rcases p with ⟨y,out⟩
      have hn : (groups 0 w).head?≠some 4 := by
        intro h
        have hnone := (runUniform_groups_safe w).mpr h
        rw [hr] at hnone
        contradiction
      have hh := groups_runUniform w 0 0 0 y out (by simpa using hr)
      have hm : groups 0 out=massNext (groups 0 w) := by simpa [massNext] using hh
      rw [←hm,←ih]
      try simp only [hn,true_and,hr,Option.bind_some]
      cases hc : columns (List.replicate n 0) out with
      | none => simp [hc]
      | some q => rcases q with ⟨ys,z⟩; simp [hc,hn]

#print axioms groups_head_zero
#print axioms groups_runUniform
#print axioms virgin_columns_safe
end G16MassBridge
