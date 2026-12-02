import G16MassFinite

namespace Agent27.G16.AppendCharge
open G16MassWords G16MassBridge

/-- State plus twice pending mass is the centered carry charge of a prefix. -/
def oneCharge (w : List Nat) : Nat :=
  (G16MassWords.run 0 0 w).1 + 2*(G16MassWords.run 0 0 w).2.1

def weighted : List Nat → Nat
  | [] => 0
  | c::cs => c+2*weighted cs

def evalCharges : List Nat → Nat → Option Nat
  | [],a => some a
  | c::cs,a =>
      if (a+c)%2=0 then evalCharges cs ((a+c)/2) else none

/-- The entire chain of even append phases is one exact divisibility test. -/
theorem evalCharges_some_iff (cs : List Nat) (a b : Nat) :
    evalCharges cs a=some b ↔ a+weighted cs=2^cs.length*b := by
  induction cs generalizing a with
  | nil => simp [evalCharges,weighted]
  | cons c cs ih =>
    have hp : (2:Nat)^(cs.length+1)*b=2*(2^cs.length*b) := by
      rw [Nat.pow_succ]
      ac_rfl
    simp only [evalCharges,weighted,List.length_cons,hp]
    by_cases h : (a+c)%2=0
    · simp only [h,if_true,ih]
      omega
    · simp only [h,if_false,Option.none_ne_some]
      omega

/-- For an appended mass a+2, the even branch appends exactly one
    centered output (a+charge)/2. The odd branch coalesces. This holds
    even outside GoodWord; the only subtraction bound is a+2≥2. -/
theorem massNext_append_centered (w : List Nat) (a : Nat) :
    massNext (w++[a+2]) =
      if (a+oneCharge w)%2=0 then
        massNext w++[(a+oneCharge w)/2+2]
      else massNext w := by
  rcases hr : G16MassWords.run 0 0 w with ⟨x,b,v⟩
  have hv : massNext w=v := by simp [massNext,hr]
  have hc : oneCharge w=x+2*b := by simp [oneCharge,hr]
  rw [hv,hc]
  change (G16MassWords.run 0 0 (w++[a+2])).2.2 = _
  rw [G16MassWords.run_append,hr]
  by_cases h : (x+(a+2))%2=0
  · have hpar : (a+(x+2*b))%2=0 := by omega
    have hs : step x (a+2)=((x+a)/2,false,(x+a)/2+2) := by
      unfold step
      simp [h] <;> omega
    have hm : b+((x+a)/2+2)=(a+(x+2*b))/2+2 := by omega
    simp [G16MassWords.run,hs,hpar,hm]
  · have ho : (x+(a+2))%2=1 := by omega
    have hpar : (a+(x+2*b))%2≠0 := by omega
    simp [G16MassWords.run,step,ho,hpar]

def charges : Nat → List Nat → List Nat
  | 0,_ => []
  | d+1,w => oneCharge w :: charges d (massNext w)

def liftN : Nat → List Nat → List Nat
  | 0,w => w
  | d+1,w => liftN d (massNext w)

theorem charges_length (d : Nat) (w : List Nat) :
    (charges d w).length=d := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih => simp [charges,ih]

/-- At every depth the longer prefix is exactly the shorter prefix
    plus one centered mass, or the two have coalesced forever. -/
theorem liftN_append (d : Nat) (w : List Nat) (a : Nat) :
    liftN d (w++[a+2]) =
      match evalCharges (charges d w) a with
      | none => liftN d w
      | some t => liftN d w++[t+2] := by
  induction d generalizing w a with
  | zero => rfl
  | succ d ih =>
    simp only [liftN,charges,evalCharges]
    rw [massNext_append_centered]
    by_cases h : (a+oneCharge w)%2=0
    · simp only [h,if_true]
      exact ih (massNext w) ((a+oneCharge w)/2)
    · simp [h]

theorem append_at_divisible_depth (d : Nat) (w : List Nat) (a t : Nat)
    (h : a+weighted (charges d w)=2^d*t) :
    liftN d (w++[a+2])=liftN d w++[t+2] := by
  have he : evalCharges (charges d w) a=some t := by
    apply (evalCharges_some_iff _ _ _).mpr
    simpa [charges_length] using h
  rw [liftN_append,he]

theorem append_at_nondivisible_depth (d : Nat) (w : List Nat) (a : Nat)
    (h : ¬ 2^d ∣ a+weighted (charges d w)) :
    liftN d (w++[a+2])=liftN d w := by
  rw [liftN_append]
  cases he : evalCharges (charges d w) a with
  | none => rfl
  | some t =>
    exfalso
    apply h
    refine ⟨t,?_⟩
    have hh := (evalCharges_some_iff _ _ _).mp he
    simpa [charges_length] using hh

#print axioms Agent27.G16.AppendCharge.evalCharges_some_iff
#print axioms Agent27.G16.AppendCharge.massNext_append_centered
#print axioms Agent27.G16.AppendCharge.liftN_append
#print axioms Agent27.G16.AppendCharge.append_at_divisible_depth
#print axioms Agent27.G16.AppendCharge.append_at_nondivisible_depth
end Agent27.G16.AppendCharge
