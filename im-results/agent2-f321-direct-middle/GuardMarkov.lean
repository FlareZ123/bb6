import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0

namespace BB6.Agent2F321DirectMiddleMarkov

/-- Four open intervals for the normalized high part Q / 2^j.
    The excluded endpoints form a forward-stable partition boundary. -/
inductive Region where
  | low | bridge | middle | upper
  deriving DecidableEq, Repr

def Holds : Region → Nat → Nat → Prop
  | .low,Q,P => 112*P<3*Q ∧ Q<42*P
  | .bridge,Q,P => 42*P<Q ∧ 3*Q<140*P
  | .middle,Q,P => 140*P<3*Q ∧ Q<56*P
  | .upper,Q,P => 56*P<Q ∧ Q<70*P

def factor (c : Bool) : Nat := if c then 5 else 4

def highNext : Region → Bool → Bool → Option Region
  | .low,false,false => some .low
  | .low,false,true => some .middle
  | .low,true,false => none
  | .low,true,true => some .middle
  | .bridge,false,false => some .low
  | .bridge,false,true => some .middle
  | .bridge,true,false => none
  | .bridge,true,true => some .upper
  | .middle,false,false => some .low
  | .middle,false,true => some .middle
  | .middle,true,false => some .middle
  | .middle,true,true => some .upper
  | .upper,false,false => some .bridge
  | .upper,false,true => none
  | .upper,true,false => some .middle
  | .upper,true,true => some .upper

theorem initial_region {P : Nat} (hp : 0<P) :
    Holds .upper (64*P) P := by simp [Holds]; omega

/-- The ideal guard is exact in each open interval, including its
    rejection cases. The finite table cannot hit a boundary. -/
theorem ideal_guard {r c drop Q H}
    (hr : Holds r Q (if drop then 2*H else H)) :
    ((highNext r c drop).isSome=true ↔
      Q<28*factor c*H ∧ 28*factor c*H<3*Q) ∧
    Q≠28*factor c*H ∧ 3*Q≠28*factor c*H := by
  cases r <;> cases c <;> cases drop <;>
    simp [Holds,highNext,factor] at * <;> omega

theorem high_transport {r r' c drop Q H}
    (hr : Holds r Q (if drop then 2*H else H))
    (ht : highNext r c drop=some r') (hq : Q%4=0) :
    Holds r' (Q/4+7*factor c*H) H := by
  cases r <;> cases c <;> cases drop <;>
    simp [highNext] at ht <;> subst r' <;>
    simp [Holds,factor] at * <;> omega

private theorem mul_gap {G A B : Nat} (ha : G∣A) (hb : G∣B)
    (hlt : A<B) : A+G≤B := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  have hh : a<b := Nat.lt_of_mul_lt_mul_left hlt
  have h := Nat.mul_le_mul_left G (show a+1≤b by omega)
  simpa [Nat.mul_add] using h

/-- All offset corrections are smaller than the common high grid.
    Thus the exact guarded comparison agrees with the Markov table. -/
theorem exact_guard {r : Region} {c drop : Bool} {Q H L G : Nat}
    (hr : Holds r Q (if drop then 2*H else H))
    (hQ : G∣Q) (hH : G∣H) (hmargin : 56+3*L<G) :
    (highNext r c drop).isSome=true ↔
       Q+56≤28*factor c*H+L ∧ 28*factor c*H+56+3*L<3*Q := by
  obtain ⟨hiff,hn₁,hn₂⟩ := ideal_guard (c:=c) hr
  have hB : G∣28*factor c*H := Nat.dvd_trans hH (Nat.dvd_mul_left H _)
  have h3 : G∣3*Q := Nat.dvd_trans hQ (Nat.dvd_mul_left Q _)
  rw [hiff]
  constructor
  · intro ⟨h1,h2⟩
    have hgap1 := mul_gap hQ hB h1
    have hgap2 := mul_gap hB h3 h2
    omega
  · intro ⟨h1,h2⟩
    refine ⟨?_,by omega⟩
    by_cases hh : Q<28*factor c*H
    · exact hh
    · have hlt : 28*factor c*H<Q := by omega
      have hh' := mul_gap hB hQ hlt
      omega

#print axioms ideal_guard
#print axioms high_transport
#print axioms exact_guard

/-- Parity tag is the parity of the current exponent, XOR the phase bit. -/
def parityTag (j : Nat) (phase : Bool) : Bool := (j%2==1) != phase

def lowSig (L : Nat) (phase : Bool) : Prop :=
  L%8=if phase then 4 else 0

def dropFor (q c : Bool) : Bool := if c then !q else q

/-- At a continued stem each proposed next phase selects exactly one
    possible exponent drop; the new parity tag equals the old phase. -/
theorem stem_parity {L j : Nat} {b c drop : Bool}
    (hj : 1≤j) (hs : lowSig L b)
    (ht : lowSig (L/4+7*(factor c+(j-(if drop then 1 else 0)))) c) :
    drop=dropFor (parityTag j b) c ∧
    parityTag (j-(if drop then 1 else 0)) c=b := by
  cases b <;> cases c <;> cases drop <;>
    simp [lowSig,factor,dropFor,parityTag] at * <;> omega

structure Control where
  region : Region
  phase : Bool
  tag : Bool
  deriving DecidableEq, Repr

def branch (s : Control) (c : Bool) : Option Control :=
  (highNext s.region c (dropFor s.tag c)).map fun r => ⟨r,c,s.phase⟩

def start : Control := ⟨.upper,false,true⟩

def weight : Control → Nat
  | ⟨.low,false,false⟩ => 20
  | ⟨.low,false,true⟩ => 12
  | ⟨.low,true,false⟩ => 21
  | ⟨.low,true,true⟩ => 20
  | ⟨.bridge,false,false⟩ => 20
  | ⟨.bridge,false,true⟩ => 12
  | ⟨.bridge,true,false⟩ => 20
  | ⟨.bridge,true,true⟩ => 20
  | ⟨.middle,false,false⟩ => 20
  | ⟨.middle,false,true⟩ => 20
  | ⟨.middle,true,false⟩ => 16
  | ⟨.middle,true,true⟩ => 25
  | ⟨.upper,false,false⟩ => 20
  | ⟨.upper,false,true⟩ => 9
  | ⟨.upper,true,false⟩ => 16
  | ⟨.upper,true,true⟩ => 14

def value (f : Control → Nat) (o : Option Control) : Nat :=
  match o with
  | none => 0
  | some s => f s

theorem weight_pos (s : Control) : 1≤weight s := by
  rcases s with ⟨r,b,q⟩
  cases r <;> cases b <;> cases q <;> decide

theorem local_weight (s : Control) :
    5*(value weight (branch s false)+value weight (branch s true))≤9*weight s := by
  rcases s with ⟨r,b,q⟩
  cases r <;> cases b <;> cases q <;> decide

def count : Nat → Control → Nat
  | 0,_ => 1
  | n+1,s => value (count n) (branch s false)+value (count n) (branch s true)

theorem count_bound (n : Nat) (s : Control) :
    5^n*count n s≤9^n*weight s := by
  induction n generalizing s with
  | zero => simpa [count] using weight_pos s
  | succ n ih =>
    have hv (o : Option Control) :
        5^n*value (count n) o≤9^n*value weight o := by
      cases o with
      | none => simp [value]
      | some t => exact ih t
    have hsum : 5^n*(value (count n) (branch s false)+value (count n) (branch s true))
        ≤9^n*(value weight (branch s false)+value weight (branch s true)) := by
      rw [Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add (hv _) (hv _)
    calc
      5^(n+1)*count (n+1) s =
          5*(5^n*(value (count n) (branch s false)+value (count n) (branch s true))) := by
            rw [Nat.pow_succ,count]; ac_rfl
      _ ≤ 5*(9^n*(value weight (branch s false)+value weight (branch s true))) :=
          Nat.mul_le_mul_left 5 hsum
      _ = 9^n*(5*(value weight (branch s false)+value weight (branch s true))) := by ac_rfl
      _ ≤ 9^n*(9*weight s) := Nat.mul_le_mul_left _ (local_weight s)
      _ = 9^(n+1)*weight s := by rw [Nat.pow_succ,Nat.mul_assoc]

/-- Every label's affine low signature admits at most one radix-four
    residue of the progression parameter. -/
theorem unique_radix4 {B S t u r : Nat} (hs : S%8=2)
    (ht : (B+S*t)%8=r) (hu : (B+S*u)%8=r) : t%4=u%4 := by
  have ht' : (B%8+(S%8)*(t%8))%8=r := by
    calc
      _ = (B%8+(S*t)%8)%8 := by
        have h := Nat.mul_mod S t 8
        rw [h]
        omega
      _ = _ := by rw [← Nat.add_mod]; exact ht
  have hu' : (B%8+(S%8)*(u%8))%8=r := by
    calc
      _ = (B%8+(S*u)%8)%8 := by
        have h := Nat.mul_mod S u 8
        rw [h]
        omega
      _ = _ := by rw [← Nat.add_mod]; exact hu
  rw [hs] at ht' hu'
  omega

#print axioms stem_parity
#print axioms count_bound
#print axioms unique_radix4

end BB6.Agent2F321DirectMiddleMarkov
