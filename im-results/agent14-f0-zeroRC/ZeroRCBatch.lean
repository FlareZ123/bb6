import ZeroRCRecursion
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent14F0ZeroRCRecursive
open BB6Coverage BB6Coverage.Agent31Pump

def E (t : Nat) (a b : List Bool) : Prop :=
  ∀ R, run0 ctr t (D a R) = some (F b R)
def OE (t : Nat) (a b : List Bool) : Prop :=
  ∀ m R, run0 ctr (t+12*m) (D (rep O (m+1)++a) R) = some (F (O++rep Z m++b) R)

theorem runCast {n k : Nat} {a b : Z0} (h : run0 ctr n a = some b) (e : n = k) : run0 ctr k a = some b := e ▸ h

theorem eQuad {a b c d e : List Bool} {i j k l : Nat} (ab : E i a b) (bc : E j b c)
    (cd : E k c d) (de : E l d e) : E (i+j+k+l+54) (Q++a) (Q++e) := by
  intro R
  have h0 := dPush 0 a R
  have h1 := ab ([false,false,true,true,false,false]++R)
  have h2 := fEnterB b ([false,false]++R)
  have h3 := bc ([false,false,false,false,false,false]++R)
  have h4 := fEnterA c (false::R)
  have h5 := cd ([false,false,true,true,true,false]++R)
  have h6 := fEnterB d (true::false::R)
  have h7 := de ([false,false,false,false,true,false]++R)
  have h8 := fPopQ e R
  have H := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6) h7) h8
  exact runCast H (by omega)

theorem oeZero (a : List Bool) : OE 26 (Z++a) (O++a) := by
  intro m R
  simpa only [List.append_assoc] using dCarry m a R

theorem oeOne {t : Nat} {a b : List Bool} (e : OE t a b) : OE (t+12) (O++a) (Z++b) := by
  intro m R
  have h := e (m+1) R
  simp only [repLast, List.append_assoc] at *
  exact runCast h (by omega)

theorem oeQ {i j : Nat} {a b c : List Bool} (ab : E i a b) (bc : E j b c) : OE (i+j+46) (Q++a) (Q++c) := by
  intro m R
  have h0 := dPush (m+1) a R
  have h1 := ab (marker (m+1)++R)
  have h2 : run0 ctr 10 (F b (marker (m+1)++R)) = some (D b (zz++zz++rep O (m+1)++zz++R)) := by
    have e := fEnterB b (rep O (m+1)++zz++R)
    unfold marker
    simp only [List.append_assoc] at e ⊢
    rw [← twoComm (m+1) (zz++R)]
    exact e
  have h3 := bc (zz++zz++rep O (m+1)++zz++R)
  have h4 := fPopRun m c R
  simp only [List.append_assoc] at h0 h1 h2 h3 h4 ⊢
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  exact runCast H (by omega)

theorem oeE {t : Nat} {a b : List Bool} (e : OE t a b) : E t (O++a) (O++b) := by
  intro R
  simpa only [rep, List.append_nil, List.nil_append, Nat.mul_zero, Nat.add_zero] using e 0 R

inductive Chain (P : Nat → List Bool → List Bool → Prop) : Nat → Nat → List Bool → List Bool → Prop where
  | nil (a : List Bool) : Chain P 0 0 a a
  | cons {n c d : Nat} {a b e : List Bool} : P c a b → Chain P n d b e → Chain P (n+1) (c+d) a e

theorem Chain.cast {P : Nat → List Bool → List Bool → Prop} {n t n' t' : Nat} {a b : List Bool} (h : Chain P n t a b) (hn : n = n') (ht : t = t') : Chain P n' t' a b := by subst n'; subst t'; exact h

theorem Chain.one {P : Nat → List Bool → List Bool → Prop} {t : Nat} {a b : List Bool} (e : Chain P 1 t a b) : P t a b := by
  cases e with
  | cons h tail => cases tail; simpa using h

theorem Chain.liftE {n t : Nat} {a b : List Bool} (e : Chain OE n t a b) : Chain E n t (O++a) (O++b) := by
  induction e with
  | nil a => exact .nil _
  | cons e tail ih => exact .cons (oeE e) ih

theorem Chain.quad {n t : Nat} {a b : List Bool} (e : Chain E (4*n) t a b) : Chain E n (t+54*n) (Q++a) (Q++b) := by
  induction n generalizing t a b with
  | zero => cases e; exact .nil _
  | succ n ih =>
    rw [Nat.mul_succ] at e
    cases e with
    | cons h1 t1 =>
      cases t1 with
      | cons h2 t2 =>
        cases t2 with
        | cons h3 t3 =>
          cases t3 with
          | cons h4 t4 =>
            have H := Chain.cons (eQuad h1 h2 h3 h4) (ih t4)
            exact Chain.cast H (by omega) (by omega)

theorem Chain.pairQ {n t : Nat} {a b : List Bool} (e : Chain E (2*n) t a b) : Chain OE n (t+46*n) (Q++a) (Q++b) := by
  induction n generalizing t a b with
  | zero => cases e; exact .nil _
  | succ n ih =>
    rw [Nat.mul_succ] at e
    cases e with
    | cons h1 t1 =>
      cases t1 with
      | cons h2 t2 =>
        have H := Chain.cons (oeQ h1 h2) (ih t2)
        exact Chain.cast H (by omega) (by omega)

theorem Chain.evenZ {n t : Nat} {a b : List Bool} (e : Chain OE n t a b) : Chain OE (2*n) (t+38*n) (Z++a) (Z++b) := by
  induction e with
  | nil a => exact .nil _
  | cons h tail ih =>
    have H := Chain.cons (oeZero _) (Chain.cons (oeOne h) ih)
    exact Chain.cast H (by omega) (by omega)

theorem Chain.evenO {n t : Nat} {a b : List Bool} (e : Chain OE n t a b) : Chain OE (2*n) (t+38*n) (O++a) (O++b) := by
  induction e with
  | nil a => exact .nil _
  | cons h tail ih =>
    have H := Chain.cons (oeOne h) (Chain.cons (oeZero _) ih)
    exact Chain.cast H (by omega) (by omega)

theorem Chain.oddZ {n t : Nat} {a b : List Bool} (e : Chain OE n t a b) : Chain OE (2*n+1) (t+38*n+26) (Z++a) (O++b) := by
  have H := Chain.cons (oeZero a) e.evenO
  exact Chain.cast H (by omega) (by omega)

theorem Chain.oddO {n t : Nat} {a b : List Bool} (e : Chain OE (n+1) t a b) : Chain OE (2*n+1) (t+38*n+12) (O++a) (Z++b) := by
  cases e with
  | cons h tail =>
    have H := Chain.cons (oeOne h) tail.evenZ
    exact Chain.cast H (by omega) (by omega)

abbrev S : List Bool := [true,true,false,true,true,true]
theorem dOverflowEnd (R : List Bool) : run0 ctr 20 ⟨3,h++S,R⟩ = some ⟨5,[true,false,true,true,true],[false,false,true,true]++R⟩ := by rfl

theorem dOverflow (m : Nat) (R : List Bool) : run0 ctr (22+9*m) (D (rep O m++S) R) = some ⟨5,[true,false,true,true,true],marker m++R⟩ := by
  have a := dEnter (rep O m++S) R
  have b := dScan m S (zz++R)
  have c := dOverflowEnd (rep O m++zz++R)
  simp only [List.append_assoc] at a b c
  have H := join0 (join0 a b) c
  unfold marker
  simp only [List.append_assoc]
  rw [← twoComm m (zz++R)]
  exact runCast H (by omega)

#print axioms Chain.quad
#print axioms Chain.pairQ
#print axioms Chain.oddO
#print axioms dOverflow
end BB6.Agent14F0ZeroRCRecursive
