import G16Quotient

namespace G16Interval
open G16Period
open G16Quotient

def baseWeight : List Nat → Nat
  | [] => 0
  | s::ss => s+4+2*baseWeight ss

def bits : List Nat → Nat → Nat
  | [], _ => 0
  | s::ss,a => (a+s)%2+2*bits ss (active s a)

theorem active_equation (s a : Nat) :
    2*active s a = a+s+4+5*((a+s)%2) := by
  unfold active
  split <;> omega

theorem word_equation (ss : List Nat) (a : Nat) :
    2^ss.length*word ss a = a+baseWeight ss+5*bits ss a := by
  induction ss generalizing a with
  | nil => simp [word,baseWeight,bits]
  | cons s ss ih =>
    simp only [List.length_cons,Nat.pow_succ,word,baseWeight,bits]
    rw [Nat.mul_comm (2^ss.length) 2,Nat.mul_assoc,ih, Nat.mul_add,Nat.mul_add]
    have h := active_equation s a
    omega

theorem bits_bound (ss : List Nat) (a : Nat) : bits ss a < 2^ss.length := by
  induction ss generalizing a with
  | nil => simp [bits]
  | cons s ss ih =>
    have h := ih (active s a)
    simp only [bits,List.length_cons,Nat.pow_succ]
    omega

theorem word_bounds (ss : List Nat) (a : Nat) :
    a+baseWeight ss ≤ 2^ss.length*word ss a ∧
      2^ss.length*word ss a ≤ a+baseWeight ss+5*(2^ss.length-1) := by
  have h := word_equation ss a
  have hb := bits_bound ss a
  omega

theorem nonempty_D (ss : List Nat) (hn : ss≠[]) : 1<2^ss.length := by
  cases ss with
  | nil => contradiction
  | cons s ss =>
    simp only [List.length_cons,Nat.pow_succ]
    have hp : 0<2^ss.length := Nat.pow_pos (by decide)
    omega

/-- For a nonempty word whose mod-5 action fixes the residue of a, the
    exact fixed-point condition is a real interval of width five.
    No search over the state value or parity itinerary is necessary. -/
theorem fixed_interval (ss : List Nat) (hn : ss≠[]) (a : Nat)
    (hr : word ss a%5=a%5) :
    word ss a=a ↔ baseWeight ss ≤ (2^ss.length-1)*a ∧
      (2^ss.length-1)*a ≤ baseWeight ss+5*(2^ss.length-1) := by
  let D := 2^ss.length
  let W := baseWeight ss
  have hD : 1<D := nonempty_D ss hn
  have hb : a+W ≤ D*word ss a ∧ D*word ss a ≤ a+W+5*(D-1) := word_bounds ss a
  have hm : D*a=(D-1)*a+a := by
    have he : D=(D-1)+1 := by omega
    calc
      D*a = ((D-1)+1)*a := congrArg (·*a) he
      _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  change word ss a=a ↔ W ≤ (D-1)*a ∧ (D-1)*a ≤ W+5*(D-1)
  constructor
  · intro h; rw [h,hm] at hb; omega
  · intro ⟨hlo,hhi⟩
    by_cases he : word ss a=a
    · exact he
    · by_cases hg : a<word ss a
      · have hg' : a+5≤word ss a := by omega
        have hmul := Nat.mul_le_mul_left D hg'
        rw [Nat.mul_add,hm] at hmul
        have h5 : D*5=5*D := Nat.mul_comm _ _
        rw [h5] at hmul
        omega
      · have hg' : word ss a+5≤a := by omega
        have hmul := Nat.mul_le_mul_left D hg'
        rw [Nat.mul_add,hm,Nat.mul_comm D 5] at hmul
        omega

#print axioms word_equation
#print axioms word_bounds
#print axioms fixed_interval
end G16Interval

namespace G16Interval
open G16Period

theorem baseWeight_append (xs ys : List Nat) :
    baseWeight (xs++ys)=baseWeight xs+2^xs.length*baseWeight ys := by
  induction xs with
  | nil => simp [baseWeight]
  | cons s ss ih =>
    simp only [List.cons_append,baseWeight,List.length_cons,Nat.pow_succ,ih]
    rw [Nat.mul_add,Nat.mul_comm (2^ss.length) 2,Nat.mul_assoc]
    omega

def geom (D : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => 1+D*geom D m

theorem geom_pos (D m : Nat) (hm : 0<m) : 0<geom D m := by
  cases m with
  | zero => omega
  | succ m => simp [geom]; omega

theorem geom_identity (D m : Nat) (hD : 0<D) : D^m=1+(D-1)*geom D m := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    rw [Nat.pow_succ,ih,geom,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_assoc,Nat.mul_comm (geom D m) D,←Nat.mul_assoc (D-1) D, Nat.mul_assoc]
    omega

theorem repeat_length (ss : List Nat) (m : Nat) : (repeatWord ss m).length=ss.length*m := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih => simp [repeatWord,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem repeat_weight (ss : List Nat) (m : Nat) :
    baseWeight (repeatWord ss m)=baseWeight ss*geom (2^ss.length) m := by
  induction m with
  | zero => simp [repeatWord,baseWeight,geom]
  | succ m ih =>
    rw [repeatWord,baseWeight_append,ih,geom,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_left_comm (2^ss.length)]

theorem repeat_pow (ss : List Nat) (m : Nat) :
    2^(repeatWord ss m).length-1=(2^ss.length-1)*geom (2^ss.length) m := by
  rw [repeat_length,Nat.pow_mul,geom_identity _ _ (Nat.pow_pos (by decide))]
  omega

/-- The fixed set of the residue-returning power of a period word is exactly
    the interval [W/(D-1), W/(D-1)+5] intersected with the naturals.
    W and D need only be computed on the *original* period. -/
theorem period_fixed_interval (ss : List Nat) (hn : ss≠[]) (m : Nat) (hm : 0<m)
    (a : Nat) (hr : (iterate (word ss) m a)%5=a%5) :
    iterate (word ss) m a=a ↔ baseWeight ss ≤ (2^ss.length-1)*a ∧
      (2^ss.length-1)*a ≤ baseWeight ss+5*(2^ss.length-1) := by
  have hne : repeatWord ss m ≠ [] := by
    cases m with
    | zero => omega
    | succ m => simp [repeatWord,hn]
  rw [←repeat_eval] at hr ⊢
  rw [fixed_interval _ hne a hr,repeat_weight,repeat_pow]
  let G := geom (2^ss.length) m
  have hG : 0<G := geom_pos _ _ hm
  change baseWeight ss*G ≤ ((2^ss.length-1)*G)*a ∧
    ((2^ss.length-1)*G)*a ≤ baseWeight ss*G+5*((2^ss.length-1)*G) ↔ _
  rw [Nat.mul_assoc,Nat.mul_comm G a,←Nat.mul_assoc,←Nat.mul_assoc 5,←Nat.add_mul]
  simp only [Nat.mul_le_mul_right_iff hG]

#print axioms period_fixed_interval
end G16Interval

namespace G16Interval
open G16Period

theorem integer_interval (G W a : Nat) (hG : 0<G) :
    (W≤G*a ∧ G*a≤W+5*G) ↔
      (W/G+(if W%G=0 then 0 else 1)≤a ∧ a≤W/G+5) := by
  let t := W/G
  let r := W%G
  have hd : r+G*t=W := Nat.mod_add_div W G
  have hr : r<G := Nat.mod_lt W hG
  have lower : W≤G*a ↔ t+(if r=0 then 0 else 1)≤a := by
    by_cases hz : r=0
    · simp only [hz,ite_true,Nat.add_zero]
      have hEq : W=G*t := by omega
      rw [hEq,Nat.mul_le_mul_left_iff hG]
    · simp only [hz,ite_false]
      constructor
      · intro h
        by_cases hh : t<a
        · omega
        · have hm := Nat.mul_le_mul_left G (show a≤t by omega)
          omega
      · intro h
        have hm := Nat.mul_le_mul_left G h
        rw [Nat.mul_add,Nat.mul_one] at hm
        omega
  have upper : G*a≤W+5*G ↔ a≤t+5 := by
    constructor
    · intro h
      by_cases hh : a≤t+5
      · exact hh
      · have hm := Nat.mul_le_mul_left G (show t+6≤a by omega)
        rw [Nat.mul_add,Nat.mul_comm G 6] at hm
        omega
    · intro h
      have hm := Nat.mul_le_mul_left G h
      rw [Nat.mul_add,Nat.mul_comm G 5] at hm
      omega
  exact and_congr lower upper

/-- Five consecutive fixed states for a nonintegral weighted average;
    six for an integral weighted average. The formula applies to all residues
    simultaneously, provided the chosen power returns every residue. -/
theorem period_fixed_roster (ss : List Nat) (hn : ss≠[]) (m : Nat) (hm : 0<m)
    (a : Nat) (hr : (iterate (word ss) m a)%5=a%5) :
    iterate (word ss) m a=a ↔
      baseWeight ss/(2^ss.length-1)+(if baseWeight ss%(2^ss.length-1)=0 then 0 else 1)≤a ∧
      a≤baseWeight ss/(2^ss.length-1)+5 := by
  rw [period_fixed_interval ss hn m hm a hr]
  exact integer_interval _ _ _ (by have h:=nonempty_D ss hn; omega)

/-- If the weighted average is integral, its two endpoints five apart are
    fixed even under the original word; their parity words are pure.
    At the lower endpoint the word is all-even, at the upper all-odd. -/
theorem integral_endpoints (ss : List Nat) (hn : ss≠[]) (L : Nat)
    (hW : baseWeight ss=(2^ss.length-1)*L) :
    word ss L=L ∧ word ss (L+5)=L+5 ∧
      G16Quotient.allEven ss L ∧ G16Quotient.allOdd ss (L+5) := by
  have hD := nonempty_D ss hn
  have hpos : 0<2^ss.length := by omega
  have hL : 2^ss.length*L=L+baseWeight ss := by
    have he : 2^ss.length=(2^ss.length-1)+1 := by omega
    calc
      2^ss.length*L=((2^ss.length-1)+1)*L := congrArg (·*L) he
      _ = _ := by rw [Nat.add_mul,Nat.one_mul,hW]; omega
  -- The integral lower endpoint returns to its residue, since D*word = a+W mod5.
  have hmod (a : Nat) (ha : 2^ss.length*a = a+baseWeight ss+5*(if a=L then 0 else 2^ss.length-1)) :
      word ss a %5=a%5 := by
    -- Multiplication by a power of 2 is invertible modulo 5. Use the finite residue identity.
    have h1 := word_equation ss a
    have h2 : (2^ss.length*word ss a)%5=(2^ss.length*a)%5 := by omega
    have pow2 : ∀ n : Nat, 2^n%5≠0 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [Nat.pow_succ,Nat.mul_mod]
        change ((2^n%5)*2)%5≠0
        omega
    have hd := pow2 ss.length
    rw [Nat.mul_mod (2^ss.length),Nat.mul_mod (2^ss.length)] at h2
    have fin : ∀ (d x y : Fin 5), d≠0 → (d.val*x.val)%5=(d.val*y.val)%5 → x=y := by decide +kernel
    have hf := fin (res (2^ss.length)) (res (word ss a)) (res a)
    have hdn : res (2^ss.length)≠0 := by
      intro hz; apply hd; exact congrArg Fin.val hz
    have hxy := hf hdn h2
    exact congrArg Fin.val hxy
  have hLmod := hmod L (by simp [hL])
  have hU : 2^ss.length*(L+5) = (L+5)+baseWeight ss+5*(2^ss.length-1) := by
    rw [Nat.mul_add,hL,Nat.mul_comm (2^ss.length) 5]; omega
  have hUmod := hmod (L+5) (by simpa using hU)
  have hlf := (fixed_interval ss hn L hLmod).mpr (by rw [hW]; omega)
  have huf := (fixed_interval ss hn (L+5) hUmod).mpr (by rw [hW,Nat.mul_add,Nat.mul_comm (2^ss.length-1) 5]; omega)
  exact ⟨hlf,huf,G16Quotient.paired_fixed ss L hlf huf⟩

#print axioms period_fixed_roster
#print axioms integral_endpoints
end G16Interval
