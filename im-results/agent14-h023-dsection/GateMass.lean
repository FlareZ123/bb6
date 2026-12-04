import Std

namespace H023.GateMass

/-- Gate scale is half of 3*z+2*k; d=z-3. -/
theorem gate_mass (N d k : Nat) (h : 2*N=2*k+3*d+9) :
    d≤N ∧ 2*(N-d)=2*k+d+9 := by omega

def mass (j p r : Nat) : Nat := j+p+r+1
def scale (p r : Nat) : Nat := p+3*r+2

/-- Ordinary rounds preserve both mass and ternary scale. -/
theorem round_mass_scale (j p r : Nat) (hj : 2≤j) (hr : 1≤r) :
    mass (j-2) (p+3) (r-1)=mass j p r ∧
    scale (p+3) (r-1)=scale p r := by
  simp only [mass,scale]
  omega

/-- After a whole full reset, counter mass increases by one and the
scale triples. -/
theorem reset_mass_scale (j p r : Nat) (hj : 2*r<j) :
    mass (j-(2*r+1)) 1 (p+3*r+1)=mass j p r+1 ∧
    scale 1 (p+3*r+1)=3*scale p r := by
  simp only [mass,scale]
  omega

inductive Resets : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | zero (j p r : Nat) : Resets 0 j p r j p r
  | succ {n j p r j' p' r' : Nat}
      (h : Resets n j p r j' p' r') (hj : 2*r'<j') :
      Resets (n+1) j p r (j'-(2*r'+1)) 1 (p'+3*r'+1)

theorem resets_mass_scale {n j p r j' p' r' : Nat}
    (h : Resets n j p r j' p' r') :
    mass j' p' r'=mass j p r+n ∧
    scale p' r'=scale p r*3^n := by
  induction h with
  | zero => simp
  | succ _ hj ih =>
    rw [(reset_mass_scale _ _ _ hj).1,(reset_mass_scale _ _ _ hj).2,ih.1,ih.2]
    constructor
    · omega
    · rw [Nat.pow_succ]
      ac_rfl

/-- Initial counter mass after any of the three admissible C/E contacts.
The historical frontier W appears in exactly the same way. -/
theorem C_contact_mass (N d k W pc r : Nat)
    (hg : 2*N=2*k+3*d+9) (hk : 3≤k)
    (hW : W+d=2*pc+2*r+2) :
    2*mass (k-3) (pc+2) r+11=2*(N-d)+W := by
  simp only [mass]
  omega

theorem Eexpand_contact_mass (N d k W P : Nat)
    (hg : 2*N=2*k+3*d+9) (hk : 2≤k)
    (hW : W+d=2*P+4) :
    2*mass (k-2) 1 (P+1)+11=2*(N-d)+W := by
  simp only [mass]
  omega

theorem Ezero_contact_mass (N d k W q r : Nat)
    (hg : 2*N=2*k+3*d+9) (hk : 2≤k)
    (hW : W+d=2*q+2*r+4) :
    2*mass (k-2) (q+2) r+11=2*(N-d)+W := by
  simp only [mass]
  omega

/-- The even low boundary and subsequent Z/T/I produce a new large
gate. Its scale is exactly the terminal counter scale, and its
gate mass is the terminal counter mass plus six. -/
theorem nested_counter_exit (p r h : Nat) (hh : 2*h+8≤2*r) :
    let k := p+3*h+5
    let d := 2*r-2*h-5
    2*scale p r=2*k+3*d+9 ∧
    scale p r-d=mass (2*h) p r+6 := by
  simp only [scale,mass]
  omega

/-- Combining the reset chain and the contact/exit formulas:
the new scale is a ternary multiple of a fixed contact base. -/
theorem nested_CE_scale_mass {n j p r j' p' r' : Nat}
    (hs : Resets n j p r j' p' r')
    (M W Nnext dnext : Nat)
    (hcontact : 2*mass j p r+11=2*M+W)
    (hscale : Nnext=scale p' r')
    (hexit : Nnext-dnext=mass j' p' r'+6) :
    Nnext=scale p r*3^n ∧
    2*(Nnext-dnext)=2*M+W+1+2*n := by
  have hh := resets_mass_scale hs
  constructor
  · omega
  · omega

/-- T redirection, provided the next I gate is large. -/
theorem nested_T_mass (N d k W P q m Nnext dnext knext : Nat)
    (hg : 2*N=2*k+3*d+9)
    (hg' : 2*Nnext=2*knext+3*dnext+9)
    (hW : W+d=2*P+5+2*q+m)
    (hk : knext=k+P+q+3) (hm : m=dnext+4) :
    2*(Nnext-dnext)+3=2*(N-d)+W := by omega

/-- Two multiples of a common gap g closer than g must be equal. -/
theorem near_multiples_equal (g a b C : Nat)
    (ha : g∣a) (hb : g∣b)
    (h1 : a≤b+C) (h2 : b≤a+C) (hg : C<g) : a=b := by
  by_cases hn : a=b
  · exact hn
  · rcases Nat.lt_or_gt_of_ne hn with h | h
    · have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb ha)
      omega
    · have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub ha hb)
      omega

/-- Above an explicit exponential-versus-linear threshold, adjacent
C/E outputs in a bounded historical atlas cannot change their scale.
The two bases can be different. No common-base assumption is used. -/
theorem lacunary_scale_lock (L B b1 b2 e1 e2 a b : Nat)
    (hL : 0<L) (hb1 : b1≤L) (hb2 : 0<b2)
    (ha : a=b1*3^e1) (hb : b=b2*3^e2)
    (h1 : a≤b+(B+e2)) (h2 : b≤a+(B+e2))
    (hbig : 2*L*(B+e2)<3^e2) : a=b := by
  let C := B+e2
  change 2*L*C<3^e2 at hbig
  have hC : C<3^e2 := by
    have hh : 1≤2*L := by omega
    have hh' := Nat.mul_le_mul_right C hh
    simp only [Nat.one_mul] at hh'
    omega
  have hbpow : 3^e2≤b := by
    rw [hb]
    exact Nat.le_mul_of_pos_left _ hb2
  have hLC : L*C<a := by
    have hC' : C≤L*C := Nat.le_mul_of_pos_left _ hL
    have hbig' : 2*(L*C)<3^e2 := by
      rw [← Nat.mul_assoc]
      exact hbig
    omega
  have hEa : C<3^e1 := by
    have hma : a≤L*3^e1 := by
      rw [ha]
      exact Nat.mul_le_mul_right _ hb1
    have h := Nat.lt_of_lt_of_le hLC hma
    exact Nat.lt_of_mul_lt_mul_left h
  have hda : 3^e1∣a := by rw [ha]; exact Nat.dvd_mul_left _ _
  have hdb : 3^e2∣b := by rw [hb]; exact Nat.dvd_mul_left _ _
  by_cases h : e1≤e2
  · exact near_multiples_equal (3^e1) a b C hda
      (Nat.dvd_trans (Nat.pow_dvd_pow 3 h) hdb) h1 h2 hEa
  · have h' : e2≤e1 := by omega
    exact near_multiples_equal (3^e2) a b C
      (Nat.dvd_trans (Nat.pow_dvd_pow 3 h') hda) hdb h1 h2 hC

/-- A single threshold test at H suffices for every larger exponent. -/
theorem threshold_up (L B H : Nat)
    (hH : 1≤B+H) (h : 2*L*(B+H)<3^H) :
    ∀ n : Nat, 2*L*(B+(H+n))<3^(H+n) := by
  intro n
  induction n with
  | zero => simpa
  | succ n ih =>
    have h1 : B+(H+n+1)≤3*(B+(H+n)) := by omega
    have h2 := Nat.mul_le_mul_left (2*L) h1
    have h3 := Nat.mul_lt_mul_of_pos_left ih (show 0<3 by decide)
    rw [show H+(n+1)=H+n+1 by omega,Nat.pow_succ]
    calc
      2*L*(B+(H+n+1)) ≤ 2*L*(3*(B+(H+n))) := h2
      _ = 3*(2*L*(B+(H+n))) := by ac_rfl
      _ < 3*3^(H+n) := h3
      _ = 3^(H+n)*3 := by ac_rfl

/-- Exact bookkeeping between two C/E outputs. The intervening T
redirects number at most R and contribute at most U each; the last
C/E reset chain contributes at most U+e. All requested depths are
at most D. -/
theorem output_closeness (a b d1 d2 M1 M2 D R U e : Nat)
    (ha : a=M1+d1) (hb : b=M2+d2)
    (hd1 : d1≤D) (hd2 : d2≤D)
    (hmono : M1≤M2) (hinc : M2≤M1+(R+1)*U+e) :
    a≤b+(D+(R+1)*U+e) ∧ b≤a+(D+(R+1)*U+e) := by omega

/-- An entire bounded-depth, scale-locked segment contains at most D
positive-mass increments, regardless of the number of T steps. -/
theorem locked_segment_bound (N D M1 M2 d1 d2 steps : Nat)
    (h1 : N=M1+d1) (h2 : N=M2+d2)
    (hd : d1≤D) (hinc : M1+steps≤M2) : steps≤D := by omega

#print axioms resets_mass_scale
#print axioms C_contact_mass
#print axioms Eexpand_contact_mass
#print axioms Ezero_contact_mass
#print axioms nested_counter_exit
#print axioms nested_CE_scale_mass
#print axioms nested_T_mass
#print axioms lacunary_scale_lock
#print axioms threshold_up
#print axioms output_closeness
#print axioms locked_segment_bound

/-- A simple constructive threshold exists for every base cap and
additive slack. The actual algorithm can choose a much smaller H by
doubling powers until the inequality holds. -/
theorem threshold_exists (L B : Nat) :
    ∃ H, 1≤B+H ∧ 2*L*(B+H)<3^H := by
  have powlin (n : Nat) : 2*n+1≤3^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      have h := Nat.mul_le_mul_right 3 ih
      omega
  let T := 2*L+B+1
  have hT : 0<T := by dsimp [T]; omega
  have hL : 2*L≤T := by dsimp [T]; omega
  have hB : B+2*T≤3*T := by dsimp [T]; omega
  refine ⟨2*T, by omega, ?_⟩
  have ha := Nat.mul_le_mul hL hB
  have hb : T*(3*T)<T*(4*T) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hT
  have hc : T*(4*T)=(2*T)*(2*T) := by
    calc
      T*(4*T) = (2*2)*(T*T) := by ac_rfl
      _ = (2*T)*(2*T) := by ac_rfl
  have hd : (2*T)*(2*T)≤3^T*3^T :=
    Nat.mul_le_mul (by have h:=powlin T; omega) (by have h:=powlin T; omega)
  have he : 3^(2*T)=3^T*3^T := by rw [show 2*T=T+T by omega,Nat.pow_add]
  rw [he]
  exact Nat.lt_of_le_of_lt ha (Nat.lt_of_lt_of_le hb (hc ▸ hd))

theorem increasing_mass (M : Nat → Nat)
    (h : ∀ i, M i+1≤M (i+1)) (i n : Nat) :
    M i+n≤M (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := h (i+n)
    rw [show i+(n+1)=i+n+1 by omega]
    omega

/-- A bounded atlas cannot sustain infinitely many C/E outputs of
positive-mass gate-only segments. The T-only self-contact case is
separate. Each C/E output has a base from a fixed finite set
(bounded by L); a preceding short T chain contributes at most R*U.
This theorem permits arbitrary changes of base and reset exponent. -/
theorem no_infinite_bounded_outputs
    (D R U L : Nat) (N M d b e : Nat → Nat)
    (hL : 0<L)
    (hb : ∀ i, 0<b i ∧ b i≤L)
    (hs : ∀ i, N i=b i*3^e i)
    (hm : ∀ i, N i=M i+d i)
    (hd : ∀ i, d i≤D)
    (hinc : ∀ i, M i+1≤M (i+1))
    (hupper : ∀ i, M (i+1)≤M i+(R+1)*U+e (i+1)) :
    False := by
  let B := D+(R+1)*U
  obtain ⟨H,hH,hbig⟩ := threshold_exists L B
  let I := L*3^H
  have hN (i : Nat) : i≤N i := by
    have hh := increasing_mass M hinc 0 i
    simp only [Nat.zero_add] at hh
    have he := hm i
    omega
  have hexp (i : Nat) (hi : I≤i) : H≤e i := by
    by_cases h : H≤e i
    · exact h
    · have hp : 3^e i<3^H := Nat.pow_lt_pow_right (by decide) (by omega)
      have hh := Nat.mul_lt_mul_of_pos_left hp hL
      have hh' : N i≤L*3^e i := by
        rw [hs i]
        exact Nat.mul_le_mul_right _ (hb i).2
      have hni := hN i
      change L*3^H≤i at hi
      omega
  have hlock (i : Nat) (hi : I≤i) : N i=N (i+1) := by
    have he := hexp (i+1) (by omega)
    have hth := threshold_up L B H hH hbig (e (i+1)-H)
    rw [show H+(e (i+1)-H)=e (i+1) by omega] at hth
    have hh := output_closeness (N i) (N (i+1)) (d i) (d (i+1))
      (M i) (M (i+1)) D R U (e (i+1)) (hm i) (hm (i+1))
      (hd i) (hd (i+1)) (by have h:=hinc i; omega) (hupper i)
    exact lacunary_scale_lock L B (b i) (b (i+1)) (e i) (e (i+1))
      (N i) (N (i+1)) hL (hb i).2 (hb (i+1)).1 (hs i) (hs (i+1))
      (by dsimp [B]; omega) (by dsimp [B]; omega) hth
  have hall (n : Nat) : N (I+n)=N I := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := hlock (I+n) (by omega)
      rw [show I+(n+1)=I+n+1 by omega,← hh,ih]
  have hlast := hall (D+1)
  have hgrow := increasing_mass M hinc I (D+1)
  have hl := locked_segment_bound (N I) D (M I) (M (I+(D+1)))
    (d I) (d (I+(D+1))) (D+1) (hm I) (by rw [← hlast]; exact hm _)
    (hd I) hgrow
  omega

#print axioms threshold_exists
#print axioms no_infinite_bounded_outputs

end H023.GateMass
