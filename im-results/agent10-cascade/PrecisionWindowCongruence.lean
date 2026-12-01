import Lean

namespace BB6.Agent10.PrecisionWindowCongruence

/-- An ordinary adjacent signed-residue relation.  The denominator exponent
    is t+1+w for the outgoing valuation t and the next deficit width w. -/
structure Step where
  t : Nat
  w : Nat
  d : Int

def Step.a (p : Step) : Int := 2^(p.t+1)
def Step.s (p : Step) : Int := 3^(p.t+1)
def Step.den (p : Step) : Int := 2^(p.t+1+p.w)
def Step.c (p : Step) : Int := p.s-p.a
def Step.e (p : Step) : Int := -2*p.a*p.d

structure Summary where
  h : Nat
  C : Int
  S : Int
  E : Int

/-- Right-to-left composition of the affine window identity. -/
def summarize : List Step → Summary
  | [] => ⟨0,0,1,0⟩
  | p::ps =>
    let z := summarize ps
    ⟨p.t+1+p.w+z.h, p.den*z.C+z.S*p.c,
      z.S*p.s, p.den*(z.E+2*p.d*z.C)+z.S*p.e⟩

def Follows : List Step → Int → Int → Int → Prop
  | [], _, q, qf => qf=q
  | p::ps, v, q, qf =>
    ∃ q1, p.den*q1=p.c*v+p.s*q+p.e ∧
      Follows ps (v+2*p.d) q1 qf

/-- The complete arbitrary-length signed identity; no bounds on window
    widths, valuations or level increments enter the algebra. -/
theorem summarize_sound_cert (ps : List Step) (v q qf : Int)
    (ht : Follows ps v q qf) :
    (2:Int)^(summarize ps).h*qf =
      (summarize ps).C*v+(summarize ps).S*q+(summarize ps).E := by
  induction ps generalizing v q qf with
  | nil => simpa [Follows,summarize] using ht
  | cons p ps ih =>
    obtain ⟨q1,h1,hrest⟩ := ht
    have htail := ih (v+2*p.d) q1 qf hrest
    let z := summarize ps
    change (2:Int)^z.h*qf=z.C*(v+2*p.d)+z.S*q1+z.E at htail
    change (2:Int)^(p.t+1+p.w+z.h)*qf =
      (p.den*z.C+z.S*p.c)*v+(z.S*p.s)*q+
        (p.den*(z.E+2*p.d*z.C)+z.S*p.e)
    rw [Int.pow_add]
    change p.den*(2:Int)^z.h*qf=_
    calc
      p.den*(2:Int)^z.h*qf = p.den*((2:Int)^z.h*qf) := by grind
      _ = p.den*(z.C*(v+2*p.d)+z.S*q1+z.E) := by rw [htail]
      _ = p.den*z.C*v+z.S*(p.den*q1)+p.den*(z.E+2*p.d*z.C) := by grind
      _ = _ := by rw [h1]; grind

private theorem three_pow_odd (n : Nat) : (3:Int)^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ,Int.mul_emod,ih]; decide

private theorem step_s_odd (p : Step) : p.s%2=1 := three_pow_odd (p.t+1)

private theorem step_a_even (p : Step) : p.a%2=0 := by
  unfold Step.a
  rw [Int.pow_succ,Int.mul_emod]
  simp

private theorem step_den_even (p : Step) : p.den%2=0 := by
  unfold Step.den
  rw [show p.t+1+p.w=p.t+p.w+1 by omega,Int.pow_succ,Int.mul_emod]
  simp

private theorem step_c_odd (p : Step) : p.c%2=1 := by
  unfold Step.c
  rw [Int.sub_emod,step_s_odd,step_a_even]
  decide

theorem summarize_s_odd_cert (ps : List Step) : (summarize ps).S%2=1 := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    change ((summarize ps).S*p.s)%2=1
    rw [Int.mul_emod,ih,step_s_odd]
    decide

theorem summarize_c_odd_cert (p : Step) (ps : List Step) :
    (summarize (p::ps)).C%2=1 := by
  change (p.den*(summarize ps).C+(summarize ps).S*p.c)%2=1
  rw [Int.add_emod,Int.mul_emod p.den _,Int.mul_emod (summarize ps).S _,
    step_den_even,summarize_s_odd_cert,step_c_odd]
  simp

private theorem two_cancel (a x : Int) (ha : a%2=1)
    (h : (2:Int)∣a*x) : (2:Int)∣x := by
  rw [Int.dvd_iff_emod_eq_zero] at h ⊢
  rw [Int.mul_emod,ha] at h
  omega

private theorem pow2_cancel (n : Nat) (a x : Int) (ha : a%2=1)
    (h : (2:Int)^n∣a*x) : (2:Int)^n∣x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h2 : (2:Int)∣a*x := by
      apply Int.dvd_trans _ h
      rw [Int.pow_succ]
      exact Int.dvd_mul_left _ _
    obtain ⟨z,hz⟩ := two_cancel a x ha h2
    obtain ⟨y,hy⟩ := h
    rw [hz,Int.pow_succ] at hy
    have he : a*z=(2:Int)^n*y := by grind
    obtain ⟨b,hb⟩ := ih z ⟨y,he⟩
    refine ⟨b,?_⟩
    rw [hz,hb,Int.pow_succ]
    ac_rfl

/-- At fixed nonempty window data and initial signed q, the initial
    seam is determined modulo the entire product of denominators. -/
theorem same_q_congruence_cert (p : Step) (ps : List Step)
    (v v' q qf qf' : Int)
    (h : Follows (p::ps) v q qf) (h' : Follows (p::ps) v' q qf') :
    (2:Int)^(summarize (p::ps)).h∣v'-v := by
  let z := summarize (p::ps)
  have h1 := summarize_sound_cert (p::ps) v q qf h
  have h2 := summarize_sound_cert (p::ps) v' q qf' h'
  change (2:Int)^z.h*qf=z.C*v+z.S*q+z.E at h1
  change (2:Int)^z.h*qf'=z.C*v'+z.S*q+z.E at h2
  have hd : (2:Int)^z.h∣z.C*(v'-v) := by
    refine ⟨qf'-qf,?_⟩
    grind
  exact pow2_cancel z.h z.C (v'-v) (summarize_c_odd_cert p ps) hd

theorem close_level_unique_cert (p : Step) (ps : List Step)
    (v v' q qf qf' : Int)
    (h : Follows (p::ps) v q qf) (h' : Follows (p::ps) v' q qf')
    (hsmall : (v'-v).natAbs < ((2:Int)^(summarize (p::ps)).h).natAbs) :
    v'=v := by
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (same_q_congruence_cert p ps v v' q qf qf' h h') hsmall
  omega

#print axioms summarize_sound_cert
#print axioms summarize_s_odd_cert
#print axioms summarize_c_odd_cert
#print axioms same_q_congruence_cert
#print axioms close_level_unique_cert

end BB6.Agent10.PrecisionWindowCongruence
