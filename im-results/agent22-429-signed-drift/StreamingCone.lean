import Lean

namespace StreamingCone

/-- Little-endian signed radix-16 polynomial. -/
def eval16 : List Int → Int
  | [] => 0
  | c::cs => c+16*eval16 cs

/-- Quotient and nonzero-remainder bit, computed without storing the
large radix power or the entire evaluated polynomial. -/
def carry (init : Int) : List Int → Int × Bool
  | [] => (init,false)
  | c::cs =>
    let x := init+c
    let tail := carry (x/16) cs
    (tail.1,tail.2 || x%16 != 0)

theorem carry_correct (init : Int) (cs : List Int) :
    ∃ r : Int, 0≤r ∧ r<16^cs.length ∧
      init+eval16 cs=16^cs.length*(carry init cs).1+r ∧
      ((carry init cs).2=true ↔ 0<r) := by
  induction cs generalizing init with
  | nil => exact ⟨0,by simp [eval16,carry]⟩
  | cons c cs ih =>
    let x := init+c
    let q := x/16
    let r0 := x%16
    obtain ⟨r,hr0,hrlt,he,hflag⟩ := ih q
    have hx : x=16*q+r0 := by dsimp [q,r0,x]; omega
    have hr0low : 0≤r0 := by dsimp [r0]; omega
    have hr0hi : r0<16 := by dsimp [r0]; omega
    refine ⟨16*r+r0,by omega,?_,?_,?_⟩
    · simp only [List.length_cons,Int.pow_succ]
      rw [Int.mul_comm (16^cs.length) 16]
      omega
    · simp only [List.length_cons,eval16,carry]
      change init+(c+16*eval16 cs)=16^(cs.length+1)*(carry q cs).1+(16*r+r0)
      rw [Int.pow_succ,Int.mul_comm (16^cs.length) 16,Int.mul_assoc]
      have hh := congrArg (fun x : Int => 16*x) he
      simp only [Int.mul_add] at hh
      dsimp [x] at hx
      omega
    · simp only [carry,Bool.or_eq_true]
      change ((carry q cs).2=true ∨ (r0 != 0)=true) ↔ 0<16*r+r0
      simp only [bne_iff_ne,hflag]
      omega

/-- Comparison with a multiple of the radix: only the carry quotient
and, for a strict lower bound, a single remainder bit are needed. -/
theorem compare_upper {M q r k : Int} (hM : 0<M) (hr0 : 0≤r) (hrM : r<M) :
    M*q+r<M*k ↔ q<k := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hle : k≤q := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hle (show 0≤M by omega)
    omega
  · intro h
    have hle : q+1≤k := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hle (show 0≤M by omega)
    rw [Int.mul_add,Int.mul_one] at hm
    omega

theorem compare_lower {M q r k : Int} (hM : 0<M) (hr0 : 0≤r) (hrM : r<M) :
    M*k<M*q+r ↔ k<q ∨ k=q ∧ 0<r := by
  constructor
  · intro h
    rcases Int.lt_trichotomy k q with h1|h1|h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1,by rw [h1] at h; omega⟩
    · have hle : q+1≤k := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hle (show 0≤M by omega)
      rw [Int.mul_add,Int.mul_one] at hm
      omega
  · intro h
    rcases h with h|⟨h,h'⟩
    · have hm := Int.mul_lt_mul_of_pos_left h hM
      omega
    · rw [h]; omega

private theorem eval_scale (c : Int) (xs : List Int) :
    eval16 (xs.map (fun x => c*x))=c*eval16 xs := by
  induction xs with
  | nil => simp [eval16]
  | cons x xs ih =>
    simp only [List.map_cons,eval16,ih,Int.mul_add]
    congr 1
    ac_rfl

/-- Exact seed-cone check on a list of small signed coefficients. -/
theorem cone_iff (a b L e : Int) (cs : List Int) :
    let M : Int := 16^cs.length
    let B := eval16 cs
    let c1 := carry 0 cs
    let c2 := carry (b-L) (cs.map (fun x => 3*x))
    (0<M*e-B ∧ 3*(M*e-B)<a*M+b-L) ↔
    (c1.1<e ∧ (3*e-a<c2.1 ∨ 3*e-a=c2.1 ∧ c2.2=true)) := by
  dsimp only
  let M : Int := 16^cs.length
  let B := eval16 cs
  let c1 := carry 0 cs
  let c2 := carry (b-L) (cs.map (fun x => 3*x))
  change (0<M*e-B ∧ 3*(M*e-B)<a*M+b-L) ↔
    (c1.1<e ∧ (3*e-a<c2.1 ∨ 3*e-a=c2.1 ∧ c2.2=true))
  have hM : 0<M := Int.pow_pos (by decide)
  obtain ⟨r1,h10,h1M,h1,_⟩ := carry_correct 0 cs
  obtain ⟨r2,h20,h2M,h2,hflag⟩ := carry_correct (b-L) (cs.map (fun x => 3*x))
  simp only [Int.zero_add] at h1
  simp only [List.length_map,eval_scale] at h2M h2
  change B=M*c1.1+r1 at h1
  change b-L+3*B=M*c2.1+r2 at h2
  change (c2.2=true ↔ 0<r2) at hflag
  have hpos : 0<M*e-B ↔ c1.1<e := by
    rw [h1,show (0<M*e-(M*c1.1+r1)) = (M*c1.1+r1<M*e) by apply propext; omega]
    exact compare_upper hM h10 h1M
  have hcone : 3*(M*e-B)<a*M+b-L ↔ M*(3*e-a)<b-L+3*B := by
    rw [Int.mul_sub, Int.mul_sub]
    have hh : 3*(M*e)=M*(3*e) := by ac_rfl
    rw [hh, Int.mul_comm M a]
    omega
  rw [hpos,hcone,h2,compare_lower hM h20 h2M,hflag]

#print axioms carry_correct
#print axioms cone_iff
end StreamingCone
