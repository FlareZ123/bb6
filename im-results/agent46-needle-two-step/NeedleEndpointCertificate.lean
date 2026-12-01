import NeedleWord
import NeedleCongruence

namespace NeedleEndpointCertificate
open NeedleWord

def D (v : Nat) : Int := (2:Int)^(v+1)+3

def localC (v : Nat) : Int := (2:Int)^v*(2*(v:Int)-3)

def correction : List Nat → Int
  | [] => 0
  | v::w => (L w:Int)*localC v+(2:Int)^(v+1)*correction w

theorem cancel_pow2 (s l : Nat) (x : Int) (hc : (2^s).Coprime l)
    (h : (2:Int)^s ∣ (l:Int)*x) : (2:Int)^s ∣ x := by
  have hn := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow,Int.natAbs_mul] at hn
  simp at hn
  change 2^s ∣ l*x.natAbs at hn
  have hn' := hc.dvd_of_dvd_mul_left hn
  apply Int.natAbs_dvd_natAbs.mp
  simpa [Int.natAbs_pow] using hn'

theorem edge_affine (v q p b : Nat)
    (hp : p=2^v*(2*q+3)) (hb : b=p+v+3*(q+1)) :
    (2:Int)^(v+1)*(b:Int)=D v*(p:Int)+localC v := by
  subst p
  subst b
  simp only [D,localC,Int.pow_succ]
  push_cast
  grind

/-- A single affine divisibility test fixes the exact valuation and a
    legal odd part >=3, provided the initial counter is large enough. -/
theorem edge_of_div (v p : Nat) (hp : 2^(v+1)≤p)
    (hd : (2:Int)^(v+1) ∣ D v*(p:Int)+localC v) :
    ∃ q : Nat, p=2^v*(2*q+3) := by
  obtain ⟨k,hk⟩ := hd
  have hd3 : (2:Int)^(v+1) ∣ (3:Nat)*((p:Int)-(2:Int)^v) := by
    refine ⟨k-(p:Int)-(v:Int),?_⟩
    simp only [D,localC,Int.pow_succ] at hk ⊢
    grind
  have hc : (2^(v+1)).Coprime 3 := (show (2:Nat).Coprime 3 by decide).pow_left _
  obtain ⟨t,ht⟩ := cancel_pow2 (v+1) 3 ((p:Int)-(2:Int)^v) hc hd3
  have hb : (2:Int)^(v+1)≤(p:Int) := by exact_mod_cast hp
  have hpos : 0<(2:Int)^v := Int.pow_pos (by decide : (0:Int)<2)
  rw [Int.pow_succ] at ht hb
  have ht1 : 1≤t := by
    by_cases h : 1≤t
    · exact h
    · have hh : (2:Int)^v*2*t≤0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  let q := (t-1).toNat
  have hq : (q:Int)=t-1 := Int.toNat_of_nonneg (by omega)
  refine ⟨q,?_⟩
  have he : (p:Int)=(2:Int)^v*(2*(q:Int)+3) := by
    rw [hq]
    grind
  exact_mod_cast he

theorem affine_of_path {w : List Nat} {p c : Nat} (h : Path w p c) :
    (2:Int)^S w*(c:Int)=(L w:Int)*(p:Int)+correction w := by
  induction h with
  | nil p => simp [S,L,correction]
  | @cons w p b c v q hp hb rest ih =>
    have he := edge_affine v q p b hp hb
    simp only [S,L,correction,Int.pow_add]
    push_cast
    dsimp [D] at he
    grind

/-- The converse uses only a guard on the starting counter, not any
    intermediate valuation checks. The final affine equality implies every
    intermediate divisibility because the suffix multiplier is odd. -/
theorem path_of_affine (w : List Nat) (p c : Nat)
    (guard : ∀ v ∈ w, 2^(v+1)≤p)
    (he : (2:Int)^S w*(c:Int)=(L w:Int)*(p:Int)+correction w) :
    Path w p c := by
  induction w generalizing p c with
  | nil =>
    simp [S,L,correction] at he
    have hcp : c=p := by exact_mod_cast he
    subst c
    exact Path.nil p
  | cons v w ih =>
    have he' := he
    simp only [S,L,correction,Int.pow_add] at he'
    push_cast at he'
    have hdiv : (2:Int)^(v+1) ∣ (L w:Int)*(D v*(p:Int)+localC v) := by
      refine ⟨(2:Int)^S w*(c:Int)-correction w,?_⟩
      dsimp [D]
      grind
    have hcop := Nat.coprime_comm.mp
      (NeedleCongruence.odd_coprime_pow (L w) (v+1) (product_odd w))
    have hed := cancel_pow2 (v+1) (L w) (D v*(p:Int)+localC v) hcop hdiv
    obtain ⟨q,hq⟩ := edge_of_div v p (guard v (by simp)) hed
    let b := p+v+3*(q+1)
    have hfirst := edge_affine v q p b hq rfl
    have hrestmul : (2:Int)^(v+1)*((2:Int)^S w*(c:Int)-
        ((L w:Int)*(b:Int)+correction w))=0 := by
      dsimp [D] at hfirst
      grind
    have hnonzero : (2:Int)^(v+1)≠0 := by
      exact Int.ne_of_gt (Int.pow_pos (by decide : (0:Int)<2))
    have hrest : (2:Int)^S w*(c:Int)=(L w:Int)*(b:Int)+correction w := by
      rcases Int.mul_eq_zero.mp hrestmul with hz|hz
      · exact False.elim (hnonzero hz)
      · omega
    have hguard : ∀ u ∈ w, 2^(u+1)≤b := by
      intro u hu
      have hh := guard u (by simp [hu])
      dsimp [b]
      omega
    exact Path.cons v q hq rfl (ih b c hguard hrest)

/-- Exact endpoint certificate with a max-valuation start guard. -/
theorem endpoint_certificate (w : List Nat) (p c : Nat)
    (guard : ∀ v ∈ w, 2^(v+1)≤p) :
    Path w p c ↔ (2:Int)^S w*(c:Int)=(L w:Int)*(p:Int)+correction w := by
  exact ⟨affine_of_path,path_of_affine w p c guard⟩

theorem weight_mem (w : List Nat) (v : Nat) (h : v∈w) : v+1≤S w := by
  induction w with
  | nil => simp at h
  | cons u w ih =>
    simp only [List.mem_cons] at h
    rcases h with h|h
    · simp [S,h]
    · have hh := ih h
      simp only [S]
      omega

/-- The stronger bit-budget condition used by the recursive solver
    automatically supplies all guards. -/
theorem budget_certificate (w : List Nat) (p c : Nat) (hp : 2^S w≤p) :
    Path w p c ↔ (2:Int)^S w*(c:Int)=(L w:Int)*(p:Int)+correction w := by
  apply endpoint_certificate w p c
  intro v hv
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<(2:Nat))
    (weight_mem w v hv)) hp

#print axioms edge_of_div
#print axioms affine_of_path
#print axioms path_of_affine
#print axioms endpoint_certificate
#print axioms budget_certificate
end NeedleEndpointCertificate
