import CubicGrowth
namespace BB6.Agent46NeedleCubic

/-- Exact affine scaling of differences when two successful edges have the
same valuation. -/
theorem matched_edge_scale (v x y X Y g G u U : Nat)
    (hx : x = 2^v*u) (hy : y = 2^v*U)
    (hg : 2*g+3 = 2*v+3*u) (hG : 2*G+3 = 2*v+3*U)
    (hs : X=x+g) (hS : Y=y+G) (hlt : x<y) :
    2^(v+1)*(Y-X) = (2^(v+1)+3)*(y-x) := by
  have p : 0 < 2^v := Nat.pow_pos (by decide)
  have uu : u < U := by
    rw [hx,hy] at hlt
    exact (Nat.mul_lt_mul_left p).mp hlt
  have eq1 : 2*(G-g) = 3*(U-u) := by omega
  have eq2 : y-x = 2^v*(U-u) := by rw [hx,hy,Nat.mul_sub_left_distrib]
  have eq3 : 3*(y-x) = 2^(v+1)*(G-g) := by
    rw [eq2,Nat.pow_succ,Nat.mul_assoc,eq1,← Nat.mul_assoc,Nat.mul_comm 3 (2^v),Nat.mul_assoc]
  have he : Y-X=(y-x)+(G-g) := by omega
  rw [he,Nat.mul_add,← eq3, Nat.add_mul]

/-- Pull a power of two backwards through one matched edge. -/
theorem scale_dvd (v h d e : Nat)
    (he : 2^(v+1)*e=(2^(v+1)+3)*d) (hd : 2^h ∣ e) :
    2^(h+(v+1)) ∣ d := by
  have hdiv : 2^(h+(v+1)) ∣ (2^(v+1)+3)*d := by
    rw [← he,Nat.add_comm h (v+1),Nat.pow_add]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) hd
  have odd : (2^(v+1)+3)%2=1 := by
    rw [Nat.pow_succ',Nat.add_mod,Nat.mul_mod]
    simp
  have co : Nat.Coprime 2 (2^(v+1)+3) := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec 2,odd]
    decide
  exact (co.pow_left _).dvd_of_dvd_mul_left hdiv

/-- A common word of length r transfers at least r*(h+1) additional
binary valuation from its endpoint difference to its initial difference. -/
theorem word_dvd (r h : Nat) (d v : Nat → Nat)
    (hv : ∀ t, t<r → h≤v t)
    (hs : ∀ t, t<r → 2^(v t+1)*d (t+1)=(2^(v t+1)+3)*d t)
    (hd : 2^h ∣ d r) : 2^(h+r*(h+1)) ∣ d 0 := by
  induction r generalizing d v with
  | zero => simpa using hd
  | succ r ih =>
    have ht := ih (fun t => d (t+1)) (fun t => v (t+1))
      (fun t ht => hv (t+1) (by omega))
      (fun t ht => by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hs (t+1) (by omega))
      (by simpa using hd)
    have hback := scale_dvd (v 0) (h+r*(h+1)) (d 0) (d 1) (hs 0 (by omega)) ht
    apply Nat.dvd_trans (Nat.pow_dvd_pow 2 ?_) hback
    rw [Nat.succ_mul]
    have := hv 0 (by omega)
    omega

/-- Base-n encoding of a finite valuation word. -/
def wordCode (n : Nat) (v : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => v i+n*wordCode n v (i+1) r

theorem wordCode_lt (n r i : Nat) (v : Nat → Nat)
    (hn : 0<n) (hv : ∀ t, t<r → v (i+t)<n) : wordCode n v i r < n^r := by
  induction r generalizing i with
  | zero => simp [wordCode]
  | succ r ih =>
    have ht := ih (i+1) (fun t ht => by
      have := hv (t+1) (by omega)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using this)
    have h0 : v i<n := by simpa using hv 0 (by omega)
    have hm := Nat.mul_le_mul_left n (show wordCode n v (i+1) r+1≤n^r by omega)
    rw [Nat.mul_add,Nat.mul_one] at hm
    rw [wordCode,Nat.pow_succ']
    omega

theorem wordCode_injective (n r i j : Nat) (v : Nat → Nat)
    (hn : 0<n) (hi : ∀ t, t<r → v (i+t)<n) (hj : ∀ t, t<r → v (j+t)<n)
    (he : wordCode n v i r=wordCode n v j r) :
    ∀ t, t<r → v (i+t)=v (j+t) := by
  induction r generalizing i j with
  | zero => intro t ht; omega
  | succ r ih =>
    have hi0 : v i<n := by simpa using hi 0 (by omega)
    have hj0 : v j<n := by simpa using hj 0 (by omega)
    rw [wordCode,wordCode] at he
    have hmod := congrArg (fun x : Nat => x%n) he
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi0,Nat.mod_eq_of_lt hj0] at hmod
    have htail : wordCode n v (i+1) r=wordCode n v (j+1) r := by
      apply Nat.mul_left_cancel hn
      omega
    intro t ht
    cases t with
    | zero => simpa using hmod
    | succ t =>
      have h := ih (i+1) (j+1)
        (fun s hs => by have := hi (s+1) (by omega); simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using this)
        (fun s hs => by have := hj (s+1) (by omega); simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using this)
        htail t (by omega)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

#print axioms matched_edge_scale
#print axioms scale_dvd
#print axioms word_dvd
#print axioms wordCode_lt
#print axioms wordCode_injective

/-- A block of n^r+r+1 successful steps with valuations below n has
   displacement satisfying the higher-order valuation-word growth bound. -/
theorem word_block_growth (n r : Nat) (b v u g : Nat → Nat)
    (hn : 0<n) (hr : 0<r)
    (hval : ∀ i, i < n^r+r+1 → v i<n)
    (hrep : ∀ i, i < n^r+r+1 → b i=2^(v i)*u i)
    (hgap : ∀ i, i < n^r+r+1 → 2*g i+3=2*v i+3*u i)
    (hu : ∀ i, i < n^r+r+1 → 3≤u i)
    (hstep : ∀ i, i < n^r+r+1 → b (i+1)=b i+g i) :
    2^r*(b 0)^(r+1) ≤ (b (n^r+r+1)-b 0)^(r+2) := by
  let L := n^r+r+1
  let Δ := b L-b 0
  have hpos : ∀ i, i<L → 3≤g i := by
    intro i hi
    have := hgap i hi
    have := hu i hi
    omega
  have hstrict : ∀ i, i<L → b i<b (i+1) := by
    intro i hi
    have := hpos i hi
    have := hstep i hi
    omega
  have hs := strict_prefix L b hstrict
  have hmono : ∀ i j, i≤j → j≤L → b i≤b j := by
    intro i j hij hj
    by_cases h : i=j
    · simp [h]
    · exact Nat.le_of_lt (hs i j (by omega) hj)
  have hgΔ : ∀ i, i<L → g i≤Δ := by
    intro i hi
    have h1 := hmono 0 i (by omega) (by omega)
    have h2 := hmono (i+1) L (by omega) (by omega)
    have h3 := hstep i hi
    dsimp [Δ]; omega
  have hΔ : 3≤Δ := Nat.le_trans (hpos 0 (by dsimp [L]; omega)) (hgΔ 0 (by dsimp [L]; omega))
  have huΔ : ∀ i, i<L → u i≤Δ := by
    intro i hi
    have := hgΔ i hi
    have := hgap i hi
    omega
  obtain ⟨k,hk,hmin⟩ := attained_min (n^r+r) v
  have hb : b 0≤2^(v k)*Δ := by
    have h1 := hmono 0 k (by omega) (by dsimp [L]; omega)
    rw [hrep k (by omega)] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (huΔ k (by dsimp [L]; omega)))
  have hdvd : ∀ i, i<L → 2^(v k) ∣ b i := by
    intro i hi
    rw [hrep i hi]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (hmin i (by dsimp [L] at hi; omega))) (Nat.dvd_mul_right _ _)
  obtain ⟨i,j,hij,hj,he⟩ := pigeon (n^r) (fun i => wordCode n v i r)
    (fun i hi => wordCode_lt n r i v hn (fun t ht => hval (i+t) (by omega)))
  have hword := wordCode_injective n r i j v hn
    (fun t ht => hval (i+t) (by omega)) (fun t ht => hval (j+t) (by omega)) he
  have hmatch : ∀ t, t<r →
      2^(v (i+t)+1)*(b (j+(t+1))-b (i+(t+1)))=
      (2^(v (i+t)+1)+3)*(b (j+t)-b (i+t)) := by
    intro t ht
    have h1 := hrep (j+t) (by omega)
    have h2 := hgap (j+t) (by omega)
    rw [← hword t ht] at h1 h2
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact matched_edge_scale (v (i+t)) (b (i+t)) (b (j+t)) (b (i+t+1)) (b (j+t+1))
      (g (i+t)) (g (j+t)) (u (i+t)) (u (j+t))
      (hrep (i+t) (by omega)) h1 (hgap (i+t) (by omega)) h2
      (hstep (i+t) (by omega)) (hstep (j+t) (by omega)) (hs (i+t) (j+t) (by omega) (by dsimp [L]; omega))
  have hd := word_dvd r (v k) (fun t => b (j+t)-b (i+t)) (fun t => v (i+t))
    (fun t ht => hmin (i+t) (by omega)) hmatch
    (Nat.dvd_sub (hdvd (j+r) (by dsimp [L]; omega)) (hdvd (i+r) (by dsimp [L]; omega)))
  simp only [Nat.add_zero] at hd
  have hdist : b j-b i≤Δ := by
    have h1 := hmono 0 i (by omega) (by dsimp [L]; omega)
    have h2 := hmono j L (by dsimp [L]; omega) (by omega)
    dsimp [Δ]; omega
  have hdiff : 0<b j-b i := by have := hs i j hij (by dsimp [L]; omega); omega
  have hp := Nat.le_trans (Nat.le_of_dvd hdiff hd) hdist
  have hexp : v k+r*(v k+1)=v k*(r+1)+r := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one,Nat.mul_comm r (v k)]
    omega
  rw [hexp,Nat.pow_add,Nat.pow_mul,Nat.mul_comm] at hp
  have hbpow := Nat.pow_le_pow_left hb (r+1)
  have hleft := Nat.mul_le_mul_left (2^r) hbpow
  have hright := Nat.mul_le_mul_right (Δ^(r+1)) hp
  calc
    2^r*(b 0)^(r+1) ≤ 2^r*(2^(v k)*Δ)^(r+1) := hleft
    _ = (2^r*(2^(v k))^(r+1))*Δ^(r+1) := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ Δ*Δ^(r+1) := hright
    _ = Δ^(r+2) := (Nat.pow_succ' (m:=Δ) (n:=r+1)).symm

#print axioms word_block_growth
end BB6.Agent46NeedleCubic
