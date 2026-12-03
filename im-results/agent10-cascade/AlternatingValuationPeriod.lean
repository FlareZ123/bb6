import Std
namespace BB6.Agent10AlternatingValuationPeriod
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def cutoff : Nat → Nat
  | 3 => 179
  | 4 => 72
  | 5 => 35
  | 6 => 26
  | 7 => 22
  | _ => 0

/-- Integer tail propagation for the two-gap exponential bounds. -/
theorem exp_tail {L R p q n s : Nat} (h : R*q^n ≤ L*p^n)
    (hpq : q ≤ p) (hns : n ≤ s) : R*q^s ≤ L*p^s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hns
  rw [Nat.pow_add,Nat.pow_add]
  calc
    R*(q^n*q^j) = (R*q^n)*q^j := by ac_rfl
    _ ≤ (L*p^n)*p^j := Nat.mul_le_mul h (Nat.pow_le_pow_left hpq _)
    _ = L*(p^n*p^j) := by ac_rfl

theorem cutoff3 {s : Nat} (h : 2^24*(2^12)^s < (2^148*3^24)*(3^7)^s) : s < 179 := by
  by_cases hn : s<179
  · exact hn
  have h' := exp_tail (n:=179) (s:=s) (L:=2^24) (R:=2^148*3^24) (p:=2^12) (q:=3^7)
    (by decide +kernel) (by decide) (by omega)
  exact False.elim (Nat.not_lt_of_ge h' h)

theorem cutoff_other {b s : Nat} (hb : 4≤b) (hb' : b≤7)
    (h : 2^(6*b)*(2^(3*b))^s < (2^(3*(4*b+1))*3^(6*b))*(3^(b+3))^s) : s < cutoff b := by
  have hb'' : b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
  rcases hb'' with rfl|rfl|rfl|rfl
  · by_cases hn : s<cutoff 4
    · exact hn
    have h' := exp_tail (n:=cutoff 4) (s:=s) (L:=2^(6*4)) (R:=2^(3*(4*4+1))*3^(6*4)) (p:=2^(3*4)) (q:=3^(4+3))
      (by decide +kernel) (by decide) (Nat.le_of_not_gt hn)
    exact False.elim (Nat.not_lt_of_ge h' h)
  · by_cases hn : s<cutoff 5
    · exact hn
    have h' := exp_tail (n:=cutoff 5) (s:=s) (L:=2^(6*5)) (R:=2^(3*(4*5+1))*3^(6*5)) (p:=2^(3*5)) (q:=3^(5+3))
      (by decide +kernel) (by decide) (Nat.le_of_not_gt hn)
    exact False.elim (Nat.not_lt_of_ge h' h)
  · by_cases hn : s<cutoff 6
    · exact hn
    have h' := exp_tail (n:=cutoff 6) (s:=s) (L:=2^(6*6)) (R:=2^(3*(4*6+1))*3^(6*6)) (p:=2^(3*6)) (q:=3^(6+3))
      (by decide +kernel) (by decide) (Nat.le_of_not_gt hn)
    exact False.elim (Nat.not_lt_of_ge h' h)
  · by_cases hn : s<cutoff 7
    · exact hn
    have h' := exp_tail (n:=cutoff 7) (s:=s) (L:=2^(6*7)) (R:=2^(3*(4*7+1))*3^(6*7)) (p:=2^(3*7)) (q:=3^(7+3))
      (by decide +kernel) (by decide) (Nat.le_of_not_gt hn)
    exact False.elim (Nat.not_lt_of_ge h' h)

/-- The gap gcd bounds combine even if the two segment valuation sums vary. -/
theorem cubic_gap_bound {g C t d A : Nat} (hA : A=2*t+d)
    (ht : g≤C*3^t) (hd : g≤C*3^d) : g^3≤C^3*3^A := by
  calc
    _ = g^2*g := by rw [← Nat.pow_succ]
    _ ≤ (C*3^t)^2*(C*3^d) := Nat.mul_le_mul (Nat.pow_le_pow_left ht 2) hd
    _ = _ := by
      rw [hA,Nat.mul_pow,← Nat.pow_mul,Nat.pow_add,show 2*t=t*2 by omega,show C^3=C^2*C by rw [← Nat.pow_succ]]
      ac_rfl

/-- The stronger special bound for three repetitions. -/
theorem quartic_gap_bound {g C s e : Nat} (he : 4*e≤3*s) (hg : g≤C*3^e) : g^4≤C^4*3^(3*s) := by
  calc
    _ ≤ (C*3^e)^4 := Nat.pow_le_pow_left hg 4
    _ = C^4*3^(e*4) := by rw [Nat.mul_pow,Nat.pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

def absDiff (a b : Nat) : Nat := a-b+(b-a)
def betaDen (u v : Nat) : Nat :=
  let V := absDiff (2^(u+v+2)) (3^(u+v))
  V / V.gcd (3^u+2^(u+1))
def dmin (A : Nat) : Nat := (3^A).log2+1-A

def common (b s D : Nat) : Bool :=
  let A := b*s
  let L := 2*b
  decide (0<D ∧ D≤A ∧ 3^A<2^(A+D) ∧ 2^(A+L+D)<3^(A+L) ∧
    1<(2^(A+L+D)-3^A).gcd ((2^D-1)^2))

def survivors : List (Nat × Nat × Nat × Nat) :=
  [(3,1,2,8),(3,1,3,8),
   (4,1,2,8),
   (5,1,2,12),(5,1,3,16),(5,1,7,28),
   (6,1,2,12),(6,1,2,15),(6,1,2,16),(6,1,3,16),
   (7,1,2,16),(7,1,2,20),(7,1,3,24)]

def aggregateCheck : Bool :=
  [3,4,5,6,7].all fun b =>
    (List.range (cutoff b)).all fun s =>
      (List.range (2*b)).all fun i =>
        let D := dmin (b*s)+i
        if common b s D then
          (List.range s).all fun u =>
            let v := s-u
            if 0<u ∧ u<v ∧ (D*(2^D-1)) % betaDen u v=0 then
              survivors.contains (b,u,v,D)
            else true
        else true

theorem aggregate_checked : aggregateCheck=true := by decide +kernel

/-- All feasible D are in the checked interval, without floating-point logs. -/
theorem D_range {A D b : Nat} (hb : 0<b)
    (hlo : 3^A<2^(A+D)) (hhi : 2^(A+2*b+D)<3^(A+2*b)) :
    D≥dmin A ∧ D<dmin A+2*b := by
  have hp : 3^A ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  have hlog : A≤(3^A).log2 := (Nat.le_log2 hp).2 (Nat.pow_le_pow_left (by decide) _)
  have hdlo := (Nat.log2_lt hp).2 hlo
  have hpow : 3^(A+2*b)<2^((3^A).log2+1+4*b) := by
    rw [Nat.pow_add 3 A (2*b)]
    have he := Nat.pow_add 2 ((3^A).log2+1) (4*b)
    rw [he]
    have h3 : 3^(2*b)≤2^(4*b) := by
      rw [Nat.pow_mul,Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (by decide))) (Nat.mul_le_mul_left _ h3)
  have hdhi := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1 (Nat.lt_trans hhi hpow)
  unfold dmin
  omega

theorem aggregate_survivor {b u v D : Nat}
    (hb : 3≤b) (hb' : b≤7) (hu : 0<u) (huv : u<v)
    (hs : u+v<cutoff b) (hcom : common b (u+v) D=true)
    (hr : betaDen u v ∣ D*(2^D-1)) : (b,u,v,D) ∈ survivors := by
  have hbb : b ∈ [3,4,5,6,7] := by simp; omega
  have h1 := List.all_eq_true.mp aggregate_checked b hbb
  have h2 := List.all_eq_true.mp h1 (u+v) (List.mem_range.mpr hs)
  have hco : 0<D ∧ D≤b*(u+v) ∧ 3^(b*(u+v))<2^(b*(u+v)+D) ∧
      2^(b*(u+v)+2*b+D)<3^(b*(u+v)+2*b) ∧
      1<(2^(b*(u+v)+2*b+D)-3^(b*(u+v))).gcd ((2^D-1)^2) := of_decide_eq_true hcom
  have hdr := D_range (by omega : 0<b) hco.2.2.1 hco.2.2.2.1
  have h3 := List.all_eq_true.mp h2 (D-dmin (b*(u+v))) (List.mem_range.mpr (by omega))
  simp only [show dmin (b*(u+v))+(D-dmin (b*(u+v)))=D by omega, hcom, ite_true] at h3
  have h4 := List.all_eq_true.mp h3 u (List.mem_range.mpr (by omega))
  simp only [show u+v-u=v by omega, Nat.mod_eq_zero_of_dvd hr,hu,huv, and_self, ite_true] at h4
  exact List.contains_iff_mem.mp h4

def admissible (a d : Nat) : Bool := decide (3*3^a<2^(a+2+d) ∧ 2^(a+d)<2*3^a)
def opts (a : Nat) : List Nat := (List.range (a+1)).filter (admissible a)
def words (u v : Nat) : Nat → List (List (Nat × Nat))
  | 0 => [[]]
  | b+1 => (opts u).flatMap fun d => (opts v).flatMap fun e => (words u v b).map ((u,d)::(v,e)::·)
def affineStep (s : Nat × Nat × Nat) (t : Nat × Nat) : Nat × Nat × Nat :=
  let (P,R,S) := s
  let (a,d) := t
  (P*2^(a+1+d),R*3^a,3^a*(S+P))
def fixedPoint (w : List (Nat × Nat)) : Nat × Nat :=
  let (P,R,S) := w.foldl affineStep (1,1,0)
  (P-R,S)
def strictPoint (w : List (Nat × Nat)) : Bool :=
  let (Q,n) := fixedPoint w
  decide (Q<2*n ∧ n<Q)
def candidate (D : Nat) (w : List (Nat × Nat)) : Bool :=
  let (Q,n) := fixedPoint w
  let q := Q/Q.gcd n
  decide ((w.map Prod.snd).sum=D ∧ 1<q ∧ (2^D-1)^2 % q=0) &&
    (List.range w.length).all (fun i => strictPoint (w.drop i ++ w.take i))
def finalCheck : Bool := survivors.all fun (b,u,v,D) => (words u v b).all fun w => !candidate D w

theorem final_checked : finalCheck=true := by decide +kernel

theorem excludes {b u v D : Nat} {w : List (Nat × Nat)}
    (hb : 3≤b) (hb' : b≤7) (hu : 0<u) (huv : u<v)
    (hs : u+v<cutoff b) (hcom : common b (u+v) D=true)
    (hr : betaDen u v ∣ D*(2^D-1)) (hw : w∈words u v b) : candidate D w=false := by
  have h := List.all_eq_true.mp final_checked _ (aggregate_survivor hb hb' hu huv hs hcom hr)
  exact (Bool.not_eq_true' _).mp (List.all_eq_true.mp h _ hw)

#print axioms exp_tail
#print axioms cutoff3
#print axioms cutoff_other
#print axioms cubic_gap_bound
#print axioms quartic_gap_bound
#print axioms aggregate_checked
#print axioms aggregate_survivor
#print axioms final_checked
#print axioms excludes
end BB6.Agent10AlternatingValuationPeriod
