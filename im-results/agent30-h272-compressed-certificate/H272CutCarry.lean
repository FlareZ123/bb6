import H272CutPairs

namespace H272CutCarry
open H272CutPairs
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def Q : Int := 309485009821345068724781056
def P : Int := 268435456
def cut : Int := 2166395068749415480805031936

theorem q_eq : pow4 44=Q := by decide
theorem p_eq : pow4 14=P := by decide
theorem cut_eq : cut=7*Q-P := by decide

/-- At the reversed pair boundary the preceding rank has residue two less. -/
def backDelta (eps v : Int) (e : Bool) : Int :=
  if e then (if (eps-v)%4=1 then 10 else 14) else 6

def backBias (eps v : Int) (e : Bool) : Int :=
  if e then (if (eps-v)%4=1 then 10 else 26) else 0

def backTerm (eps v : Int) (e : Bool) : Int :=
  if e then 2*P-2*eps+2*(v+backDelta eps v e)+backBias eps v e else 0

def backWeight (eps : Int) (v : Int) : List Bool → Int
  | [] => 0
  | e::es => backTerm eps v e+4*backWeight eps (v+backDelta eps v e) es

theorem backTerm_even (eps v : Int) (e : Bool) : (backTerm eps v e)%2=0 := by
  cases e <;> simp [backTerm,backBias] <;> split <;> omega

theorem backWeight_even (eps v : Int) (es : List Bool) : (backWeight eps v es)%2=0 := by
  cases es with
  | nil => rfl
  | cons e es =>
    have h := backTerm_even eps v e
    simp [backWeight]
    omega

/-- Exact reverse polynomial, with the large rank term separated. -/
theorem backward_identity {es : List Bool} {s a t b : Int}
    (h : PairPath es s a t b) (eps v : Int) (ht : t=cut+eps-v) :
    b=pow4 es.length*a-14*Q*cantor es+backWeight eps v es := by
  induction h generalizing v with
  | nil => simp [pow4,cantor,backWeight]
  | @snoc es s a u w t b e hp he ih =>
    obtain ⟨ht',hb⟩ := he
    have hd := delta_bounds u e
    have hc : u%4=3 ↔ (eps-v)%4=1 := by unfold cut at ht; omega
    have hdelta : delta u e=backDelta eps v e := by
      cases e <;> simp [delta,backDelta,hc]
    have hbias : bias u e=backBias eps v e := by
      cases e <;> simp [bias,backBias,hc]
    have hu : u=cut+eps-(v+backDelta eps v e) := by omega
    have hh := ih (v+backDelta eps v e) hu
    rw [hbias] at hb
    have hmul : Q*(4*cantor es)=4*(Q*cantor es) := by
      rw [←Int.mul_assoc,Int.mul_comm Q 4,Int.mul_assoc]
    cases e <;> simp [pow4,cantor,backWeight,backTerm,bit,Int.mul_add,Int.mul_assoc] at *
    all_goals try rw [hmul]
    all_goals simp [backDelta,backBias] at *
    all_goals simp only [cut,Q,P] at *
    all_goals omega

theorem forward_center {fs : List Bool} {s a t b eps : Int}
    (h : PairPath fs s a t b) (hlen : fs.length=44) (hs : s=cut+eps)
    (he : 1≤eps ∧ eps≤13) (ha : a%2=0) (hb : 12≤b ∧ b≤t+5) :
    ∃ k : Int, -10≤k ∧ k≤20 ∧ k%2=0 ∧
      a=14*cantor fs-2*cantor (fs.drop 30)+k := by
  obtain ⟨E,hE,hlo,hhi⟩ := forward_error h
  obtain ⟨hr,ht,_⟩ := path_rank h
  have hF := cantor_bounds fs
  have hR := cantor_bounds (fs.take 30)
  have hlenR : (fs.take 30).length=30 := by simp [List.length_take,hlen]
  rw [hlenR] at hR
  have hsplit := cantor_append (fs.take 30) (fs.drop 30)
  rw [List.take_append_drop,hlenR] at hsplit
  rw [hlen,q_eq] at hE hlo hhi hF
  have h30 : pow4 30=1152921504606846976 := by decide
  rw [h30] at hsplit hR
  let k := a-14*cantor fs+2*cantor (fs.drop 30)
  have hmul1 : 0≤2*eps*cantor fs :=
    Int.mul_nonneg (by omega) hF.1
  have hmul2 : 2*eps*cantor fs≤26*cantor fs :=
    Int.mul_le_mul_of_nonneg_right (by omega) hF.1
  have hS : Q*k=b+2*eps*cantor fs+E-2*P*cantor (fs.take 30) := by
    unfold k
    rw [hs] at hE
    rw [cut_eq] at hE
    simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_assoc] at hE ⊢
    unfold Q P at *
    omega
  have hb' : b<7*Q := by
    rw [hlen] at ht
    simp only [cut,Q] at *
    omega
  simp only [Q,P,cut] at *
  refine ⟨k,?_,?_,?_,?_⟩
  all_goals dsimp [k] at *
  all_goals omega

/-- Congruence witnesses are kept as integer equalities: the final
    quotient is even, not merely an unverified modular claim. -/
def Constraint (eps v c q : Int) (fs es : List Bool) : Prop :=
  c+14*cantor fs-backWeight eps v es=pow4 fs.length*q

theorem carry_even {eps v c q : Int} {fs es : List Bool}
    (hq : q%2=0) (h : Constraint eps v c q fs es) : c%2=0 := by
  have hb := backWeight_even eps v es
  have hp : (pow4 fs.length*q)%2=0 := by
    rw [Int.mul_emod,hq]
    simp
  unfold Constraint at h
  omega

theorem peel {eps v c q : Int} {f e : Bool} {fs es : List Bool}
    (h : Constraint eps v c q (f::fs) (e::es)) :
    (c-backTerm eps v e+14*bit f)%4=0 ∧
    Constraint eps (v+backDelta eps v e)
      ((c-backTerm eps v e+14*bit f)/4) q fs es := by
  unfold Constraint at *
  simp [cantor,backWeight,pow4,Int.mul_add,Int.mul_assoc] at h
  omega

def digit (x : Int) : Int := if x%4=0 then 0 else 1

theorem digit_correct {x : Int} {f : Bool} (h : (x+14*bit f)%4=0) :
    digit x=bit f := by
  cases f <;> simp [digit,bit] at * <;> omega

def both (f : Bool → Bool) : Bool := f false && f true

theorem both_true {f : Bool → Bool} (h : both f=true) (e : Bool) : f e=true := by
  unfold both at h
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  cases e <;> assumption

/-- The higher 14 forward digits are forced by the guessed Cantor integer.
    The acceptance continuation reconstructs the forward integer only at a leaf. -/
def scanHigh (eps : Int) : Nat → Int → Int → Int → (Int → Bool) → Bool
  | 0,_,_,c,ok => if c%2=0 then ok 0 else true
  | n+1,g,v,c,ok =>
    if c%2≠0 then true else
    both fun e =>
      let f := g%4
      let x := c-backTerm eps v e+14*f
      if x%4≠0 then true else
      scanHigh eps n (g/4) (v+backDelta eps v e) (x/4) (fun u => ok (f+4*u))

/-- The lower forward digit is unique after choosing a backward bit. -/
def scanLow (eps : Int) : Nat → Int → Int → Int → (Int → Bool) → Bool
  | 0,g,v,c,ok => scanHigh eps 14 g v c ok
  | n+1,g,v,c,ok =>
    if c%2≠0 then true else
    both fun e =>
      let x := c-backTerm eps v e
      let f := digit x
      let y := x+14*f
      if y%4≠0 then true else
      scanLow eps n g (v+backDelta eps v e) (y/4) (fun u => ok (f+4*u))

theorem scanHigh_sound {eps v c q g : Int} {fs es : List Bool} {ok : Int → Bool}
    (hlen : es.length=fs.length) (hg : g=cantor fs) (hq : q%2=0)
    (h : Constraint eps v c q fs es) (hc : scanHigh eps fs.length g v c ok=true) :
    ok (cantor fs)=true := by
  induction fs generalizing es v c g ok with
  | nil =>
    cases es with
    | nil =>
      have hp := carry_even hq h
      simpa [scanHigh,cantor,hp] using hc
    | cons e es => simp at hlen
  | cons f fs ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      have hp := carry_even hq h
      obtain ⟨hd,hh⟩ := peel h
      have hg0 : g%4=bit f := by
        have hf := bit_bounds f
        simp [cantor] at hg
        omega
      have hg1 : g/4=cantor fs := by
        have hf := bit_bounds f
        simp [cantor] at hg
        omega
      simp only [List.length_cons,scanHigh,hp,ne_eq,not_true_eq_false,ite_false] at hc
      have ht := both_true hc e
      simp only [hg0,hd,ne_eq,not_true_eq_false,ite_false] at ht
      have hres := ih (by simpa using hlen) hg1 hh ht
      simpa [cantor] using hres

theorem scanLow_sound {eps v c q g : Int} {xs ys es : List Bool} {ok : Int → Bool}
    (hy : ys.length=14) (hlen : es.length=(xs++ys).length) (hg : g=cantor ys)
    (hq : q%2=0) (h : Constraint eps v c q (xs++ys) es)
    (hc : scanLow eps xs.length g v c ok=true) :
    ok (cantor (xs++ys))=true := by
  induction xs generalizing es v c ok with
  | nil =>
    simp only [List.nil_append,List.length_nil,scanLow] at hc hlen h ⊢
    exact scanHigh_sound hlen hg hq h (by rw [hy]; exact hc)
  | cons f xs ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      have hp := carry_even hq h
      have h' : Constraint eps v c q (f::(xs++ys)) (e::es) := h
      obtain ⟨hd,hh⟩ := peel h'
      have hf := digit_correct hd
      simp only [List.length_cons,scanLow,hp,ne_eq,not_true_eq_false,ite_false] at hc
      have ht := both_true hc e
      simp only [hf,hd,ne_eq,not_true_eq_false,ite_false] at ht
      have hres := ih (by simpa using hlen) hh ht
      simpa [cantor] using hres

def guesses : Nat → List Int
  | 0 => [0]
  | n+1 => (guesses n).flatMap fun g => [4*g,4*g+1]

theorem guesses_complete (es : List Bool) : cantor es ∈ guesses es.length := by
  induction es with
  | nil => simp [cantor,guesses]
  | cons e es ih =>
    simp only [List.length_cons,guesses,List.mem_flatMap]
    refine ⟨cantor es,ih,?_⟩
    cases e <;> simp [cantor,bit] <;> omega

def ks : List Int := (List.range 16).map fun (i : Nat) => 2*(i:Int)-10

theorem ks_complete {k : Int} (hl : -10≤k) (hh : k≤20) (hm : k%2=0) : k∈ks := by
  let i := ((k+10)/2).toNat
  have hi : i<16 := by dsimp [i]; omega
  have he : 2*(i:Int)-10=k := by dsimp [i]; omega
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,he⟩

def checkBlock (eps : Int) (ok : Int → Bool) (gs : List Int) : Bool :=
  gs.all fun g => ks.all fun k =>
    scanLow eps 30 g 0 (k-2*g) (fun f => ok (14*f-2*g+k))

def checkOffset (eps : Int) (ok : Int → Bool) : Bool :=
  checkBlock eps ok (guesses 14)

/-- The reflected sieve is complete for the two affine windows. No
    backward physical guard is used to prune the finite candidate set. -/
theorem offset_sound {eps a s0 a0 t b : Int} {es fs : List Bool} {ok : Int → Bool}
    (he : 1≤eps ∧ eps≤13) (ha : a%2=0) (ha0 : a0%2=0)
    (hb : 12≤b ∧ b≤t+5)
    (hback : PairPath es s0 a0 (cut+eps) a)
    (hfor : PairPath fs (cut+eps) a t b)
    (hes : es.length=44) (hfs : fs.length=44)
    (hc : checkOffset eps ok=true) : ok a=true := by
  obtain ⟨k,hkl,hkh,hkm,hcenter⟩ := forward_center hfor hfs rfl he ha hb
  let g := cantor (fs.drop 30)
  have hglen : (fs.drop 30).length=14 := by simp [List.length_drop,hfs]
  have hg : g∈guesses 14 := by
    have h := guesses_complete (fs.drop 30)
    rw [hglen] at h
    exact h
  have hk := ks_complete hkl hkh hkm
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp hc g hg) k hk
  let q := a0-14*cantor es
  have hq : q%2=0 := by dsimp [q]; omega
  have hback' := backward_identity hback eps 0 (by omega)
  rw [hes,q_eq] at hback'
  have hcon : Constraint eps 0 (k-2*g) q fs es := by
    unfold Constraint q
    rw [hfs,q_eq]
    dsimp [g]
    simp only [Int.mul_sub,Int.mul_assoc]
    unfold Q at *
    omega
  have hlow : (fs.take 30).length=30 := by simp [List.length_take,hfs]
  have hres := @scanLow_sound eps 0 (k-2*g) q g
    (fs.take 30) (fs.drop 30) es (fun f => ok (14*f-2*g+k))
    hglen (by rw [List.take_append_drop,hes,hfs]) rfl hq
    (by rw [List.take_append_drop]; exact hcon) (by rw [hlow]; exact hcheck)
  rw [List.take_append_drop] at hres
  dsimp [g] at hres
  have heq : 14*cantor fs-2*cantor (fs.drop 30)+k=a := by omega
  rwa [heq] at hres

#print axioms backward_identity
#print axioms forward_center
#print axioms scanHigh_sound
#print axioms scanLow_sound
#print axioms offset_sound
end H272CutCarry
