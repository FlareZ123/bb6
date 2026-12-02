import H272CutNarrow

namespace H272CutHalf
open H272CutPairs H272CutCarry H272CutFinish H272CutNarrow
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def halfTerm (eps v : Int) (e : Bool) : Int :=
  if e then P-eps+v+backDelta eps v e+backBias eps v e/2 else 0

def halfWeight (eps : Int) (v : Int) : List Bool → Int
  | [] => 0
  | e::es => halfTerm eps v e+4*halfWeight eps (v+backDelta eps v e) es

theorem halfTerm_eq (eps v : Int) (e : Bool) : 2*halfTerm eps v e=backTerm eps v e := by
  cases e <;> simp [halfTerm,backTerm,backBias] <;> split <;> omega

theorem halfWeight_eq (eps v : Int) (es : List Bool) :
    2*halfWeight eps v es=backWeight eps v es := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih =>
    have h := ih (v+backDelta eps v e)
    have ht := halfTerm_eq eps v e
    simp [halfWeight,backWeight]
    omega

def HalfConstraint (eps v c q : Int) (fs es : List Bool) : Prop :=
  c+7*cantor fs-halfWeight eps v es=pow4 fs.length*q

theorem half_peel {eps v c q : Int} {f e : Bool} {fs es : List Bool}
    (h : HalfConstraint eps v c q (f::fs) (e::es)) :
    (c-halfTerm eps v e+7*bit f)%4=0 ∧
    HalfConstraint eps (v+backDelta eps v e)
      ((c-halfTerm eps v e+7*bit f)/4) q fs es := by
  unfold HalfConstraint at *
  simp [cantor,halfWeight,pow4,Int.mul_add,Int.mul_assoc] at h
  omega

theorem half_digit_correct {x : Int} {f : Bool} (h : (x+7*bit f)%4=0) :
    digit x=bit f := by cases f <;> simp [digit,bit] at * <;> omega

/-- Dividing out the forced even carry removes a full recursion layer
    on each rejected parity branch. -/
def scanHighHalf (eps : Int) : Nat → Int → Int → Int → (Int → Bool) → Bool
  | 0,_,_,_,ok => ok 0
  | n+1,g,v,c,ok =>
    both fun e =>
      let f := g%4
      let x := c-halfTerm eps v e+7*f
      if x%4≠0 then true else
      scanHighHalf eps n (g/4) (v+backDelta eps v e) (x/4) (fun u => ok (f+4*u))

def scanLowHalf (eps : Int) : Nat → Int → Int → Int → (Int → Bool) → Bool
  | 0,g,v,c,ok => scanHighHalf eps 14 g v c ok
  | n+1,g,v,c,ok =>
    both fun e =>
      let x := c-halfTerm eps v e
      let f := digit x
      let y := x+7*f
      if y%4≠0 then true else
      scanLowHalf eps n g (v+backDelta eps v e) (y/4) (fun u => ok (f+4*u))

theorem scanHighHalf_sound {eps v c q g : Int} {fs es : List Bool} {ok : Int → Bool}
    (hlen : es.length=fs.length) (hg : g=cantor fs)
    (h : HalfConstraint eps v c q fs es) (hc : scanHighHalf eps fs.length g v c ok=true) :
    ok (cantor fs)=true := by
  induction fs generalizing es v c g ok with
  | nil => simpa [scanHighHalf,cantor] using hc
  | cons f fs ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      obtain ⟨hd,hh⟩ := half_peel h
      have hg0 : g%4=bit f := by
        have hf := bit_bounds f
        simp [cantor] at hg
        omega
      have hg1 : g/4=cantor fs := by
        have hf := bit_bounds f
        simp [cantor] at hg
        omega
      simp only [List.length_cons,scanHighHalf] at hc
      have ht := both_true hc e
      simp only [hg0,hd,ne_eq,not_true_eq_false,ite_false] at ht
      have hres := ih (by simpa using hlen) hg1 hh ht
      simpa [cantor] using hres

theorem scanLowHalf_sound {eps v c q g : Int} {xs ys es : List Bool} {ok : Int → Bool}
    (hy : ys.length=14) (hlen : es.length=(xs++ys).length) (hg : g=cantor ys)
    (h : HalfConstraint eps v c q (xs++ys) es)
    (hc : scanLowHalf eps xs.length g v c ok=true) :
    ok (cantor (xs++ys))=true := by
  induction xs generalizing es v c ok with
  | nil =>
    simp only [List.nil_append,List.length_nil,scanLowHalf] at hc hlen h ⊢
    exact scanHighHalf_sound hlen hg h (by rw [hy]; exact hc)
  | cons f xs ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      have h' : HalfConstraint eps v c q (f::(xs++ys)) (e::es) := h
      obtain ⟨hd,hh⟩ := half_peel h'
      have hf := half_digit_correct hd
      simp only [List.length_cons,scanLowHalf] at hc
      have ht := both_true hc e
      simp only [hf,hd,ne_eq,not_true_eq_false,ite_false] at ht
      have hres := ih (by simpa using hlen) hh ht
      simpa [cantor] using hres

def checkBlockHalf (eps : Int) (ok : Int → Bool) (gs : List Int) : Bool :=
  gs.all fun g => ks.all fun k =>
    if narrow eps g k then
      scanLowHalf eps 30 g 0 (k/2-g) (fun f => ok (14*f-2*g+k))
    else true

def checkOffsetHalf (eps : Int) (ok : Int → Bool) : Bool :=
  checkBlockHalf eps ok (guesses 14)

theorem offset_half_sound {eps a s0 a0 t b : Int} {es fs : List Bool} {ok : Int → Bool}
    (he : 1≤eps ∧ eps≤13) (ha : a%2=0) (ha0 : a0%2=0)
    (hb : 12≤b ∧ b≤t+5)
    (hback : PairPath es s0 a0 (cut+eps) a)
    (hfor : PairPath fs (cut+eps) a t b)
    (hes : es.length=44) (hfs : fs.length=44)
    (hc : checkOffsetHalf eps ok=true) : ok a=true := by
  obtain ⟨k,hkl,hkh,hkm,hcenter⟩ := forward_center hfor hfs rfl he ha hb
  let g := cantor (fs.drop 30)
  have hglen : (fs.drop 30).length=14 := by simp [List.length_drop,hfs]
  have hg : g∈guesses 14 := by
    have h := guesses_complete (fs.drop 30)
    rw [hglen] at h
    exact h
  have hk := ks_complete hkl hkh hkm
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp hc g hg) k hk
  have hng : narrow eps g k=true := narrow_sound hfor hfs he hb hcenter
  rw [if_pos (show narrow eps g k=true from hng)] at hcheck
  let q := a0/2-7*cantor es
  have hback' := backward_identity hback eps 0 (by omega)
  rw [hes,q_eq] at hback'
  have hw := halfWeight_eq eps 0 es
  have hcon : HalfConstraint eps 0 (k/2-g) q fs es := by
    unfold HalfConstraint q
    rw [hfs,q_eq]
    dsimp [g]
    simp only [Int.mul_sub,Int.mul_assoc]
    unfold Q at *
    omega
  have hlow : (fs.take 30).length=30 := by simp [List.length_take,hfs]
  have hres := @scanLowHalf_sound eps 0 (k/2-g) q g
    (fs.take 30) (fs.drop 30) es (fun f => ok (14*f-2*g+k))
    hglen (by rw [List.take_append_drop,hes,hfs]) rfl
    (by rw [List.take_append_drop]; exact hcon) (by rw [hlow]; exact hcheck)
  rw [List.take_append_drop] at hres
  dsimp [g] at hres
  have heq : 14*cantor fs-2*cantor (fs.drop 30)+k=a := by omega
  rwa [heq] at hres

theorem offset_half_of_chunks {eps : Int}
    (h : ∀ g∈guesses 6, checkBlockHalf eps (leaf eps) (chunk g)=true) :
    checkOffsetHalf eps (leaf eps)=true := by
  unfold checkOffsetHalf checkBlockHalf
  rw [guesses_split]
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨u,hu,hg'⟩ := List.mem_flatMap.mp hg
  exact List.all_eq_true.mp (h u hu) g hg'

#print axioms offset_half_sound
end H272CutHalf
