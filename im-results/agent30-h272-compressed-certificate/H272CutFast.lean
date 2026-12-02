import H272CutHalf

namespace H272CutFast
open H272CutPairs H272CutCarry H272CutFinish H272CutNarrow H272CutHalf
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def shift : Nat := 1073741824

def phase (eps v : Nat) : Bool := ((eps+4-v%4)%4 == 1)
def dNat (eps v : Nat) (e : Bool) : Nat :=
  if e then if phase eps v then 10 else 14 else 6
def biasHalfNat (eps v : Nat) : Nat := if phase eps v then 5 else 13

/-- Shift the signed half-carry by 2^30. All hot-loop operations are Nat. -/
def adjust (eps v c : Nat) (e : Bool) : Nat :=
  if e then c+3*shift+eps-(268435456+v+dNat eps v e+biasHalfNat eps v)
  else c+3*shift

theorem phase_eq (eps v : Nat) : phase eps v=true ↔ ((eps:Int)-(v:Int))%4=1 := by
  unfold phase
  simp only [beq_iff_eq]
  omega

theorem dNat_eq (eps v : Nat) (e : Bool) :
    (dNat eps v e:Int)=backDelta eps v e := by
  cases e <;> simp [dNat,backDelta,phase_eq] <;> split <;> rfl

theorem adjust_eq (eps v c : Nat) (e : Bool) (hv : v≤616) :
    (adjust eps v c e:Int)=(c:Int)+3*(shift:Int)-halfTerm eps v e := by
  cases e
  · simp [adjust,halfTerm]
  · have hd := dNat_eq eps v true
    unfold adjust halfTerm biasHalfNat
    simp only [Bool.true_eq,ite_true]
    by_cases h : phase eps v=true
    · have hp := (phase_eq eps v).mp h
      simp [h,backDelta,backBias,hp,dNat,shift,P] at *
      omega
    · have hp := fun hh => h ((phase_eq eps v).mpr hh)
      simp [h,backDelta,backBias,hp,dNat,shift,P] at *
      omega

theorem fast_peel {eps v c : Nat} {q : Int} {f e : Bool} {fs es : List Bool}
    (hv : v≤616)
    (h : HalfConstraint eps v ((c:Int)-(shift:Int)) q (f::fs) (e::es)) :
    (adjust eps v c e)%4=(bit f).toNat ∧
    HalfConstraint eps (v+dNat eps v e : Nat)
      (((adjust eps v c e/4+2*(bit f).toNat : Nat):Int)-(shift:Int)) q fs es := by
  obtain ⟨hm,hh⟩ := half_peel h
  have hx := adjust_eq eps v c e hv
  have hd := dNat_eq eps v e
  have hf := bit_bounds f
  have hdiv : ((adjust eps v c e/4+2*(bit f).toNat : Nat):Int)-(shift:Int)=
      ((c:Int)-(shift:Int)-halfTerm eps v e+7*bit f)/4 := by
    cases f <;> simp [bit,shift] at * <;> omega
  constructor
  · cases f <;> simp [bit,shift] at * <;> omega
  · rw [hdiv]
    simp only [Int.natCast_add,hd]
    exact hh

theorem dNat_bound (eps v : Nat) (e : Bool) : dNat eps v e≤14 := by
  cases e <;> simp [dNat] <;> split <;> decide

/-- High digits are already fixed. Test existence of any compatible backward suffix. -/
def highExists (eps : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => true
  | n+1,g,v,c =>
    let f := g%4
    (let x := adjust eps v c false
     x%4==f && highExists eps n (g/4) (v+6) (x/4+2*f)) ||
    (let x := adjust eps v c true
     x%4==f && highExists eps n (g/4) (v+dNat eps v true) (x/4+2*f))

theorem highExists_sound {eps v c g : Nat} {q : Int} {fs es : List Bool}
    (hv : v+14*fs.length≤616) (hlen : es.length=fs.length)
    (hg : (g:Int)=cantor fs)
    (h : HalfConstraint eps v ((c:Int)-(shift:Int)) q fs es) :
    highExists eps fs.length g v c=true := by
  induction fs generalizing es v c g with
  | nil => rfl
  | cons f fs ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      have hf := bit_bounds f
      have hg0 : g%4=(bit f).toNat := by simp [cantor] at hg; omega
      have hg1 : ((g/4:Nat):Int)=cantor fs := by simp [cantor] at hg; omega
      obtain ⟨hm,hh⟩ := fast_peel (by omega) h
      have hb := dNat_bound eps v e
      have ht := ih (v := v+dNat eps v e) (c := adjust eps v c e/4+2*(bit f).toNat)
        (g := g/4) (by simp at hv; omega) (by simpa using hlen) hg1 hh
      cases e <;> simp [highExists,hg0,hm,dNat] at *
      · exact Or.inl ht
      · exact Or.inr ht

/-- The first 30 forward digits are uniquely determined modulo four
    once a backward bit has been chosen. Reconstruct the Cantor integer
    only at a surviving leaf. -/
def lowFast (eps : Nat) : Nat → Nat → Nat → Nat → (Int → Bool) → Bool
  | 0,g,v,c,ok => if highExists eps 14 g v c then ok g else true
  | n+1,g,v,c,ok =>
    both fun e =>
      let x := adjust eps v c e
      let f := x%4
      if f≤1 then
        lowFast eps n g (v+dNat eps v e) (x/4+2*f) (fun u => ok ((f:Int)+4*u))
      else true

theorem lowFast_sound {eps v c g : Nat} {q : Int} {xs ys es : List Bool} {ok : Int → Bool}
    (hy : ys.length=14) (hlen : es.length=(xs++ys).length)
    (hv : v+14*(xs.length+14)≤616) (hg : (g:Int)=cantor ys)
    (h : HalfConstraint eps v ((c:Int)-(shift:Int)) q (xs++ys) es)
    (hc : lowFast eps xs.length g v c ok=true) :
    ok (cantor (xs++ys))=true := by
  induction xs generalizing es v c ok with
  | nil =>
    simp only [List.nil_append,List.length_nil,lowFast] at hc hlen h ⊢
    have hh := highExists_sound (by rw [hy]; simp at hv; omega) hlen hg h
    rw [hy] at hh
    simp [hh] at hc
    rwa [hg] at hc
  | cons f xs ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      have h' : HalfConstraint eps v ((c:Int)-(shift:Int)) q (f::(xs++ys)) (e::es) := h
      obtain ⟨hm,hh⟩ := fast_peel (by omega) h'
      have hf := bit_bounds f
      have hb := dNat_bound eps v e
      have hf' : ((bit f).toNat : Int)=bit f := by omega
      have hn : (bit f).toNat≤1 := by omega
      simp only [List.length_cons,lowFast] at hc
      have ht := both_true hc e
      simp only [hm,hn,ite_true,hf'] at ht
      have hres := ih (by simpa using hlen) (by simp at hv; omega) hh ht
      simpa [cantor] using hres

def checkBlockFast (eps : Nat) (ok : Int → Bool) (gs : List Int) : Bool :=
  gs.all fun g => ks.all fun k =>
    if narrow eps g k then
      lowFast eps 30 g.toNat 0 (k/2-g+(shift:Int)).toNat (fun f => ok (14*f-2*g+k))
    else true

def checkOffsetFast (eps : Nat) (ok : Int → Bool) : Bool :=
  checkBlockFast eps ok (guesses 14)

theorem offset_fast_sound {eps : Nat} {a s0 a0 t b : Int} {es fs : List Bool} {ok : Int → Bool}
    (he : 1≤eps ∧ eps≤13) (ha : a%2=0) (ha0 : a0%2=0)
    (hb : 12≤b ∧ b≤t+5)
    (hback : PairPath es s0 a0 (cut+(eps:Int)) a)
    (hfor : PairPath fs (cut+(eps:Int)) a t b)
    (hes : es.length=44) (hfs : fs.length=44)
    (hc : checkOffsetFast eps ok=true) : ok a=true := by
  obtain ⟨k,hkl,hkh,hkm,hcenter⟩ := forward_center hfor hfs rfl (by omega) ha hb
  let g := cantor (fs.drop 30)
  have hglen : (fs.drop 30).length=14 := by simp [List.length_drop,hfs]
  have hg : g∈guesses 14 := by
    have h := guesses_complete (fs.drop 30)
    rw [hglen] at h
    exact h
  have hk := ks_complete hkl hkh hkm
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp hc g hg) k hk
  have hng : narrow eps g k=true := narrow_sound hfor hfs (by omega) hb hcenter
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
  have hG := cantor_bounds (fs.drop 30)
  rw [hglen,p_eq] at hG
  have hgcast : (g.toNat:Int)=g := by dsimp [g]; omega
  have hcc : ((k/2-g+(shift:Int)).toNat:Int)-(shift:Int)=k/2-g := by
    dsimp [g,shift]
    unfold P at hG
    omega
  have hlow : (fs.take 30).length=30 := by simp [List.length_take,hfs]
  have hres := @lowFast_sound eps 0 (k/2-g+(shift:Int)).toNat g.toNat q
    (fs.take 30) (fs.drop 30) es (fun f => ok (14*f-2*g+k))
    hglen (by rw [List.take_append_drop,hes,hfs]) (by rw [hlow]; decide)
    (by rw [hgcast]) (by rw [hcc,List.take_append_drop]; exact hcon)
    (by rw [hlow]; exact hcheck)
  rw [List.take_append_drop] at hres
  dsimp [g] at hres
  have heq : 14*cantor fs-2*cantor (fs.drop 30)+k=a := by omega
  rwa [heq] at hres

theorem offset_fast_of_chunks {eps : Nat}
    (h : ∀ g∈guesses 6, checkBlockFast eps (leaf eps) (chunk g)=true) :
    checkOffsetFast eps (leaf eps)=true := by
  unfold checkOffsetFast checkBlockFast
  rw [guesses_split]
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨u,hu,hg'⟩ := List.mem_flatMap.mp hg
  exact List.all_eq_true.mp (h u hu) g hg'

#print axioms offset_fast_sound
end H272CutFast
