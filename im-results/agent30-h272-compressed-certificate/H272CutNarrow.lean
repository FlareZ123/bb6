import H272CutFinish

namespace H272CutNarrow
open H272CutPairs H272CutCarry H272CutFinish
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def decode : Nat → Int → List Bool
  | 0,_ => []
  | n+1,g => (g%4==1)::decode n (g/4)

theorem decode_cantor (es : List Bool) : decode es.length (cantor es)=es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hb := bit_bounds e
    have hm : cantor (e::es)%4=bit e := by simp [cantor]; omega
    have hd : cantor (e::es)/4=cantor es := by simp [cantor]; omega
    simp only [List.length_cons,decode,hm,hd,ih]
    cases e <;> rfl

/-- Rank and exact geometric error of a forward bit word. -/
def info (s : Int) : List Bool → Int × Int
  | [] => (s,0)
  | e::es =>
    let (u,E) := info s es
    (u+delta u e,4*E+2*bit e*(u-s)-bias u e)

theorem info_sound {es : List Bool} {s a t b : Int} (h : PairPath es s a t b) :
    (info s es).1=t ∧ pow4 es.length*a=b+2*s*cantor es+(info s es).2 := by
  induction h with
  | nil => simp [info,pow4,cantor]
  | @snoc es s a u v t b e hp he ih =>
    obtain ⟨hu,hE⟩ := ih
    obtain ⟨ht,hb⟩ := he
    have hcomm : s*(4*cantor es)=4*(s*cantor es) := by
      rw [←Int.mul_assoc,Int.mul_comm s 4,Int.mul_assoc]
    constructor
    · simp [info,hu,ht]
    · cases e <;> simp [info,hu,pow4,cantor,bit,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc] at *
      all_goals try rw [hcomm]
      all_goals omega

theorem split_path {es : List Bool} {s a t b : Int} (h : PairPath es s a t b)
    (n : Nat) (hn : n≤es.length) :
    ∃ u v, PairPath (es.drop n) s a u v ∧ PairPath (es.take n) u v t b := by
  induction n generalizing es t b with
  | zero => exact ⟨t,b,by simpa using h,by simpa using PairPath.nil t b⟩
  | succ n ih =>
    cases h with
    | nil => simp at hn
    | snoc hp he =>
      obtain ⟨u,v,hp',ht⟩ := ih hp (by simp at hn; omega)
      exact ⟨u,v,by simpa using hp',by simpa using PairPath.snoc ht he⟩

def baseError (eps g : Int) : Int := 2*eps*g+(info (cut+eps) (decode 14 g)).2

def narrow (eps g k : Int) : Bool :=
  let v := baseError eps g
  decide (v-P≤P*k ∧ P*k≤v+8*P)

theorem narrow_sound {fs : List Bool} {a t b eps k : Int}
    (h : PairPath fs (cut+eps) a t b) (hlen : fs.length=44)
    (he : 1≤eps ∧ eps≤13) (hb : 12≤b ∧ b≤t+5)
    (hc : a=14*cantor fs-2*cantor (fs.drop 30)+k) :
    narrow eps (cantor (fs.drop 30)) k=true := by
  obtain ⟨u,v,hp,ht⟩ := split_path h 30 (by omega)
  have hlo : (fs.take 30).length=30 := by simp [List.length_take,hlen]
  have hhi : (fs.drop 30).length=14 := by simp [List.length_drop,hlen]
  obtain ⟨_,hprefix⟩ := info_sound hp
  obtain ⟨E,hE,hEl,hEh⟩ := forward_error ht
  have hr := cantor_bounds (fs.take 30)
  have hsplit := cantor_append (fs.take 30) (fs.drop 30)
  rw [List.take_append_drop,hlo] at hsplit
  have hpow : pow4 30=1152921504606846976 := by decide
  rw [hhi,p_eq] at hprefix
  rw [hlo,hpow] at hE hEl hEh hr
  rw [hpow] at hsplit
  have hdec : decode 14 (cantor (fs.drop 30))=fs.drop 30 := by
    rw [←hhi,decode_cantor]
  have hU := path_rank hp
  rw [hhi] at hU
  have hT := path_rank h
  rw [hlen] at hT
  let G := cantor (fs.drop 30)
  let R := cantor (fs.take 30)
  let B := baseError eps G
  have hB : B=2*eps*G+(info (cut+eps) (fs.drop 30)).2 := by
    dsimp [B,baseError,G]
    rw [hdec]
  have hR : 0≤R ∧ 3*R<1152921504606846976 := hr
  have hcomp : Q*k=1152921504606846976*B+b+
      (2*eps+2*(u-(cut+eps))-2*P)*R+E := by
    dsimp [G,R] at hB ⊢
    have hinfo : (info (7*Q-P+eps) (fs.drop 30)).2=(info (cut+eps) (fs.drop 30)).2 := by rw [←cut_eq]
    rw [cut_eq] at hprefix
    rw [hinfo] at hprefix
    rw [hsplit] at hc
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc] at *
    have hprod : eps*(1152921504606846976*cantor (fs.drop 30))=
        1152921504606846976*(eps*cantor (fs.drop 30)) := by
      rw [←Int.mul_assoc,Int.mul_comm eps 1152921504606846976,Int.mul_assoc]
    -- Only constant multiplications remain after the exact prefix/tail equations.
    simp only [Q,P,cut] at *
    omega
  have hcoef : -2*P≤2*eps+2*(u-(cut+eps))-2*P ∧
      2*eps+2*(u-(cut+eps))-2*P≤0 := by
    simp only [P,cut] at *
    omega
  have hmullo := Int.mul_le_mul_of_nonneg_right hcoef.1 hR.1
  have hmulhi := Int.mul_le_mul_of_nonneg_right hcoef.2 hR.1
  have hbb : b<7*Q := by simp only [cut,Q] at *; omega
  unfold narrow
  apply decide_eq_true_eq.mpr
  change B-P≤P*k ∧ P*k≤B+8*P
  simp only [Q,P] at *
  omega

def checkBlockNarrow (eps : Int) (ok : Int → Bool) (gs : List Int) : Bool :=
  gs.all fun g => ks.all fun k =>
    if narrow eps g k then
      scanLow eps 30 g 0 (k-2*g) (fun f => ok (14*f-2*g+k))
    else true

def checkOffsetNarrow (eps : Int) (ok : Int → Bool) : Bool :=
  checkBlockNarrow eps ok (guesses 14)

theorem offset_narrow_sound {eps a s0 a0 t b : Int} {es fs : List Bool} {ok : Int → Bool}
    (he : 1≤eps ∧ eps≤13) (ha : a%2=0) (ha0 : a0%2=0)
    (hb : 12≤b ∧ b≤t+5)
    (hback : PairPath es s0 a0 (cut+eps) a)
    (hfor : PairPath fs (cut+eps) a t b)
    (hes : es.length=44) (hfs : fs.length=44)
    (hc : checkOffsetNarrow eps ok=true) : ok a=true := by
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

theorem offset_narrow_of_chunks {eps : Int}
    (h : ∀ g∈guesses 6, checkBlockNarrow eps (leaf eps) (chunk g)=true) :
    checkOffsetNarrow eps (leaf eps)=true := by
  unfold checkOffsetNarrow checkBlockNarrow
  rw [guesses_split]
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨u,hu,hg'⟩ := List.mem_flatMap.mp hg
  exact List.all_eq_true.mp (h u hu) g hg'

#print axioms narrow_sound
#print axioms offset_narrow_sound
end H272CutNarrow
