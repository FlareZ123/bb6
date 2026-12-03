import H081AffineArith

namespace BB6Coverage.Agent47H081.Affine
open BB6Coverage Agent31Pump

abbrev RLE := List (Form × Form)

def decode (x y : Nat) : RLE → List Nat
  | [] => []
  | (a,k)::T => List.replicate (value k x y) (value a x y) ++ decode x y T

def right (x y : Nat) (R : List Form) : List Nat := R.map (fun f => value f x y)

def single (a : Form) : Form × Form := (a,const 1)

@[simp] theorem decode_single (a : Form) (T : RLE) (x y : Nat) :
    decode x y (single a::T)=value a x y::decode x y T := by
  simp [decode,single,value,const,eval]

theorem decode_append (L T : RLE) (x y : Nat) :
    decode x y (L++T)=decode x y L++decode x y T := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨a,k⟩
    simp [decode,ih,List.append_assoc]

theorem decode_block (a k : Form) (T : RLE) (x y : Nat) :
    decode x y ((a,k)::T)=List.replicate (value k x y) (value a x y)++decode x y T := rfl

theorem digits_zero_block (n : Nat) : digits (List.replicate n 0)=List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,digits,ih]; rfl

theorem value_zero_of_check {cs : List Form} {a : Form} {x y : Nat}
    (hc : Holds cs x y) (h : zero cs a=true) : value a x y=0 := by
  simp [value,zero_sound hc h]

theorem value_pos_of_check {cs : List Form} {a : Form} {x y : Nat}
    (hc : Holds cs x y) (h : pos cs a=true) : 0<value a x y := by
  have hp := pos_sound hc h
  unfold value
  omega

/-- Canonicalize only by checked zero removal and syntactic equality of
digits. Adjacent equal forms can be merged if both counts are nonnegative.
The last zero block represents implicit blank padding. -/
def normalize (cs : List Form) : RLE → RLE
  | [] => []
  | (a,k)::T =>
    let U := normalize cs T
    if zero cs k then U
    else match U with
      | [] => if zero cs a then [] else [(a,k)]
      | (b,j)::V =>
        if a=b ∧ ge cs k=true ∧ ge cs j=true then (a,add k j)::V
        else (a,k)::U

theorem normalize_sound {cs : List Form} {x y : Nat} (hc : Holds cs x y)
    (L : RLE) :
    WordEq (digits (decode x y L)) (digits (decode x y (normalize cs L))) := by
  induction L with
  | nil => exact word_refl _
  | cons p L ih =>
    rcases p with ⟨a,k⟩
    unfold normalize
    dsimp only
    split
    · rename_i hz
      have hk := value_zero_of_check hc hz
      simpa only [decode,hk,List.replicate_zero,List.nil_append] using ih
    · rename_i hn
      generalize hU : normalize cs L = U at *
      cases U with
      | nil =>
        split
        · rename_i ha
          have ha' := value_zero_of_check hc ha
          have hh := word_prefix (digits (List.replicate (value k x y) (value a x y))) ih
          rw [← digits_append,decode] at hh
          simp only [decode,List.append_nil,ha',digits_zero_block] at hh
          exact word_trans hh (word_symm (word_append_zeros [] (value k x y)))
        · exact by
            have hh := word_prefix (digits (List.replicate (value k x y) (value a x y))) ih
            simpa only [← digits_append,decode] using hh
      | cons p V =>
        rcases p with ⟨b,j⟩
        split
        · rename_i hm
          rcases hm with ⟨hab,hk,hj⟩
          subst b
          have he := value_add (ge_sound hc hk) (ge_sound hc hj)
          have hh := word_prefix (digits (List.replicate (value k x y) (value a x y))) ih
          rw [← digits_append,decode,decode,← List.append_assoc,
            ← List.replicate_append_replicate,← he] at hh
          exact hh
        · have hh := word_prefix (digits (List.replicate (value k x y) (value a x y))) ih
          simpa only [← digits_append,decode] using hh

structure State where
  left : RLE
  gap : Nat
  rightRuns : List Form
  deriving DecidableEq, Repr

def encode (x y : Nat) (s : State) : Z0 :=
  sect (decode x y s.left) s.gap (right x y s.rightRuns)

def canonical (cs : List Form) (s : State) : State :=
  ⟨normalize cs s.left,if s.rightRuns.isEmpty then 0 else s.gap,s.rightRuns⟩

theorem canonical_sound {cs : List Form} {x y : Nat} (hc : Holds cs x y)
    (s : State) : ZEq (encode x y s) (encode x y (canonical cs s)) := by
  rcases s with ⟨L,g,R⟩
  have hL := word_cons false (normalize_sound hc L)
  have he : ZEq (sect (decode x y L) g (right x y R))
      (sect (decode x y (normalize cs L)) g (right x y R)) :=
    ⟨rfl,hL,word_refl _⟩
  cases R with
  | nil =>
    exact zeq_trans he (zeq_symm (sect_blank_gap (decode x y (normalize cs L)) g))
  | cons n R => exact he

theorem canonical_eq_sound {cs : List Form} {x y : Nat} (hc : Holds cs x y)
    {s t : State} (h : canonical cs s=canonical cs t) :
    ZEq (encode x y s) (encode x y t) := by
  have h1 := canonical_sound hc s
  rw [h] at h1
  exact zeq_trans h1 (zeq_symm (canonical_sound hc t))

#print axioms normalize_sound
#print axioms canonical_eq_sound
end BB6Coverage.Agent47H081.Affine
