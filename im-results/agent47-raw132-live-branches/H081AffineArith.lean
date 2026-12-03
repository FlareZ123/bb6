import H081BalancedRoot

namespace BB6Coverage.Agent47H081.Affine

/-- An affine integer form in two natural parameters. -/
structure Form where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

def const (c : Int) : Form := ⟨0,0,c⟩
def add (f g : Form) : Form := ⟨f.a+g.a,f.b+g.b,f.c+g.c⟩
def scale (k : Int) (f : Form) : Form := ⟨k*f.a,k*f.b,k*f.c⟩
def sub (f g : Form) : Form := add f (scale (-1) g)
def eval (f : Form) (x y : Nat) : Int := f.a*(x:Int)+f.b*(y:Int)+f.c
def value (f : Form) (x y : Nat) : Nat := (eval f x y).toNat

theorem eval_const (c : Int) (x y : Nat) :
    eval (const c) x y = c := by simp [eval,const]

theorem eval_add (f g : Form) (x y : Nat) :
    eval (add f g) x y = eval f x y + eval g x y := by
  simp only [eval,add,Int.add_mul]
  ac_rfl

theorem eval_scale (k : Int) (f : Form) (x y : Nat) :
    eval (scale k f) x y = k*eval f x y := by
  simp only [eval,scale,Int.mul_add,Int.mul_assoc]

theorem eval_sub (f g : Form) (x y : Nat) :
    eval (sub f g) x y = eval f x y - eval g x y := by
  simp only [sub,eval_add,eval_scale]
  omega

def Holds (cs : List Form) (x y : Nat) : Prop :=
  ∀ f ∈ cs, 0≤eval f x y

/-- A checked nonnegative combination of two constraint forms.
The integer equality is verified, rather than trusting a determinant solver. -/
def combination (f u v : Form) (d l k r : Int) : Bool :=
  decide (0<d ∧ 0≤l ∧ 0≤k ∧ 0≤r ∧
    scale d f = add (add (scale l u) (scale k v)) (const r))

theorem combination_sound {f u v : Form} {d l k r : Int} {x y : Nat}
    (h : combination f u v d l k r = true)
    (hu : 0≤eval u x y) (hv : 0≤eval v x y) : 0≤eval f x y := by
  have hc : 0<d ∧ 0≤l ∧ 0≤k ∧ 0≤r ∧
      scale d f = add (add (scale l u) (scale k v)) (const r) := of_decide_eq_true h
  obtain ⟨hd,hl,hk,hr,he⟩ := hc
  have hh := congrArg (fun g => eval g x y) he
  simp only [eval_scale,eval_add,eval_const] at hh
  have h1 := Int.mul_nonneg hl hu
  have h2 := Int.mul_nonneg hk hv
  by_cases hn : 0≤eval f x y
  · exact hn
  · have hn' : eval f x y < 0 := by omega
    have h3 := Int.mul_neg_of_pos_of_neg hd hn'
    omega

/-- Search one pair of constraints by Cramer's rule, then check the
resulting identity independently. -/
def pairCert (f u v : Form) : Bool :=
  let d := u.a*v.b-u.b*v.a
  let l := f.a*v.b-f.b*v.a
  let k := u.a*f.b-u.b*f.a
  if d<0 then
    combination f u v (-d) (-l) (-k) ((-d)*f.c+l*u.c+k*v.c)
  else
    combination f u v d l k (d*f.c-l*u.c-k*v.c)

theorem pairCert_sound {f u v : Form} {x y : Nat}
    (h : pairCert f u v=true) (hu : 0≤eval u x y) (hv : 0≤eval v x y) :
    0≤eval f x y := by
  unfold pairCert at h
  dsimp only at h
  split at h <;> exact combination_sound h hu hv

def coeffGe (f : Form) : Bool := decide (0≤f.a ∧ 0≤f.b ∧ 0≤f.c)

theorem coeffGe_sound {f : Form} {x y : Nat} (h : coeffGe f=true) :
    0≤eval f x y := by
  have hc : 0≤f.a ∧ 0≤f.b ∧ 0≤f.c := of_decide_eq_true h
  have h1 := Int.mul_nonneg hc.1 (Int.ofNat_nonneg x)
  have h2 := Int.mul_nonneg hc.2.1 (Int.ofNat_nonneg y)
  unfold eval
  omega

def ge (cs : List Form) (f : Form) : Bool :=
  coeffGe f || cs.any (fun u => cs.any (fun v => pairCert f u v))

theorem ge_sound {cs : List Form} {f : Form} {x y : Nat}
    (hc : Holds cs x y) (h : ge cs f=true) : 0≤eval f x y := by
  simp only [ge,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with h | ⟨u,hu,v,hv,hp⟩
  · exact coeffGe_sound h
  · exact pairCert_sound hp (hc u hu) (hc v hv)

def pos (cs : List Form) (f : Form) : Bool := ge cs (sub f (const 1))

theorem pos_sound {cs : List Form} {f : Form} {x y : Nat}
    (hc : Holds cs x y) (h : pos cs f=true) : 0<eval f x y := by
  have hh := ge_sound hc h
  rw [eval_sub,eval_const] at hh
  omega

/-- Use syntactic affine zero for RLE normalization. This is sufficient
for the emitted certificates and avoids an expensive failed Farkas search
on every positive multiplicity. Incompleteness is safe: unmatched
endpoints are rejected, not accepted. -/
def zero (_cs : List Form) (f : Form) : Bool := decide (f=const 0)

theorem zero_sound {cs : List Form} {f : Form} {x y : Nat}
    (_hc : Holds cs x y) (h : zero cs f=true) : eval f x y=0 := by
  have hf : f=const 0 := of_decide_eq_true h
  rw [hf,eval_const]

def half (f : Form) : Form := ⟨f.a/2,f.b/2,f.c/2⟩
def odd (f : Form) : Nat := (f.c%2).toNat

/-- Parity is accepted only with an exact coefficient identity. -/
def parityCheck (f : Form) : Bool :=
  decide (odd f≤1 ∧ f=add (scale 2 (half f)) (const (odd f : Int)))

theorem parityCheck_sound {f : Form} {x y : Nat}
    (h : parityCheck f=true) :
    odd f≤1 ∧ eval f x y=2*eval (half f) x y+(odd f : Int) := by
  have hh : odd f≤1 ∧ f=add (scale 2 (half f)) (const (odd f : Int)) :=
    of_decide_eq_true h
  refine ⟨hh.1,?_⟩
  have he := congrArg (fun g => eval g x y) hh.2
  simpa only [eval_add,eval_scale,eval_const] using he

theorem parity_value {f : Form} {x y : Nat} (hf : 0≤eval f x y)
    (h : parityCheck f=true) :
    value f x y = 2*value (half f) x y+odd f := by
  obtain ⟨ho,he⟩ := parityCheck_sound (x:=x) (y:=y) h
  have hh : 0≤eval (half f) x y := by omega
  unfold value
  omega

theorem value_const (c : Nat) (x y : Nat) : value (const (c:Int)) x y=c := by
  simp [value,eval_const]

theorem value_add {f g : Form} {x y : Nat}
    (hf : 0≤eval f x y) (hg : 0≤eval g x y) :
    value (add f g) x y = value f x y+value g x y := by
  unfold value
  rw [eval_add]
  omega

theorem value_scale {f : Form} {x y : Nat} (hf : 0≤eval f x y) (k : Nat) :
    value (scale (k:Int) f) x y = k*value f x y := by
  unfold value
  rw [eval_scale,Int.toNat_mul (by omega : 0≤(k:Int)) hf]
  simp

theorem value_sub {f g : Form} {x y : Nat} (hf : 0≤eval f x y) (hg : 0≤eval g x y) :
    value (sub f g) x y = value f x y-value g x y := by
  unfold value
  rw [eval_sub]
  omega

#print axioms ge_sound
#print axioms parity_value
end BB6Coverage.Agent47H081.Affine
