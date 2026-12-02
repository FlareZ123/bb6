import H272RankBound

namespace H272CutPairs
open H272RankBound
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def Reset (a b : Int) : Prop :=
  (a=6 ∧ b%2=1) ∨ (a=22 ∧ (a+b)%4=0)

def bit (e : Bool) : Int := if e then 1 else 0

def delta (s : Int) (e : Bool) : Int :=
  if e then (if s%4=3 then 10 else 14) else 6

def bias (s : Int) (e : Bool) : Int :=
  if e then (if s%4=3 then 10 else 26) else 0

def Pair (e : Bool) (s a t b : Int) : Prop :=
  t=s+delta s e ∧ b=4*a-2*bit e*s+bias s e

theorem delta_bounds (s : Int) (e : Bool) :
    6≤delta s e ∧ delta s e≤14 ∧ delta s e%4=2 := by
  cases e <;> simp [delta] <;> split <;> decide

theorem bias_bounds (s : Int) (e : Bool) :
    0≤bias s e ∧ bias s e≤26 ∧ bias s e%2=0 := by
  cases e <;> simp [bias] <;> split <;> decide

theorem bit_bounds (e : Bool) : 0≤bit e ∧ bit e≤1 := by cases e <;> decide

theorem step_rank_upper {a b c d r : Int} (h : aStep a b = some (c,d,r)) :
    c+d≤a+b+20 := by
  unfold aStep at h
  repeat' first | split at h | contradiction
  all_goals simp only [Option.some.injEq,Prod.mk.injEq] at h
  all_goals omega

theorem step_nonreset_parity {a b c d r : Int} (hi : Inv a b)
    (h : aStep a b = some (c,d,r)) (hn : ¬ Reset c d) :
    (c+d)%2=1-(a+b)%2 := by
  obtain ⟨ha2,ha,hb⟩ := hi
  unfold aStep at h
  repeat' first | split at h | contradiction
  all_goals simp only [Option.some.injEq,Prod.mk.injEq] at h
  all_goals obtain ⟨rfl,rfl,rfl⟩ := h
  all_goals try (exfalso; apply hn; unfold Reset; omega)
  all_goals omega

/-- Two nonreset macro outputs from an odd-rank state are necessarily
    DD, UD, or VD. The relaxed affine relation retains all such paths. -/
theorem ordinary_pair {a b c d u v r t : Int}
    (hi : Inv a b) (ho : (a+b)%2=1)
    (h1 : aStep a b = some (c,d,r))
    (h2 : aStep c d = some (u,v,t))
    (hn1 : ¬ Reset c d) (hn2 : ¬ Reset u v) :
    ∃ e, Pair e (a+b) (a+6) (u+v) (u+6) := by
  obtain ⟨ha2,ha,hb⟩ := hi
  unfold aStep at h1
  repeat' first | split at h1 | contradiction
  all_goals simp only [Option.some.injEq,Prod.mk.injEq] at h1
  all_goals obtain ⟨rfl,rfl,rfl⟩ := h1
  all_goals try (exfalso; apply hn1; unfold Reset; omega)
  all_goals try omega
  all_goals unfold aStep at h2
  all_goals repeat' first | split at h2 | contradiction
  all_goals simp only [Option.some.injEq,Prod.mk.injEq] at h2
  all_goals obtain ⟨rfl,rfl,rfl⟩ := h2
  all_goals try (exfalso; apply hn2; unfold Reset; omega)
  all_goals try omega
  all_goals first
    | refine ⟨false,?_⟩; simp [Pair,delta,bias,bit]; omega
    | refine ⟨true,?_⟩; simp [Pair,delta,bias,bit]; split <;> omega

/-- Digits are stored least significant first, i.e. the last pair first. -/
def cantor : List Bool → Int
  | [] => 0
  | e::es => bit e+4*cantor es

def pow4 : Nat → Int
  | 0 => 1
  | n+1 => 4*pow4 n

theorem pow4_pos (n : Nat) : 0<pow4 n := by
  induction n with
  | zero => decide
  | succ n ih => simp [pow4]; omega

theorem cantor_bounds (es : List Bool) :
    0≤cantor es ∧ 3*cantor es<pow4 es.length := by
  induction es with
  | nil => decide
  | cons e es ih =>
    have hb := bit_bounds e
    simp [cantor,pow4]
    omega

theorem pow4_add (m n : Nat) : pow4 (m+n)=pow4 m*pow4 n := by
  induction n with
  | zero => simp [pow4]
  | succ n ih =>
    rw [Nat.add_succ,pow4,pow4,ih]
    rw [←Int.mul_assoc,Int.mul_comm 4 (pow4 m),Int.mul_assoc]

theorem cantor_append (xs ys : List Bool) :
    cantor (xs++ys)=cantor xs+pow4 xs.length*cantor ys := by
  induction xs with
  | nil => simp [cantor,pow4]
  | cons x xs ih =>
    simp [cantor,pow4,ih,Int.mul_add,Int.mul_assoc]
    omega

inductive PairPath : List Bool → Int → Int → Int → Int → Prop where
  | nil (s a : Int) : PairPath [] s a s a
  | snoc {es : List Bool} {s a u v t b : Int} {e : Bool} :
      PairPath es s a u v → Pair e u v t b → PairPath (e::es) s a t b

theorem path_rank {es : List Bool} {s a t b : Int} (h : PairPath es s a t b) :
    s+6*(es.length:Int)≤t ∧ t≤s+14*(es.length:Int) ∧ (t-s-2*(es.length:Int))%4=0 := by
  induction h with
  | nil => simp
  | @snoc es s a u v t b e hp he ih =>
    have hd := delta_bounds u e
    unfold Pair at he
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one]
    omega

/-- Forward affine error with explicit geometric envelope. -/
theorem forward_error {es : List Bool} {s a t b : Int}
    (h : PairPath es s a t b) :
    ∃ E : Int, pow4 es.length*a=b+2*s*cantor es+E ∧
      -9*pow4 es.length+9≤E ∧ E≤4*pow4 es.length-10*(es.length:Int)-4 := by
  induction h with
  | nil => exact ⟨0,by simp [pow4,cantor],by decide,by decide⟩
  | @snoc es s a u v t b e hp he ih =>
    obtain ⟨E,hE,hlo,hhi⟩ := ih
    obtain ⟨hr,hh,_⟩ := path_rank hp
    have hc := bias_bounds u e
    unfold Pair at he
    obtain ⟨ht,hb⟩ := he
    have hcomm : s*(4*cantor es)=4*(s*cantor es) := by
      rw [←Int.mul_assoc,Int.mul_comm s 4,Int.mul_assoc]
    refine ⟨4*E+2*bit e*(u-s)-bias u e,?_,?_,?_⟩
    all_goals cases e <;> simp [pow4,cantor,bit,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc] at *
    all_goals try rw [hcomm]
    all_goals omega

#print axioms ordinary_pair
#print axioms forward_error
end H272CutPairs
