import H081AffineRLE

namespace BB6Coverage.Agent47H081.Affine
open BB6Coverage Agent31Pump

theorem value_const_zero (x y : Nat) : value (const 0) x y=0 := by simp [value,eval,const]
theorem value_const_one (x y : Nat) : value (const 1) x y=1 := by simp [value,eval,const]
theorem value_const_two (x y : Nat) : value (const 2) x y=2 := by simp [value,eval,const]
theorem value_const_three (x y : Nat) : value (const 3) x y=3 := by simp [value,eval,const]

theorem value_scale_two {f : Form} {x y : Nat} (h : 0≤eval f x y) :
    value (scale 2 f) x y=2*value f x y := value_scale h 2
theorem value_scale_three {f : Form} {x y : Nat} (h : 0≤eval f x y) :
    value (scale 3 f) x y=3*value f x y := value_scale h 3

def plus (f : Form) (c : Nat) : Form := add f (const (c:Int))
def linear (f : Form) (k c : Nat) : Form := add (scale (k:Int) f) (const (c:Int))

theorem value_linear {f : Form} {x y : Nat} (hf : 0≤eval f x y)
    (k c : Nat) :
    value (linear f k c) x y=k*value f x y+c := by
  have h1 : 0≤eval (scale (k:Int) f) x y := by
    rw [eval_scale]
    exact Int.mul_nonneg (by omega) hf
  have h2 : 0≤eval (const (c:Int)) x y := by rw [eval_const]; omega
  unfold linear
  rw [value_add h1 h2,value_scale hf,value_const]

theorem value_plus {f : Form} {x y : Nat} (hf : 0≤eval f x y) (c : Nat) :
    value (plus f c) x y=value f x y+c := by
  have h2 : 0≤eval (const (c:Int)) x y := by rw [eval_const]; omega
  unfold plus
  rw [value_add hf h2,value_const]

def boost (q : Form) : List Form → List Form
  | [] => [scale 3 q]
  | n::R => add n (scale 3 q)::R

theorem right_boost {cs : List Form} {x y : Nat} (hc : Holds cs x y)
    {q : Form} (hq : pos cs q=true) (R : List Form)
    (hR : R.all (ge cs)=true) :
    right x y (boost q R)=boostRuns (value q x y) (right x y R) := by
  have hq' := pos_sound hc hq
  have hqv := value_pos_of_check hc hq
  have hh : 0≤eval (scale 3 q) x y := by rw [eval_scale]; omega
  cases R with
  | nil =>
    simp only [boost,right,List.map_cons,List.map_nil,boostRuns,
      show value q x y≠0 by omega,ite_false]
    exact congrArg (fun z => [z]) (value_scale (by omega : 0≤eval q x y) 3)
  | cons n R =>
    simp only [List.all_cons,Bool.and_eq_true] at hR
    have hn := ge_sound hc hR.1
    simp only [boost,right,List.map_cons,boostRuns,value_add hn hh,
      value_scale_three (by omega : 0≤eval q x y)]

theorem right_boost_one {cs : List Form} {x y : Nat} (hc : Holds cs x y)
    (R : List Form) (hR : R.all (ge cs)=true) :
    right x y (boost (const 1) R)=boostRuns 1 (right x y R) := by
  have hp : pos cs (const 1)=true := rfl
  simpa only [value_const_one] using right_boost hc hp R hR

theorem reset_nat_pos (a b : Nat) (L R : List Nat) :
    LiveAt (8+a+b) (sect (a::b::L) 3 R) (sect L (b+1) (a::boostRuns 1 R)) := by
  cases R with
  | nil => exact sect_reset_blank a b L
  | cons n R => exact sect_reset_pos a b n L R

theorem reset_nat_zero (b : Nat) (L R : List Nat) :
    LiveAt (8+b) (sect (0::b::L) 3 R) (sect L (b+2) (boostRuns 1 R)) := by
  cases R with
  | nil => exact sect_reset_blank_zero b L
  | cons n R => exact sect_reset_zero b n L R

/-- Certificate vocabulary: each action is a proved macro on a
symbolic left suffix and right suffix. Its arithmetic preconditions
are independently checked; normalization is handled outside the rule. -/
inductive Rule where
  | transfer (a n : Form) (L : RLE) (R : List Form)
  | even (k a : Form) (L : RLE) (R : List Form)
  | oddInner (k m a : Form) (L : RLE) (R : List Form)
  | oddEnd (k a : Form) (L : RLE)
  | pairs (a q : Form) (L : RLE) (R : List Form)
  | resetZero (b : Nat) (L : RLE) (R : List Form) (four : Bool)
  | resetPos (a : Form) (b : Nat) (L : RLE) (R : List Form) (four : Bool)
  deriving Repr

def Rule.src : Rule → State
  | .transfer a n L R => ⟨single a::L,2,n::R⟩
  | .even k a L R => ⟨single a::L,1,linear k 2 2::R⟩
  | .oddInner k m a L R => ⟨single a::L,1,linear k 2 1::plus m 1::R⟩
  | .oddEnd k a L => ⟨single a::L,1,[linear k 2 1]⟩
  | .pairs a q L R => ⟨single a::(const 1,scale 2 q)::L,3,R⟩
  | .resetZero b L R four => ⟨single (const 0)::single (const (b:Int))::L,if four then 4 else 3,R⟩
  | .resetPos a b L R four => ⟨single a::single (const (b:Int))::L,if four then 4 else 3,R⟩

def Rule.dst : Rule → State
  | .transfer a n L R => ⟨single (add a n)::L,3,R⟩
  | .even k a L R => ⟨(const 0,const 2)::(const 1,k)::single (plus a 1)::L,1,R⟩
  | .oddInner k m a L R => ⟨single m::(const 1,k)::single (plus a 1)::L,3,R⟩
  | .oddEnd k a L => ⟨single (const 1)::single (const 0)::(const 1,k)::single (plus a 1)::L,0,[]⟩
  | .pairs a q L R => ⟨single (add a q)::L,3,boost q R⟩
  | .resetZero b L R four => ⟨L,b+2,if four then const 3::R else boost (const 1) R⟩
  | .resetPos a b L R four => ⟨L,b+1,a::(if four then const 3::R else boost (const 1) R)⟩

def Rule.valid (cs : List Form) : Rule → Bool
  | .transfer a n _ _ => ge cs a && pos cs n
  | .even k a _ _ => ge cs k && ge cs a
  | .oddInner k m a _ _ => ge cs k && ge cs m && ge cs a
  | .oddEnd k a _ => ge cs k && ge cs a
  | .pairs a q _ R => ge cs a && pos cs q && R.all (ge cs)
  | .resetZero _ _ R _ => R.all (ge cs)
  | .resetPos a _ _ R _ => pos cs a && R.all (ge cs)

theorem rule_sound {cs : List Form} {x y : Nat} (hc : Holds cs x y)
    (r : Rule) (h : r.valid cs=true) :
    ∃ t, 0<t ∧ LiveAt t (encode x y r.src) (encode x y r.dst) := by
  cases r with
  | transfer a n L R =>
    simp only [Rule.valid,Bool.and_eq_true] at h
    have ha := ge_sound hc h.1
    have hn := pos_sound hc h.2
    have hn' := value_pos_of_check hc h.2
    refine ⟨5*value n x y,by omega,?_⟩
    simpa only [Rule.src,Rule.dst,encode,decode_single,right,List.map_cons,
      value_add ha (by omega : 0≤eval n x y)] using
      sect_gap2 (value a x y) (value n x y) (decode x y L) (right x y R)
  | even k a L R =>
    simp only [Rule.valid,Bool.and_eq_true] at h
    have hk := ge_sound hc h.1
    have ha := ge_sound hc h.2
    refine ⟨6*value k x y+5,by omega,?_⟩
    simpa only [Rule.src,Rule.dst,encode,decode_single,decode_block,right,List.map_cons,
      value_linear hk,value_plus ha,value_const,value_const_zero,value_const_one,value_const_two,List.replicate_succ,List.replicate_zero,
      List.cons_append,List.nil_append] using
      sect_gap1_even (value k x y) (value a x y) (decode x y L) (right x y R)
  | oddInner k m a L R =>
    simp only [Rule.valid,Bool.and_eq_true] at h
    have hk := ge_sound hc h.1.1
    have hm := ge_sound hc h.1.2
    have ha := ge_sound hc h.2
    refine ⟨6*value k x y+6+5*value m x y,by omega,?_⟩
    simpa only [Rule.src,Rule.dst,encode,decode_single,decode_block,right,List.map_cons,
      value_linear hk,value_plus ha,value_plus hm,value_const_one] using
      sect_gap1_odd_inner (value k x y) (value m x y) (value a x y) (decode x y L) (right x y R)
  | oddEnd k a L =>
    simp only [Rule.valid,Bool.and_eq_true] at h
    have hk := ge_sound hc h.1
    have ha := ge_sound hc h.2
    refine ⟨6*value k x y+4,by omega,?_⟩
    simpa only [Rule.src,Rule.dst,encode,decode_single,decode_block,right,List.map_cons,
      List.map_nil,value_linear hk,value_plus ha,value_const_one,value_const_zero] using
      sect_gap1_odd_end (value k x y) (value a x y) (decode x y L)
  | pairs a q L R =>
    simp only [Rule.valid,Bool.and_eq_true] at h
    have ha := ge_sound hc h.1.1
    have hq := pos_sound hc h.1.2
    have hq' := value_pos_of_check hc h.1.2
    have hb := right_boost hc h.1.2 R h.2
    refine ⟨pairCost (value a x y) (value q x y),by rw [pairCost_closed]; omega,?_⟩
    simpa only [Rule.src,Rule.dst,encode,decode_single,decode_block,value_const_one,
      value_scale_two (by omega : 0≤eval q x y),value_add ha (by omega : 0≤eval q x y),hb] using
      sect_reset_pairs_any (value a x y) (value q x y) (decode x y L) (right x y R)
  | resetZero b L R four =>
    cases four
    · have hb := right_boost_one hc R h
      refine ⟨8+b,by omega,?_⟩
      simpa only [Rule.src,Rule.dst,encode,decode_single,value_const,value_const_zero,Bool.false_eq_true,ite_false,hb] using
        reset_nat_zero b (decode x y L) (right x y R)
    · refine ⟨8+b,by omega,?_⟩
      simpa only [Rule.src,Rule.dst,encode,decode_single,value_const,value_const_zero,value_const_three,ite_true,right,List.map_cons] using
        sect_reset_four_zero b (decode x y L) (right x y R)
  | resetPos a b L R four =>
    simp only [Rule.valid,Bool.and_eq_true] at h
    cases four
    · have hb := right_boost_one hc R h.2
      refine ⟨8+value a x y+b,by omega,?_⟩
      simpa only [Rule.src,Rule.dst,encode,decode_single,value_const,value_const_zero,Bool.false_eq_true,ite_false,
        show right x y (a::boost (const 1) R)=value a x y::right x y (boost (const 1) R) by rfl,hb] using
        reset_nat_pos (value a x y) b (decode x y L) (right x y R)
    · refine ⟨8+value a x y+b,by omega,?_⟩
      simpa only [Rule.src,Rule.dst,encode,decode_single,value_const,value_const_zero,value_const_three,ite_true,right,List.map_cons] using
        sect_reset_four (value a x y) b (decode x y L) (right x y R)

#print axioms rule_sound
end BB6Coverage.Agent47H081.Affine
