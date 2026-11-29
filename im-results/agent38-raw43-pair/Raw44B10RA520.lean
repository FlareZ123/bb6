import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent38Raw44B10RA520
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/- Literal 1RB1LE_1RC0RA_0RD0RC_1LD1LB_1RF0LA_---1RE.
   Missing F0. Source candidate for Raw44-520.md. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨true,true,4⟩)
  | _,_ => none

abbrev X : List Bool := [false,true]
abbrev Y : List Bool := [true,false]
abbrev TT : List Bool := [true,true]
def o (n : Nat) := rep [true] n
def z (n : Nat) := rep [false] n

theorem rep_add' (P : List Bool) (a b : Nat) :
    rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem ones_add (a b : Nat) : o a ++ o b = o (a+b) :=
  (rep_add' [true] a b).symm
theorem zeros_add (a b : Nat) : z a ++ z b = z (a+b) :=
  (rep_add' [false] a b).symm

theorem pair_ones (n : Nat) : rep TT n = o (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      rep TT (n+1) = TT ++ rep TT n := rfl
      _ = o 2 ++ o (2*n) := by rw [ih]
      _ = o (2*(n+1)) := by rw [ones_add]; congr 1; omega

theorem rotY (j : Nat) : [true]++rep X j = rep Y j++[true] :=
  rotate true [false] j

-- Finite identities, including exact empty-list cases.
theorem pairF (L R : List Bool) :
    run0 table 2 ⟨4,[false]++L,Y++R⟩ = some ⟨4,[false]++TT++L,R⟩ := rfl
theorem endF (L R : List Bool) :
    run0 table 2 ⟨4,[false]++L,TT++R⟩ = some ⟨4,[true,true,true]++L,R⟩ := rfl
theorem pairE (L R : List Bool) :
    run0 table 2 ⟨4,TT++L,R⟩ = some ⟨4,L,Y++R⟩ := rfl
theorem startB (L R : List Bool) :
    run0 table 2 ⟨4,Y++L,R⟩ = some ⟨1,X++L,R⟩ := rfl
theorem startBlank (R : List Bool) :
    run0 table 2 ⟨4,[true],R⟩ = some ⟨1,X,R⟩ := rfl
theorem pairB (L R : List Bool) :
    run0 table 4 ⟨1,[false]++L,[true]++X++R⟩ =
      some ⟨1,[false]++X++L,[true]++R⟩ := rfl
theorem b_enter (L R : List Bool) :
    run0 table 1 ⟨1,[false]++L,[true]++R⟩ =
      some ⟨2,[true,true]++L,R⟩ := rfl
theorem c_step (L R : List Bool) :
    run0 table 1 ⟨2,[true]++L,[true]++R⟩ =
      some ⟨2,[true,false]++L,R⟩ := rfl
theorem c_end (L : List Bool) :
    run0 table 2 ⟨2,[true]++L,[]⟩ =
      some ⟨3,[false,false,false]++L,[]⟩ := rfl
theorem d_step (L R : List Bool) :
    run0 table 1 ⟨3,[false]++L,R⟩ = some ⟨3,L,[true]++R⟩ := rfl
theorem d_end (L R : List Bool) :
    run0 table 1 ⟨3,[true]++L,R⟩ = some ⟨1,L,[true]++R⟩ := rfl
theorem b_turn (L R : List Bool) :
    run0 table 2 ⟨1,[true]++L,[true]++R⟩ =
      some ⟨4,[false]++L,[true]++R⟩ := rfl

def Reach (a b : Z0) : Prop := ∃ t, run0 table t a = some b
theorem reached {a b : Z0} {t : Nat} (h : run0 table t a = some b) :
    Reach a b := ⟨t,h⟩
theorem rjoin {a b c : Z0} (h : Reach a b) (g : Reach b c) : Reach a c := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  exact ⟨n+m,join0 hn hm⟩

theorem b_loop (L : List Bool) (p : Nat) :
    Reach ⟨1,[false]++L,o (p+1)⟩ ⟨1,L,o (p+4)⟩ := by
  have h1 := b_enter L (o p)
  have h2 := sweepR table 2 [true] [] [true] [false] 1 c_step p ([true]++L) []
  have h2' : Reach ⟨2,[true,true]++L,o p⟩
      ⟨2,[true]++z p++[true]++L,[]⟩ := by
    apply reached
    simpa only [o,z,List.nil_append,List.append_nil,List.append_assoc] using h2
  have h3 := c_end (z p++[true]++L)
  have hz : [false,false,false]++(z p++[true]++L) =
      z (p+3)++[true]++L := by
    change z 3++(z p++[true]++L) = _
    rw [← List.append_assoc (z 3) (z p) ([true]++L),zeros_add,
      show 3+p=p+3 by omega]
    simp only [List.append_assoc]
  rw [hz] at h3
  have h4 := sweepL table 3 [] [] [false] [true] 1 d_step (p+3) ([true]++L) []
  have h4' : Reach ⟨3,z (p+3)++[true]++L,[]⟩
      ⟨3,[true]++L,o (p+3)⟩ := by
    apply reached
    simpa only [o,z,List.nil_append,List.append_nil,List.append_assoc] using h4
  have h5 := d_end L (o (p+3))
  have H := rjoin (rjoin (rjoin (rjoin (reached h1) h2') (reached h3)) h4') (reached h5)
  have he : [true]++o (p+3) = o (p+4) := by
    change o 1++o (p+3) = _
    rw [ones_add,show 1+(p+3)=p+4 by omega]
  rw [he] at H
  exact H

-- After E1 A0 both the framed and blank-left cases share this B phase.
theorem long_body (L : List Bool) (j p : Nat) :
    Reach ⟨1,X++L,rep Y (j+1)++o (p+1)⟩
      ⟨4,TT++rep Y j++TT++L,o (p+5)⟩ := by
  have hr : rep Y (j+1)++o (p+1) =
      [true]++rep X (j+1)++o p := by
    rw [rotY (j+1)]
    simp only [o,rep,List.append_assoc]
  have h := sweepR table 1 [false] [true] X X 4 pairB (j+1) ([true]++L) (o p)
  have h1 : Reach ⟨1,X++L,rep Y (j+1)++o (p+1)⟩
      ⟨1,[false,false,true]++rep X j++[true]++L,o (p+1)⟩ := by
    rw [hr]
    apply reached
    simpa only [rep,o,List.append_assoc] using h
  let K := rep X j++[true]++L
  have h1' : Reach ⟨1,X++L,rep Y (j+1)++o (p+1)⟩
      ⟨1,[false]++[false,true]++K,o (p+1)⟩ := by
    simpa only [K,List.append_assoc] using h1
  have h2 := b_loop ([false,true]++K) p
  have h3 := b_loop ([true]++K) (p+3)
  have h4 := b_turn K (o (p+6))
  have h5 := endF K (o (p+5))
  have h4' : Reach ⟨1,[true]++K,o (p+7)⟩
      ⟨4,[false]++K,o (p+7)⟩ := reached h4
  have h3' : Reach ⟨1,[false,true]++K,o (p+4)⟩
      ⟨1,[true]++K,o (p+7)⟩ := by
    simpa only [show p+3+1=p+4 by omega,show p+3+4=p+7 by omega] using h3
  have h5' : Reach ⟨4,[false]++K,o (p+7)⟩
      ⟨4,[true,true,true]++K,o (p+5)⟩ := by
    have he : TT++o (p+5) = o (p+7) := by
      change o 2++o (p+5) = _
      rw [ones_add,show 2+(p+5)=p+7 by omega]
    rw [he] at h5
    exact reached h5
  have H := rjoin (rjoin (rjoin (rjoin h1' h2) h3') h4') h5'
  have hl : [true,true,true]++K = TT++rep Y j++TT++L := by
    unfold K
    change TT++([true]++(rep X j++[true]++L)) = _
    rw [← List.append_assoc (rep X j) [true] L,
      ← List.append_assoc [true] (rep X j++[true]) L]
    rw [← List.append_assoc [true] (rep X j) [true],rotY j]
    simp only [List.append_assoc]
  rw [hl] at H
  exact H

theorem long_macro (L : List Bool) (j p : Nat) :
    Reach ⟨4,Y++L,rep Y (j+1)++o (p+1)⟩
      ⟨4,TT++rep Y j++TT++L,o (p+5)⟩ :=
  rjoin (reached (startB L _)) (long_body L j p)

theorem blank_macro (j p : Nat) :
    Reach ⟨4,[true],rep Y (j+1)++o (p+1)⟩
      ⟨4,TT++rep Y j++TT,o (p+5)⟩ := by
  have H := rjoin (reached (startBlank (rep Y (j+1)++o (p+1)))) (long_body [] j p)
  simpa only [List.append_nil] using H

-- Number of long macros in a recursive walk, exactly 2^j-1.
def count : Nat → Nat
  | 0 => 0
  | j+1 => 2*count j+1

theorem walk (j p : Nat) (L : List Bool) :
    Reach ⟨4,rep Y j++L,Y++o (p+1)⟩
      ⟨4,L,rep Y (j+1)++o (p+4*count j+1)⟩ := by
  induction j generalizing p L with
  | zero =>
    simpa only [count,Nat.mul_zero,Nat.add_zero,rep,List.nil_append,List.append_nil] using
      (reached (show run0 table 0 ⟨4,L,Y++o (p+1)⟩ = some ⟨4,L,Y++o (p+1)⟩ from rfl))
  | succ j ih =>
    let p1 := p+4*count j
    have h1 := ih p (Y++L)
    have h1' : Reach ⟨4,rep Y (j+1)++L,Y++o (p+1)⟩
        ⟨4,Y++L,rep Y (j+1)++o (p1+1)⟩ := by
      simpa only [p1,rep_snoc Y j,rep,List.append_assoc] using h1
    have h2 := long_macro L j p1
    have h3 := pairE (rep Y j++TT++L) (o (p1+5))
    have h4 := ih (p1+4) (TT++L)
    have h4' : Reach ⟨4,rep Y j++TT++L,Y++o (p1+5)⟩
        ⟨4,TT++L,rep Y (j+1)++o (p1+4+4*count j+1)⟩ := by
      simpa only [List.append_assoc,show p1+4+1=p1+5 by omega] using h4
    have h5 := pairE L (rep Y (j+1)++o (p1+4+4*count j+1))
    have H := rjoin (rjoin (rjoin (rjoin h1' h2) (reached h3)) h4') (reached h5)
    have he : p1+4+4*count j+1=p+4*count (j+1)+1 := by
      simp only [p1,count]; omega
    simpa only [rep,List.append_assoc,he] using H

def stage (j p : Nat) : Z0 := ⟨4,[],rep Y j++o (p+3)⟩

theorem prep (j p : Nat) :
    run0 table (2*j+2+2*(j+1)) (stage j p) =
      some ⟨4,[true],rep Y (j+1)++o (p+1)⟩ := by
  have h1 := sweepR table 4 [false] [] Y TT 2 pairF j [] (o (p+3))
  have h1' : run0 table (2*j) ⟨4,[false],rep Y j++o (p+3)⟩ =
      some ⟨4,[false]++rep TT j,o (p+3)⟩ := by
    simpa only [List.nil_append,List.append_nil] using h1
  have h2 := endF (rep TT j) (o (p+1))
  have he : TT++o (p+1) = o (p+3) := by
    change o 2++o (p+1) = _
    rw [ones_add,show 2+(p+1)=p+3 by omega]
  rw [he] at h2
  have hl : [true,true,true]++rep TT j = rep TT (j+1)++[true] := by
    rw [pair_ones j,pair_ones (j+1)]
    change o 3++o (2*j) = o (2*(j+1))++o 1
    rw [ones_add,ones_add,show 3+2*j=2*(j+1)+1 by omega]
  rw [hl] at h2
  have h3 := sweepL table 4 [] [] TT Y 2 pairE (j+1) [true] (o (p+1))
  have h3' : run0 table (2*(j+1)) ⟨4,rep TT (j+1)++[true],o (p+1)⟩ =
      some ⟨4,[true],rep Y (j+1)++o (p+1)⟩ := by
    simpa only [List.nil_append] using h3
  have H := join0 (join0 h1' h2) h3'
  -- The positive first step reads the same implicit zero for [] and [false].
  have hc : ∀ t r, run0 table (t+1) ⟨4,[],r⟩ =
      run0 table (t+1) ⟨4,[false],r⟩ := by
    intro t r; rfl
  unfold stage
  rw [show 2*j+2+2*(j+1)=(2*j+1+2*(j+1))+1 by omega,hc,
    ← show 2*j+2+2*(j+1)=(2*j+1+2*(j+1))+1 by omega]
  exact H

theorem growth (j p : Nat) :
    ∃ t, 0<t ∧ run0 table t (stage j p) =
      some (stage (j+2) (p+2+4*count j)) := by
  have h1 := prep j p
  have h2 := blank_macro j p
  have h3 := pairE (rep Y j++TT) (o (p+5))
  have h4 := walk j (p+4) TT
  have h4' : Reach ⟨4,rep Y j++TT,Y++o (p+5)⟩
      ⟨4,TT,rep Y (j+1)++o (p+4+4*count j+1)⟩ := by
    simpa only [show p+4+1=p+5 by omega] using h4
  have h5 := pairE [] (rep Y (j+1)++o (p+4+4*count j+1))
  have H := rjoin (rjoin (rjoin h2 (reached h3)) h4') (reached h5)
  have H' : Reach ⟨4,[true],rep Y (j+1)++o (p+1)⟩
      (stage (j+2) (p+2+4*count j)) := by
    simpa only [stage,rep,List.append_nil,List.append_assoc,
      show p+4+4*count j+1=p+2+4*count j+3 by omega] using H
  obtain ⟨t,ht⟩ := H'
  exact ⟨(2*j+2+2*(j+1))+t,by omega,join0 h1 ht⟩

def params : Nat → Nat × Nat
  | 0 => (2,2)
  | k+1 => let jp := params k; (jp.1+2,jp.2+2+4*count jp.1)

def family (k : Nat) : Z0 := stage (params k).1 (params k).2

theorem next (k : Nat) :
    ∃ t, 0<t ∧ run0 table t (family k) = some (family (k+1)) :=
  growth (params k).1 (params k).2

noncomputable def cost (k : Nat) := Classical.choose (next k)

theorem entry : run0 table 46 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 46 cost entry
    (fun k => (Classical.choose_spec (next k)).1)
    (fun k => (Classical.choose_spec (next k)).2) m hm

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent38Raw44B10RA520
