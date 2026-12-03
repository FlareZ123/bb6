import E2B24QueueCore

namespace BB6.Agent48E2B24Queue
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent49Box6 BB6.Agent48Box11Branch
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Block index k denotes the positive integer k+1 in the paper proof. -/
def body (k : Nat) : List Bool := rep Y (2*k+1) ++ [true,true]
def block (k : Nat) : List Bool := false :: body k
def words : List Nat → List Bool
  | [] => []
  | k::ks => block k ++ words ks

def Reach (alt : Bool) (a b : Z0) : Prop :=
  ∃ n, run0 (table alt) n a = some b

theorem reachRefl (alt : Bool) (a : Z0) : Reach alt a a := ⟨0,rfl⟩
theorem reachJoin {alt : Bool} {a b c : Z0} (h : Reach alt a b)
    (g : Reach alt b c) : Reach alt a c := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨k,hk⟩ := g
  exact ⟨n+k,join0 hn hk⟩

theorem block_eq (k : Nat) : block k = rep X (2*k+2) ++ [true] := by
  unfold block body
  have h := rot0end (2*k+1) [true]
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

theorem words_append (xs ys : List Nat) : words (xs++ys) = words xs ++ words ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,words,ih,List.append_assoc]

theorem words_head (ks : List Nat) (R : List Bool) (hR : R.headD false = false) :
    (words ks ++ R).headD false = false := by
  cases ks with
  | nil => exact hR
  | cons k ks => rfl

theorem wordsZero (ks : List Nat) :
    false :: (words ks ++ [false]).tail = words ks ++ [false] := by
  cases ks <;> rfl

theorem tailRep (u : Nat) : (rep X (u+1)).tail = rep Y u ++ [true] := by
  have h := rot1 u []
  simpa only [rep,X,List.append_assoc,List.cons_append,List.nil_append,List.append_nil,List.tail_cons] using h

theorem repHead (u : Nat) : (rep X u).headD false = false := by cases u <;> rfl

theorem popOne (alt : Bool) (k : Nat) (L T : List Bool)
    (ht : T.headD false = false) :
    Reach alt (A ([false] ++ L) (body k ++ T)) (A ([false] ++ block k ++ L) T.tail) := by
  cases T with
  | nil =>
    refine ⟨2*(2*k+1)+3+extra alt,?_⟩
    simpa only [body,block_eq,List.append_assoc,List.append_nil,List.tail_nil] using popBlank alt (2*k+1) L
  | cons b R =>
    have hb : b = false := ht
    subst b
    refine ⟨2*(2*k+1)+3+extra alt,?_⟩
    simpa only [body,block_eq,List.append_assoc,List.cons_append,List.nil_append,List.tail_cons] using
      pop alt (2*k+1) L R

/-- A list of blocks is popped right-to-left into its reverse on the left.
    The trailing word may be empty (implicit blank) or begin with an explicit zero. -/
theorem popList (alt : Bool) (ks : List Nat) (L R : List Bool)
    (hR : R.headD false = false) :
    Reach alt (A ([false] ++ L) (words ks ++ R).tail)
      (A ([false] ++ words ks.reverse ++ L) R.tail) := by
  induction ks generalizing L with
  | nil => exact reachRefl alt _
  | cons k ks ih =>
    have h1 := popOne alt k L (words ks ++ R) (words_head ks R hR)
    have h2 := ih (block k ++ L)
    have H := reachJoin h1 h2
    simpa only [words,List.reverse_cons,words_append,block,List.append_assoc,List.cons_append,List.nil_append,List.append_nil,List.tail_cons] using H

theorem skipBlock (alt : Bool) (k : Nat) (L R : List Bool) :
    Reach alt (A ([false,false] ++ block k ++ L) (X ++ R))
      (A ([false,false] ++ L) (X ++ block k ++ R)) := by
  refine ⟨4*(2*k+2)+3+extra alt,?_⟩
  have h := skip alt (2*k+1) L ([true] ++ R)
  simpa only [show 2*k+1+1=2*k+2 by omega,show 2*k+1+2=2*k+3 by omega,block_eq,rep,X,List.append_assoc,List.cons_append,List.nil_append] using h

theorem skipList (alt : Bool) (ks : List Nat) (L R : List Bool) :
    Reach alt (A ([false,false] ++ words ks ++ L) (X ++ R))
      (A ([false,false] ++ L) (X ++ words ks.reverse ++ R)) := by
  induction ks generalizing R with
  | nil => exact reachRefl alt _
  | cons k ks ih =>
    have h1 := skipBlock alt k (words ks ++ L) R
    have h2 := ih (block k ++ R)
    have H := reachJoin h1 h2
    simpa only [words,List.reverse_cons,words_append,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using H

def base (ks : List Nat) : Z0 := A ([false] ++ words ks ++ [false]) []
def phase (P xs : List Nat) (u : Nat) : Z0 :=
  A ([false] ++ words P ++ (words xs ++ [false]).tail) (rep Y u ++ [true])

theorem phaseStart (alt : Bool) (P xs : List Nat) (u : Nat) :
    Reach alt (phase P xs u)
      (A ([false] ++ words xs ++ [false]) (X ++ words P.reverse ++ rep X u)) := by
  have h1 : Reach alt (phase P xs u)
      (A ([false,false] ++ words P ++ (words xs ++ [false]).tail) (X ++ rep X u)) := by
    refine ⟨6*u+7+extra alt,?_⟩
    exact bounce alt u (words P ++ (words xs ++ [false]).tail)
  have h2 := skipList alt P (words xs ++ [false]).tail (rep X u)
  have H := reachJoin h1 h2
  have hl : [false,false] ++ (words xs ++ [false]).tail = [false] ++ words xs ++ [false] := by
    have h := congrArg (List.cons false) (wordsZero xs)
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
  rwa [hl] at H

theorem phaseStep (alt : Bool) (P : List Nat) (b : Nat) (ys : List Nat) (u : Nat) :
    Reach alt (phase P (b::ys) (u+1)) (phase (P++[b+1]) ys u) := by
  have h1 := phaseStart alt P (b::ys) (u+1)
  have h2 : Reach alt
      (A ([false] ++ words (b::ys) ++ [false]) (X ++ words P.reverse ++ rep X (u+1)))
      (A (words ys ++ [false]) (words ((b+1)::P.reverse) ++ rep X (u+1)).tail) := by
    refine ⟨2*(2*b+2)+4,?_⟩
    have h := push alt (2*b+2) (words ys ++ [false]) ([true] ++ words P.reverse ++ rep X (u+1))
    change run0 (table alt) (2*(2*b+2)+4) (A ([false] ++ words (b::ys) ++ [false]) (X ++ words P.reverse ++ rep X (u+1))) = some (A (words ys ++ [false]) (body (b+1) ++ words P.reverse ++ rep X (u+1)))
    simpa only [words,block_eq,body,List.append_assoc,List.cons_append,List.nil_append,
      show 2*(b+1)+1=2*b+2+1 by omega] using h
  have h3 := popList alt ((b+1)::P.reverse) (words ys ++ [false]).tail (rep X (u+1)) (repHead (u+1))
  have hl : [false] ++ (words ys ++ [false]).tail = words ys ++ [false] := wordsZero ys
  rw [hl] at h3
  have H := reachJoin (reachJoin h1 h2) h3
  simpa only [phase,List.reverse_cons,List.reverse_reverse,tailRep] using H

/-- The extra explicit zero at the end of the left zipper appears after the
    first fill turn; it is retained here rather than quotiented away. -/
def fillState (P : List Nat) (u : Nat) (pad : Bool) : Z0 :=
  A ([false] ++ words P ++ (if pad then [false] else [])) (rep Y u ++ [true])

theorem turnPad (alt pad : Bool) (R : List Bool) :
    run0 (table alt) 6
      (A ([false,false] ++ (if pad then [false] else [])) (X ++ R)) =
        some (A [false,false] (body 0 ++ R)) := by
  cases alt <;> cases pad <;> rfl

theorem fillStep (alt : Bool) (P : List Nat) (u : Nat) (pad : Bool) :
    Reach alt (fillState P u pad)
      (A ([false] ++ words (P++[0]) ++ [false]) (rep X u).tail) := by
  let L : List Bool := if pad then [false] else []
  have h1 : Reach alt (fillState P u pad)
      (A ([false,false] ++ words P ++ L) (X ++ rep X u)) :=
    ⟨6*u+7+extra alt,bounce alt u (words P ++ L)⟩
  have h2 := skipList alt P L (rep X u)
  have h3 : Reach alt (A ([false,false] ++ L) (X ++ words P.reverse ++ rep X u))
      (A [false,false] (words (0::P.reverse) ++ rep X u).tail) := by
    refine ⟨6,?_⟩
    simpa only [words,block,List.append_assoc,List.cons_append,List.nil_append,List.tail_cons] using
      turnPad alt pad (words P.reverse ++ rep X u)
  have h4 := popList alt (0::P.reverse) [false] (rep X u) (repHead u)
  have H := reachJoin (reachJoin (reachJoin h1 h2) h3) h4
  simpa only [List.reverse_cons,List.reverse_reverse] using H

theorem fill (alt : Bool) (P : List Nat) (u : Nat) (pad : Bool) :
    Reach alt (fillState P u pad) (base (P ++ List.replicate (u+1) 0)) := by
  induction u generalizing P pad with
  | zero => exact fillStep alt P 0 pad
  | succ u ih =>
    have h1 := fillStep alt P (u+1) pad
    rw [tailRep] at h1
    have h2 := ih (P++[0]) true
    have H := reachJoin h1 h2
    simpa only [List.append_assoc,List.replicate_succ,List.cons_append,List.nil_append] using H

theorem drain (alt : Bool) (P xs : List Nat) (u : Nat) (h : xs.length ≤ u) :
    Reach alt (phase P xs u)
      (base (P ++ xs.map Nat.succ ++ List.replicate (u-xs.length+1) 0)) := by
  induction xs generalizing P u with
  | nil =>
    simpa [phase,fillState,words] using fill alt P u false
  | cons b ys ih =>
    cases u with
    | zero => simp at h
    | succ u =>
      have hy : ys.length ≤ u := by simp only [List.length_cons] at h; omega
      have h1 := phaseStep alt P b ys u
      have h2 := ih (P++[b+1]) u hy
      have H := reachJoin h1 h2
      simpa only [List.map_cons,List.length_cons,Nat.succ_sub_succ_eq_sub,List.append_assoc,List.cons_append,List.nil_append] using H

def next (a : Nat) (xs : List Nat) : List Nat :=
  xs.map Nat.succ ++ List.replicate (2*a+4-xs.length) 0

theorem epoch (alt : Bool) (a : Nat) (xs : List Nat) (h : xs.length ≤ 2*a+3) :
    ∃ t, 0<t ∧ run0 (table alt) t (base (a::xs)) = some (base (next a xs)) := by
  have h1 := pushBlank alt (2*a+2) (words xs ++ [false])
  have h1' : run0 (table alt) (2*(2*a+2)+4) (base (a::xs)) = some (phase [] xs (2*a+3)) := by
    unfold phase
    simp only [words,List.append_assoc,List.nil_append,List.cons_append]
    rw [wordsZero xs]
    simpa only [base,words,block_eq,List.append_assoc] using h1
  obtain ⟨t,ht⟩ := drain alt [] xs (2*a+3) h
  have ht' : run0 (table alt) t (phase [] xs (2*a+3)) = some (base (next a xs)) := by
    simpa only [next,List.nil_append,show 2*a+3-xs.length+1=2*a+4-xs.length by omega] using ht
  exact ⟨2*(2*a+2)+4+t,by omega,join0 h1' ht'⟩

inductive Stair : List Nat → Prop
  | one : Stair [0]
  | cons {a b : Nat} {xs : List Nat} : b ≤ a → a ≤ b+1 → Stair (b::xs) → Stair (a::b::xs)

theorem stairHead {a b : Nat} {xs : List Nat} (h : Stair (a::b::xs)) :
    b ≤ a ∧ a ≤ b+1 ∧ Stair (b::xs) := by cases h with | cons h1 h2 h3 => exact ⟨h1,h2,h3⟩

theorem zeroStair (n : Nat) : Stair (List.replicate (n+1) 0) := by
  induction n with
  | zero => exact Stair.one
  | succ n ih =>
    simp only [List.replicate_succ] at ih ⊢
    exact Stair.cons (by omega) (by omega) ih

theorem stairRaise {xs : List Nat} (h : Stair xs) (n : Nat) :
    Stair (xs.map Nat.succ ++ List.replicate (n+1) 0) := by
  induction h with
  | one =>
    have hz := zeroStair n
    simp only [List.replicate_succ] at hz
    simpa only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.replicate_succ] using
      (Stair.cons (a:=1) (b:=0) (by omega) (by omega) hz)
  | @cons a b xs h1 h2 h3 ih =>
    simp only [List.map_cons,List.cons_append] at ih ⊢
    exact Stair.cons (by omega) (by omega) ih

def Good (xs : List Nat) : Prop :=
  Stair xs ∧ 2 ≤ xs.length ∧ xs.length ≤ 2*xs.headD 0+4

theorem goodStep (a b : Nat) (xs : List Nat) (h : Good (a::b::xs)) :
    Good (next a (b::xs)) := by
  obtain ⟨hs,hl,hb⟩ := h
  obtain ⟨hab,hab',hst⟩ := stairHead hs
  have ht : (b::xs).length ≤ 2*a+3 := by
    simp only [List.length_cons,List.headD_cons] at hb ⊢
    omega
  have hp : 0 < 2*a+4-(b::xs).length := by omega
  have hh := stairRaise hst (2*a+4-(b::xs).length-1)
  rw [show 2*a+4-(b::xs).length-1+1=2*a+4-(b::xs).length by omega] at hh
  refine ⟨hh,?_,?_⟩
  · simp only [next,List.length_append,List.length_map,List.length_replicate]
    omega
  · have hnlen : (next a (b::xs)).length = 2*a+4 := by
      simp only [next,List.length_append,List.length_map,List.length_replicate]
      omega
    have hhead : (next a (b::xs)).headD 0 = b+1 := rfl
    rw [hnlen,hhead]
    omega

theorem goodNext (alt : Bool) (xs : List Nat) (h : Good xs) :
    ∃ t ys, 0<t ∧ Good ys ∧ run0 (table alt) t (base xs) = some (base ys) := by
  cases xs with
  | nil => have := h.2.1; simp at this
  | cons a xs =>
    cases xs with
    | nil => have := h.2.1; simp at this
    | cons b ys =>
      have hb := h.2.2
      have ht : (b::ys).length ≤ 2*a+3 := by simp only [List.length_cons,List.headD_cons] at hb ⊢; omega
      obtain ⟨t,hp,hr⟩ := epoch alt a (b::ys) ht
      exact ⟨t,next a (b::ys),hp,goodStep a b ys h,hr⟩

theorem seed (alt : Bool) : run0 (table alt) (if alt then 76 else 64) ⟨0,[],[]⟩ =
    some (base [0,0]) := by cases alt <;> rfl

theorem initialGood : Good [0,0] := by
  exact ⟨Stair.cons (by omega) (by omega) Stair.one,by decide,by decide⟩

theorem never (alt : Bool) (m : Machine)
    (hm : compatible (fromCodes #[8,25,11,24,17,13,11,3,2,21,6,if alt then 10 else 2]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  have arbitrary : ∀ k, ∃ t xs, k ≤ t ∧ Good xs ∧
      run0 (table alt) t ⟨0,[],[]⟩ = some (base xs) := by
    intro k
    induction k with
    | zero => exact ⟨_,[0,0],by omega,initialGood,seed alt⟩
    | succ k ih =>
      obtain ⟨t,xs,ht,hg,hr⟩ := ih
      obtain ⟨v,ys,hv,hy,hs⟩ := goodNext alt xs hg
      exact ⟨t+v,ys,by omega,hy,join0 hr hs⟩
  intro n
  obtain ⟨t,xs,ht,hg,hr⟩ := arbitrary n
  have hz : (zrun (table alt) t start).map project = some (base xs) :=
    (run_project (table alt) t start).trans hr
  cases h : zrun (table alt) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table alt) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n BB6Coverage.blank).bind (run m (t-n)) = some (embed z) at H
    cases he : run m n BB6Coverage.blank with
    | none => rw [he] at H; contradiction
    | some c => rfl

theorem never2 (m : Machine) (hm : compatible (fromCodes #[8,25,11,24,17,13,11,3,2,21,6,2]) m) : NeverHalts m :=
  never false m hm

theorem never10 (m : Machine) (hm : compatible (fromCodes #[8,25,11,24,17,13,11,3,2,21,6,10]) m) : NeverHalts m :=
  never true m hm

#print axioms epoch
#print axioms never2
#print axioms never10
end BB6.Agent48E2B24Queue
