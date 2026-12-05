import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50OneLAPair
open BB6Coverage BB6Coverage.Agent31Pump
def tab (v : Bool) : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => some (some ⟨true,true,3⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,false,4⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,true,3⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,true => if v then some (some ⟨true,false,3⟩) else some (some ⟨false,false,0⟩)
  | _,_ => none
abbrev A (l r : List Bool) : Z0 := ⟨0,l,r⟩
abbrev D (l r : List Bool) : Z0 := ⟨3,l,r⟩
abbrev F (l r : List Bool) : Z0 := ⟨5,l,r⟩
abbrev O (n : Nat) : List Bool := rep [true] n
abbrev Z (n : Nat) : List Bool := rep [false] n
def Step (v : Bool) (a b : Z0) : Prop := ∃ k : Nat, 0 < k ∧ run0 (tab v) k a = some b
theorem ofRun {v : Bool} {n : Nat} {a b : Z0} (hn : 0 < n)
    (h : run0 (tab v) n a = some b) : Step v a b := ⟨n,hn,h⟩
theorem Step.trans {v : Bool} {a b c : Z0} (h : Step v a b) (g : Step v b c) : Step v a c := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,hk,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩
theorem radd (b : Bool) (n k : Nat) : rep [b] (n+k) = rep [b] n++rep [b] k := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [rep,List.append_assoc,ih]
theorem dsweep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (tab v) n (D (true::L) (O n++R)) =
      some (D (true::(Z n++L)) R) := by
  have H := sweepR (tab v) 3 [true] [] [true] [false] 1
    (by intro l r; rfl) n L R
  simpa only [List.cons_append,List.nil_append,List.singleton_append,Nat.one_mul] using H
theorem asweep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (tab v) (3*n) (A (O n++L) (true::R)) =
      some (A L (true::(Z n++R))) := by
  have H := sweepL (tab v) 0 [] [true] [true] [false] 3
    (by intro l r; rfl) n L R
  simpa only [List.cons_append,List.nil_append,List.singleton_append] using H
theorem push (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (tab v) (n+5) (A (false::L) (O (n+2)++false::R)) =
      some (A (Z n++[true,true]++L) ([true,true]++R)) := by
  have h0 : run0 (tab v) 2 (A (false::L) ([true,true]++(O n++false::R))) =
      some (D (true::[true,true]++L) (O n++false::R)) := by rfl
  have h1 := dsweep v n ([true,true]++L) (false::R)
  have h2 : run0 (tab v) 3 (D (true::(Z n++([true,true]++L))) (false::R)) =
      some (A (Z n++([true,true]++L)) ([true,true]++R)) := by rfl
  have H := join0 (join0 h0 h1) h2
  have hh : O (n+2) = [true,true]++O n := by
    rw [show n+2=2+n by omega]
    exact radd true 2 n
  rw [show n+5=2+n+3 by omega,hh]
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using H
theorem pushEnd (v : Bool) (n : Nat) (L : List Bool) :
    run0 (tab v) (n+5) (A (false::L) (O (n+2))) =
      some (A (Z n++[true,true]++L) [true,true]) := by
  have h0 : run0 (tab v) 2 (A (false::L) ([true,true]++O n)) =
      some (D (true::[true,true]++L) (O n)) := by rfl
  have h1 := dsweep v n ([true,true]++L) []
  have h1' : run0 (tab v) n (D (true::[true,true]++L) (O n)) =
      some (D (true::(Z n++([true,true]++L))) []) := by simpa only [List.append_nil,List.cons_append] using h1
  have h2 : run0 (tab v) 3 (D (true::(Z n++([true,true]++L))) []) =
      some (A (Z n++([true,true]++L)) [true,true]) := by rfl
  have H := join0 (join0 h0 h1') h2
  have hh : O (n+2) = [true,true]++O n := by
    rw [show n+2=2+n by omega]
    exact radd true 2 n
  rw [show n+5=2+n+3 by omega,hh]
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using H

theorem finish (v : Bool) (t : Nat) (L R : List Bool) :
    Step v (A (false::(O (2*t)++false::L)) ([true,true,false]++R))
      (A (false::L) (true::(Z (2*t+2)++true::R))) := by
  have h0 := push v 0 (O (2*t)++false::L) R
  have h0' : run0 (tab v) 5 (A (false::(O (2*t)++false::L)) ([true,true,false]++R)) =
      some (A (O (2*t+2)++false::L) ([true,true]++R)) := by
    have hh : O (2*t+2) = [true,true]++O (2*t) := by
      rw [show 2*t+2=2+2*t by omega]
      exact radd true 2 (2*t)
    rw [hh]
    simpa only [rep,List.nil_append,List.append_assoc,List.cons_append] using h0
  have h1 := asweep v (2*t+2) (false::L) (true::R)
  exact ofRun (by omega) (join0 h0' h1)
theorem finishEnd (v : Bool) (t : Nat) (L : List Bool) :
    Step v (A (false::(O (2*t)++false::L)) [true,true])
      (A (false::L) (true::(Z (2*t+2)++[true]))) := by
  have h0 := pushEnd v 0 (O (2*t)++false::L)
  have h0' : run0 (tab v) 5 (A (false::(O (2*t)++false::L)) [true,true]) =
      some (A (O (2*t+2)++false::L) [true,true]) := by
    have hh : O (2*t+2) = [true,true]++O (2*t) := by
      rw [show 2*t+2=2+2*t by omega]
      exact radd true 2 (2*t)
    rw [hh]
    simpa only [rep,List.nil_append,List.append_assoc,List.cons_append] using h0
  have h1 := asweep v (2*t+2) (false::L) [true]
  exact ofRun (by omega) (join0 h0' h1)
inductive Tail where
  | nil
  | gap (g : Nat) (t : Tail)
def enc : Tail → List Bool
  | .nil => []
  | .gap g t => Z (2*g+1)++[true]++enc t
def denc : List Bool → List Bool
  | [] => []
  | b::d => (if b then [false,true,true] else [false,false,false])++denc d
theorem tripleZero (n : Nat) : Z (3*n) = denc (List.replicate n false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh : Z (3*(n+1)) = [false,false,false]++Z (3*n) := by
      rw [show 3*(n+1)=3+3*n by omega]
      exact radd false 3 (3*n)
    rw [hh,ih]
    simp only [List.replicate_succ,denc]
    rfl
theorem dencAdd (a b : List Bool) : denc (a++b) = denc a++denc b := by
  induction a with
  | nil => rfl
  | cons h t ih => simp only [List.cons_append,denc,ih,List.append_assoc]
theorem push3 (v : Bool) (t : Nat) (L R : List Bool) :
    Step v (A (false::(O (2*t)++false::L)) ([true,true,true,false]++R))
      (A (false::(O (2*(t+1))++false::L)) ([true,true]++R)) := by
  have H := push v 1 (O (2*t)++false::L) R
  have hh : O (2*(t+1)) = [true,true]++O (2*t) := by
    rw [show 2*(t+1)=2+2*t by omega]
    exact radd true 2 (2*t)
  rw [hh]
  exact ofRun (by decide : 0 < 6) (by simpa only [rep,List.cons_append,List.nil_append,List.append_assoc] using H)
theorem push3End (v : Bool) (t : Nat) (L : List Bool) :
    Step v (A (false::(O (2*t)++false::L)) [true,true,true])
      (A (false::(O (2*(t+1))++false::L)) [true,true]) := by
  have H := pushEnd v 1 (O (2*t)++false::L)
  have hh : O (2*(t+1)) = [true,true]++O (2*t) := by
    rw [show 2*(t+1)=2+2*t by omega]
    exact radd true 2 (2*t)
  rw [hh]
  exact ofRun (by decide : 0 < 6) (by simpa only [rep,List.cons_append,List.nil_append,List.append_assoc] using H)
theorem gapSplit (g : Nat) (t : Tail) :
    enc (.gap (g+1) t) = false::false::enc (.gap g t) := by
  have hh : Z (2*(g+1)+1) = [false,false]++Z (2*g+1) := by
    rw [show 2*(g+1)+1=2+(2*g+1) by omega]
    exact radd false 2 (2*g+1)
  simp only [enc,hh,List.append_assoc,List.cons_append,List.nil_append]
/-- Consume the chain of isolated ones until a gap of length at least three,
    or the blank end. The output gap is even and the remaining tail is odd. -/
theorem scan (v : Bool) (u : Tail) (t : Nat) (L : List Bool) :
    ∃ k : Nat, ∃ w : Tail,
      Step v (A (false::(O (2*t)++false::L)) ([true,true,true]++enc u))
        (A (false::L) (true::(Z (2*k+2)++true::enc w))) := by
  induction u generalizing t with
  | nil =>
    refine ⟨t+1,.nil,?_⟩
    have H := (push3End v t L).trans (finishEnd v (t+1) L)
    simpa only [enc,List.append_nil,show 2*(t+1)+2=2*(t+1)+2 by rfl] using H
  | gap g u ih =>
    cases g with
    | zero =>
      have h0 := push3 v t L (true::enc u)
      obtain ⟨k,w,h1⟩ := ih (t+1)
      refine ⟨k,w,?_⟩
      have h0' : Step v (A (false::(O (2*t)++false::L)) ([true,true,true]++enc (.gap 0 u)))
        (A (false::(O (2*(t+1))++false::L)) ([true,true,true]++enc u)) := by
        simpa only [enc,rep,List.append_assoc,List.cons_append,List.nil_append] using h0
      exact h0'.trans h1
    | succ g =>
      have h0 := push3 v t L (false::enc (.gap g u))
      have h1 := finish v (t+1) L (enc (.gap g u))
      refine ⟨t+1,.gap g u,?_⟩
      have h0' : Step v (A (false::(O (2*t)++false::L)) ([true,true,true]++enc (.gap (g+1) u)))
        (A (false::(O (2*(t+1))++false::L)) ([true,true,false]++enc (.gap g u))) := by
        simpa only [gapSplit,List.append_assoc,List.cons_append,List.nil_append] using h0
      exact h0'.trans h1
theorem digitPrefix (s : Nat) (d : List Bool) :
    Z (3*(s+1))++[true,true]++denc d =
      false::false::denc (List.replicate s false++true::d) := by
  have hh : Z (3*(s+1)) = Z (3*s)++[false,false,false] := by
    rw [show 3*(s+1)=3*s+3 by omega]
    exact radd false (3*s) 3
  have hh2 : Z (3*(s+1)) = [false,false,false]++Z (3*s) := by
    rw [show 3*(s+1)=3+3*s by omega]
    exact radd false 3 (3*s)
  rw [hh2,dencAdd,← tripleZero]
  have hrot : Z (3*s)++[false] = false::Z (3*s) := by
    exact rep_snoc [false] (3*s)
  simp only [denc,List.append_assoc,List.cons_append,List.nil_append]
  have h : false::(Z (3*s)++true::true::denc d) = Z (3*s)++false::true::true::denc d := by
    have H := congrArg (·++[true,true]++denc d) hrot.symm
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using H
  rw [h]
  rfl
theorem front (v : Bool) (s : Nat) (d : List Bool) (u : Tail) :
    ∃ k : Nat, ∃ w : Tail,
      Step v (A (false::denc d) (O (3*(s+1)+2)++enc u))
        (A (false::denc (List.replicate s false++true::d))
          (true::(Z (2*k+2)++true::enc w))) := by
  let L := denc (List.replicate s false++true::d)
  have hl : Z (3*(s+1))++[true,true]++denc d = false::false::L := digitPrefix s d
  cases u with
  | nil =>
    have h := pushEnd v (3*(s+1)) (denc d)
    rw [hl] at h
    have h0 : Step v (A (false::denc d) (O (3*(s+1)+2)++enc .nil))
        (A (false::(O (2*0)++false::L)) [true,true]) := by
      exact ofRun (n:=3*(s+1)+5) (by omega) (by simpa only [enc,List.append_nil,Nat.mul_zero,rep,List.nil_append] using h)
    refine ⟨0,.nil,?_⟩
    simpa only [enc,List.append_nil] using h0.trans (finishEnd v 0 L)
  | gap g u =>
    cases g with
    | zero =>
      have h := push v (3*(s+1)) (denc d) (true::enc u)
      rw [hl] at h
      have h0 : Step v (A (false::denc d) (O (3*(s+1)+2)++enc (.gap 0 u)))
          (A (false::(O (2*0)++false::L)) ([true,true,true]++enc u)) := by
        exact ofRun (n:=3*(s+1)+5) (by omega) (by simpa only [enc,Nat.mul_zero,rep,List.append_assoc,List.cons_append,List.nil_append] using h)
      obtain ⟨k,w,h1⟩ := scan v u 0 L
      exact ⟨k,w,h0.trans h1⟩
    | succ g =>
      have h := push v (3*(s+1)) (denc d) (false::enc (.gap g u))
      rw [hl] at h
      have h0 : Step v (A (false::denc d) (O (3*(s+1)+2)++enc (.gap (g+1) u)))
          (A (false::(O (2*0)++false::L)) ([true,true,false]++enc (.gap g u))) := by
        exact ofRun (n:=3*(s+1)+5) (by omega) (by simpa only [gapSplit,Nat.mul_zero,rep,List.cons_append,List.nil_append] using h)
      exact ⟨0,.gap g u,h0.trans (finish v 0 L (enc (.gap g u)))⟩
def popcost (v : Bool) : Nat := if v then 3 else 7
theorem fOne (v : Bool) (L R : List Bool) :
    Step v (F ([true,false,true,true]++L) R)
      (F (true::L) ([true,true,true]++R)) :=
  ofRun (n:=popcost v) (by cases v <;> decide) (by cases v <;> rfl)
theorem fZero (v : Bool) (L R : List Bool) :
    Step v (F ([true,false,false,false]++L) R)
      (A (false::L) ([true,true,true]++R)) :=
  ofRun (n:=popcost v) (by cases v <;> decide) (by cases v <;> rfl)
theorem fEnd (v : Bool) (R : List Bool) :
    Step v (F [true] R) (A [] ([true,true,true]++R)) :=
  ofRun (n:=popcost v) (by cases v <;> decide) (by cases v <;> rfl)
theorem carry (v : Bool) (d R : List Bool) :
    ∃ (s : Nat) (d' l : List Bool),
      l.headD false = false ∧ l.tail = denc d' ∧
      Step v (F (true::denc d) R) (A l (O (3*(s+1))++R)) := by
  induction d generalizing R with
  | nil =>
    exact ⟨0,[],[],rfl,rfl,fEnd v R⟩
  | cons b d ih =>
    cases b with
    | false =>
      exact ⟨0,d,false::denc d,rfl,rfl,by exact fZero v (denc d) R⟩
    | true =>
      have h0 : Step v (F (true::denc (true::d)) R) (F (true::denc d) ([true,true,true]++R)) := by
        exact fOne v (denc d) R
      obtain ⟨s,d',l,hl,ht,h1⟩ := ih ([true,true,true]++R)
      refine ⟨s+1,d',l,hl,ht,?_⟩
      have hh : O (3*(s+1+1)) = O (3*(s+1))++[true,true,true] := by
        rw [show 3*(s+1+1)=3*(s+1)+3 by omega]
        exact radd true (3*(s+1)) 3
      rw [hh]
      simpa only [List.append_assoc] using h0.trans h1
theorem fstart (v : Bool) (k : Nat) (d : List Bool) (w : Tail) :
    Step v (A (false::denc d) (true::(Z (2*k+2)++true::enc w)))
      (F (true::denc d) ([true,true]++enc (.gap k w))) := by
  have hh : Z (2*k+2) = false::Z (2*k+1) := by
    rw [show 2*k+2=2*k+1+1 by omega]
    rfl
  rw [hh]
  exact ofRun (n:=4) (by decide) (by simp only [enc,List.cons_append,List.append_assoc,List.nil_append]; rfl)
theorem unpad (v : Bool) (l R : List Bool) (hl : l.headD false = false) {b : Z0}
    (h : Step v (A (false::l.tail) R) b) : Step v (A l R) b := by
  obtain ⟨n,hn,hr⟩ := h
  refine ⟨n,hn,?_⟩
  cases n with
  | zero => omega
  | succ n =>
    cases l with
    | nil => exact hr
    | cons b l =>
      cases b
      · exact hr
      · contradiction
theorem returnA (v : Bool) (l d : List Bool) (s : Nat) (u : Tail)
    (hl : l.headD false = false) (ht : l.tail = denc d) :
    ∃ (l' d' : List Bool) (s' : Nat) (u' : Tail),
      l'.headD false = false ∧ l'.tail = denc d' ∧
      Step v (A l (O (3*(s+1)+2)++enc u))
        (A l' (O (3*(s'+1)+2)++enc u')) := by
  obtain ⟨k,w,h0⟩ := front v s d u
  let d0 := List.replicate s false++true::d
  have h1 := fstart v k d0 w
  obtain ⟨s',d',l',hl',ht',h2⟩ := carry v d0 ([true,true]++enc (.gap k w))
  refine ⟨l',d',s',.gap k w,hl',ht',?_⟩
  have H := h0.trans (h1.trans h2)
  have hh : O (3*(s'+1)+2) = O (3*(s'+1))++[true,true] := radd true (3*(s'+1)) 2
  rw [hh]
  apply unpad v l _ hl
  rw [ht]
  simpa only [List.append_assoc] using H
def Good (z : Z0) : Prop :=
  ∃ (l d : List Bool) (s : Nat) (u : Tail),
    l.headD false = false ∧ l.tail = denc d ∧ z = A l (O (3*(s+1)+2)++enc u)
theorem advance (v : Bool) (z : Z0) (h : Good z) :
    ∃ z', Step v z z' ∧ Good z' := by
  obtain ⟨l,d,s,u,hl,ht,rfl⟩ := h
  obtain ⟨l',d',s',u',hl',ht',h⟩ := returnA v l d s u hl ht
  exact ⟨_,h,⟨l',d',s',u',hl',ht',rfl⟩⟩
def seed : Z0 := A [] (O 11++enc (.gap 0 (.gap 1 .nil)))
theorem seedGood : Good seed := ⟨[],[],2,.gap 0 (.gap 1 .nil),rfl,rfl,rfl⟩
def entry (v : Bool) : Nat := if v then 150 else 178
theorem first (v : Bool) : run0 (tab v) (entry v) ⟨0,[],[]⟩ = some seed := by cases v <;> decide
theorem live (v : Bool) (k : Nat) :
    ∃ t z, k ≤ t ∧ run0 (tab v) t ⟨0,[],[]⟩ = some z ∧ Good z := by
  induction k with
  | zero => exact ⟨entry v,seed,by omega,first v,seedGood⟩
  | succ k ih =>
    obtain ⟨t,z,ht,hr,hg⟩ := ih
    obtain ⟨z',⟨c,hc,he⟩,hg'⟩ := advance v z hg
    exact ⟨t+c,z',by omega,join0 hr he,hg'⟩
theorem never (v : Bool) (m : Machine) (hm : compatible (tab v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,z,ht,hr,_⟩ := live v n
  have hz : (BB6Coverage.Agent50Zipper.zrun (tab v) t start).map project = some z :=
    (run_project (tab v) t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun (tab v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound (tab v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms returnA
#print axioms live
#print axioms never
end BB6.Agent50OneLAPair
