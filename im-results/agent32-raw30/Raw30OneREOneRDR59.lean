
import SweepPumping
namespace BB6.Agent32Raw30OneREOneRDR59
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,4⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

def o : Nat → List Bool
  | 0 => []
  | n+1 => true :: o n

theorem o_add (a b : Nat) : o (a+b) = o a ++ o b := by
  induction a with
  | zero => simp [o]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,o,o,ih]
    rfl

def T (n : Nat) : List Bool := false :: o n
def H : List Bool := [false,true]
def J : List Bool := [true,false]
def S : List Bool := [false,false,false,true]
def V (m : Nat) : List Bool := false::false::o m
def U (m : Nat) : List Bool := false::false::false::false::o m
def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩

theorem repJ_rot (n : Nat) : rep J (n+1) = true::(rep H n ++ [false]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+1=(n+1)+1 by omega,rep,ih]
    rfl

theorem repH_rot (n : Nat) : rep H n ++ [false] = false::rep J n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,List.append_assoc,ih]
    rfl

theorem rotateF (n : Nat) (R : List Bool) :
    rep H n ++ false::false::R = false::(rep J n ++ false::R) := by
  have h : rep H n ++ ([false] ++ false::R) =
      (rep H n ++ [false]) ++ false::R := by simp only [List.append_assoc]
  change rep H n ++ ([false] ++ false::R) = _
  rw [h,repH_rot]
  rfl

theorem marker (n m : Nat) (R : List Bool) :
    rep J (n+1) ++ false::(rep H (m+1) ++ R) =
      true::(rep H n ++ S ++ rep H m ++ R) := by
  rw [repJ_rot,rep]
  simp only [H,S,List.cons_append,List.nil_append,List.append_assoc]

theorem markerLast (n m : Nat) :
    rep J (n+1) ++ false::V m = true::(rep H n ++ U m) := by
  rw [repJ_rot]
  simp only [V,U,List.cons_append,List.nil_append,List.append_assoc]

theorem markerV (n m : Nat) :
    rep J (n+1) ++ false::o m = true::(rep H n ++ V m) := by
  rw [repJ_rot]
  simp only [V,List.cons_append,List.nil_append,List.append_assoc]

-- Arbitrary-tail primitive kernels.
theorem enter (L R : List Bool) :
    run0 table 3 (A (false::L) (true::R)) =
      some (F L (false::false::R)) := rfl

theorem scan2 (L R : List Bool) :
    run0 table 2 (F (true::true::L) R) = some (F L (H++R)) := rfl

theorem scan (k : Nat) (L R : List Bool) :
    run0 table (2*k) (F (o (2*k)++L) R) = some (F L (rep H k++R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2+2*k by omega,o_add,List.append_assoc]
    have h := join0 (scan2 (o (2*k)++L) R) (ih (H++R))
    rw [show 2+2*k=2*(k+1) by omega] at h
    rw [show 2+2*k=2*(k+1) by omega]
    rw [← List.append_assoc,rep_snoc H k] at h
    exact h

theorem finishOdd (L R : List Bool) (h : L.headD false = false) :
    run0 table 3 (F (true::L) (false::R)) = some (A (T 2++L.tail) R) := by
  cases L with
  | nil => rfl
  | cons b L =>
    cases b
    · rfl
    · contradiction

theorem finishEven (L R : List Bool) (h : L.headD false = false) :
    run0 table 5 (F (true::true::L) (false::R)) = some (A (T 3++L.tail) R) := by
  cases L with
  | nil => rfl
  | cons b L =>
    cases b
    · rfl
    · contradiction

theorem oddReturn (k : Nat) (L R : List Bool) (h : L.headD false = false) :
    run0 table (6+2*k) (A (T (2*k+1)++L) (true::R)) =
      some (A (T 2++L.tail) (rep J k++false::R)) := by
  have h1 := enter (o (2*k)++true::L) R
  have h2 := scan k (true::L) (false::false::R)
  rw [rotateF] at h2
  have h3 := finishOdd L (rep J k++false::R) h
  have hh := join0 (join0 h1 h2) h3
  rw [show 3+2*k+3=6+2*k by omega] at hh
  have he : T (2*k+1)++L = false::(o (2*k)++true::L) := by
    unfold T
    rw [o_add]
    simp only [o,List.cons_append,List.nil_append,List.append_assoc]
  rw [he]
  exact hh

theorem evenReturn (k : Nat) (L R : List Bool) (h : L.headD false = false) :
    run0 table (8+2*k) (A (T (2*k+2)++L) (true::R)) =
      some (A (T 3++L.tail) (rep J k++false::R)) := by
  have h1 := enter (o (2*k)++true::true::L) R
  have h2 := scan k (true::true::L) (false::false::R)
  rw [rotateF] at h2
  have h3 := finishEven L (rep J k++false::R) h
  have hh := join0 (join0 h1 h2) h3
  rw [show 3+2*k+5=8+2*k by omega] at hh
  have he : T (2*k+2)++L = false::(o (2*k)++true::true::L) := by
    unfold T
    rw [o_add]
    simp only [o,List.cons_append,List.nil_append,List.append_assoc]
  rw [he]
  exact hh

theorem right2 (L R : List Bool) :
    run0 table 4 (A (false::L) (false::false::true::false::R)) =
      some (A (false::true::false::true::true::L) R) := rfl

theorem right4 (L R : List Bool) :
    run0 table 8 (A (false::L) (false::false::false::false::true::false::R)) =
      some (A (false::(o 6++L)) R) := rfl

theorem rightPair (L R : List Bool) :
    run0 table 10 (A (false::L) (false::(H++H++R))) =
      some (A (false::(o 4++L)) (false::R)) := rfl

theorem pairs (k n : Nat) (L R : List Bool) :
    run0 table (10*k) (A (T n++L) (false::(rep H (2*k)++R))) =
      some (A (T (n+4*k)++L) (false::R)) := by
  induction k generalizing n with
  | zero => simp [rep,run0]
  | succ k ih =>
    have h1 := rightPair (o n++L) (rep H (2*k)++R)
    have h2 := ih (n+4)
    have he : false::(o 4++(o n++L)) = T (n+4)++L := by
      unfold T
      rw [show n+4=4+n by omega,o_add]
      simp only [List.cons_append,List.append_assoc]
    rw [he] at h1
    have hh := join0 h1 h2
    rw [show 10+10*k=10*(k+1) by omega,
      show n+4+4*k=n+4*(k+1) by omega] at hh
    rw [show 2*(k+1)=2*k+1+1 by omega,rep,rep]
    simpa only [T,List.cons_append,List.append_assoc] using hh

-- The five-zero terminal enters the identical F/E sweep with three extra ones.
theorem enter5 (L R : List Bool) :
    run0 table 10 (A (false::L) (false::false::false::false::false::true::R)) =
      some (F (true::true::true::L) (false::false::true::true::R)) := rfl

theorem terminal5 (k : Nat) (L R : List Bool) (h : L.headD false = false) :
    run0 table (17+2*k) (A (T (2*k+1)++L) (false::false::false::false::false::true::R)) =
      some (A (T 3++L.tail) (rep J (k+1)++false::true::true::R)) := by
  have h1 := enter5 (o (2*k+1)++L) R
  have he : true::true::true::(o (2*k+1)++L) =
      o (2*(k+1))++true::true::L := by
    change o 3 ++ (o (2*k+1)++L) = o (2*(k+1))++(o 2++L)
    rw [← List.append_assoc,← o_add,← List.append_assoc,← o_add]
    rw [show 3+(2*k+1)=2*(k+1)+2 by omega]
  rw [he] at h1
  have h2 := scan (k+1) (true::true::L) (false::false::true::true::R)
  rw [rotateF] at h2
  have h3 := finishEven L (rep J (k+1)++false::true::true::R) h
  have hh := join0 (join0 h1 h2) h3
  rw [show 10+2*(k+1)+5=17+2*k by omega] at hh
  exact hh



-- Run-length helpers, separating the local kernels from the stage algebra.
theorem Tgrow (a b : Nat) (L : List Bool) :
    false::(o a++(o b++L)) = T (b+a)++L := by
  unfold T
  rw [show b+a=a+b by omega,o_add]
  simp only [List.cons_append,List.append_assoc]

theorem oddBlank (k : Nat) (R : List Bool) :
    run0 table (6+2*k) (A (T (2*k+1)) (true::R)) =
      some (A (T 2) (rep J k++false::R)) := by
  simpa only [List.append_nil,List.tail_nil] using oddReturn k [] R rfl

theorem evenBlank (k : Nat) (R : List Bool) :
    run0 table (8+2*k) (A (T (2*k+2)) (true::R)) =
      some (A (T 3) (rep J k++false::R)) := by
  simpa only [List.append_nil,List.tail_nil] using evenReturn k [] R rfl

theorem oddTail (k n : Nat) (L R : List Bool) :
    run0 table (6+2*k) (A (T (2*k+1)++T n++L) (true::R)) =
      some (A (T (n+2)++L) (rep J k++false::R)) := by
  have hh := oddReturn k (T n++L) R rfl
  have he : T 2 ++ (T n++L).tail = T (n+2)++L := by
    change false::(o 2++(o n++L)) = _
    exact Tgrow 2 n L
  rw [he] at hh
  simpa only [List.append_assoc] using hh

theorem right2T (n : Nat) (L R : List Bool) :
    run0 table 4 (A (T n++L) (false::false::true::false::R)) =
      some (A (T 1++T (n+2)++L) R) := by
  have hh := right2 (o n++L) R
  change run0 table 4 (A (T n++L) _) =
    some (A (T 1++(false::(o 2++(o n++L)))) R) at hh
  rw [Tgrow] at hh
  simpa only [List.append_assoc] using hh

theorem right4T (n : Nat) (L R : List Bool) :
    run0 table 8 (A (T n++L) (false::false::false::false::true::false::R)) =
      some (A (T (n+6)++L) R) := by
  have hh := right4 (o n++L) R
  rw [Tgrow] at hh
  exact hh

theorem terminalTail (k n m : Nat) (L : List Bool) :
    run0 table (17+2*k) (A (T (2*k+1)++T n++L) (false::U (m+1))) =
      some (A (T (n+3)++L) (rep J (k+1)++false::o (m+2))) := by
  have hh := terminal5 k (T n++L) (o m) rfl
  have he : T 3 ++ (T n++L).tail = T (n+3)++L := by
    change false::(o 3++(o n++L)) = _
    exact Tgrow 3 n L
  rw [he] at hh
  simpa only [List.append_assoc,U,o] using hh

theorem repEnd (P : List Bool) (n : Nat) : rep P (n+1) = rep P n ++ P := by
  rw [rep_snoc]
  rfl

-- Even number of ordinary gaps before the first marker.
theorem evenStage (k b : Nat) (R : List Bool) :
    run0 table (30+14*k)
      (A (T 2) (true::(rep H (2*k)++S++rep H (b+2)++R))) =
    some (A (T 2) (true::(rep H (2*k+3)++S++rep H b++R))) := by
  have h1 := evenBlank 0 (rep H (2*k)++S++rep H (b+2)++R)
  have h2 := pairs k 3 [] (S++rep H (b+2)++R)
  simp only [rep,List.nil_append,List.append_nil,List.append_assoc] at h1 h2
  have h3 := right4T (3+4*k) [] (true::(rep H (b+1)++R))
  have h3' : run0 table 8 (A (T (3+4*k)) (false::(S++rep H (b+2)++R))) =
      some (A (T (2*(2*k+4)+1)) (true::(rep H (b+1)++R))) := by
    rw [show 2*(2*k+4)+1=3+4*k+6 by omega,show b+2=(b+1)+1 by omega,rep]
    simpa only [H,S,List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using h3
  have h4 := oddBlank (2*k+4) (rep H (b+1)++R)
  rw [show 2*k+4=(2*k+3)+1 by omega,marker] at h4
  simp only [List.append_assoc] at h3' h4
  have hh := join0 (join0 (join0 h1 h2) h3') h4
  rw [show 8+2*0+10*k+8+(6+2*(2*k+3+1))=30+14*k by omega] at hh
  rw [show rep H (b+2)=H++(H++rep H b) from rfl]
  simpa only [List.append_assoc] using hh

-- Odd number of gaps: first marker and middle strip are consumed,
-- leaving two independent unary runs and a zero before the next marker.
theorem oddPrefix (k j : Nat) (R : List Bool) :
    run0 table (22+10*k+10*j)
      (A (T 2) (true::(rep H (2*k+1)++S++rep H (2*j+1)++R))) =
    some (A (T (5+4*j)++T (5+4*k)) (false::R)) := by
  have h1 := evenBlank 0 (rep H (2*k+1)++S++rep H (2*j+1)++R)
  have h2 := pairs k 3 [] (H++S++rep H (2*j+1)++R)
  rw [repEnd H (2*k)] at h1
  simp only [rep,List.nil_append,List.append_nil,List.append_assoc] at h1 h2
  have h3 := right2T (3+4*k) [] (false::false::true::(rep H (2*j+1)++R))
  have h3' : run0 table 4
      (A (T (3+4*k)) (false::(H++S++rep H (2*j+1)++R))) =
      some (A (T 1++T (5+4*k)) (false::false::true::(rep H (2*j+1)++R))) := by
    simpa only [H,S,List.append_nil,List.append_assoc,List.cons_append,List.nil_append,
      show 3+4*k+2=5+4*k by omega] using h3
  have h4 := right2T 1 (T (5+4*k)) (true::(rep H (2*j)++R))
  have h4' : run0 table 4
      (A (T 1++T (5+4*k)) (false::false::true::(rep H (2*j+1)++R))) =
      some (A (T 1++T 3++T (5+4*k)) (true::(rep H (2*j)++R))) := by
    rw [show rep H (2*j+1)=H++rep H (2*j) from rfl]
    simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using h4
  have h5 := oddTail 0 3 (T (5+4*k)) (rep H (2*j)++R)
  have h6 := pairs j 5 (T (5+4*k)) R
  simp only [rep,List.nil_append,List.append_assoc] at h3' h4' h5 h6
  have hh := join0 (join0 (join0 (join0 (join0 h1 h2) h3') h4') h5) h6
  rw [show 8+2*0+10*k+4+4+(6+2*0)+10*j=22+10*k+10*j by omega] at hh
  rw [repEnd H (2*k),show rep H (2*j+1)=H++rep H (2*j) from rfl]
  simpa only [List.append_assoc] using hh

-- Complete odd stage when at least two ordinary gaps follow marker two.
theorem oddStageMore (k j c : Nat) (R : List Bool) :
    run0 table (58+14*k+14*j)
      (A (T 2) (true::(rep H (2*k+1)++S++rep H (2*j+1)++S++rep H (c+2)++R))) =
    some (A (T 2) (true::(rep H (2*k+2)++S++rep H (2*j+3)++S++rep H c++R))) := by
  have h1 := oddPrefix k j (S++rep H (c+2)++R)
  have h2 := right4T (5+4*j) (T (5+4*k)) (true::(rep H (c+1)++R))
  have h2' : run0 table 8
      (A (T (5+4*j)++T (5+4*k)) (false::(S++rep H (c+2)++R))) =
      some (A (T (2*(2*j+5)+1)++T (5+4*k)) (true::(rep H (c+1)++R))) := by
    rw [show 2*(2*j+5)+1=5+4*j+6 by omega,show c+2=(c+1)+1 by omega,rep]
    simpa only [H,S,List.append_assoc,List.cons_append,List.nil_append] using h2
  have h3 := oddTail (2*j+5) (5+4*k) [] (rep H (c+1)++R)
  rw [show 2*j+5=(2*j+4)+1 by omega,marker] at h3
  have h4 := oddBlank (2*k+3) (rep H (2*j+4)++S++rep H c++R)
  have h4' : run0 table (6+2*(2*k+3))
      (A (T (5+4*k+2)) (true::(rep H (2*j+4)++S++rep H c++R))) =
      some (A (T 2) (true::(rep H (2*k+2)++S++rep H (2*j+3)++S++rep H c++R))) := by
    rw [show 5+4*k+2=2*(2*k+3)+1 by omega]
    have hm := marker (2*k+2) (2*j+3) (S++rep H c++R)
    simp only [List.append_assoc] at hm
    rw [show 2*j+4=(2*j+3)+1 by omega] at h4
    rw [show 2*k+3=(2*k+2)+1 by omega] at h4
    simp only [List.append_assoc] at h4
    rw [hm] at h4
    simpa only [List.append_assoc] using h4
  simp only [List.append_nil,List.append_assoc] at h1 h2' h3 h4'
  have hh := join0 (join0 (join0 h1 h2') h3) h4'
  rw [show 22+10*k+10*j+8+(6+2*(2*j+4+1))+(6+2*(2*k+3))=58+14*k+14*j by omega] at hh
  simpa only [List.append_assoc] using hh


-- The last ordinary gap after the second marker consumes that marker.
theorem oddStageLast (k j m : Nat) :
    run0 table (58+14*k+14*j)
      (A (T 2) (true::(rep H (2*k+1)++S++rep H (2*j+1)++S++H++V m))) =
    some (A (T 2) (true::(rep H (2*k+2)++S++rep H (2*j+3)++U m))) := by
  have h1 := oddPrefix k j (S++H++V m)
  have h2 := right4T (5+4*j) (T (5+4*k)) (true::V m)
  have h2' : run0 table 8
      (A (T (5+4*j)++T (5+4*k)) (false::(S++H++V m))) =
      some (A (T (2*(2*j+5)+1)++T (5+4*k)) (true::V m)) := by
    rw [show 2*(2*j+5)+1=5+4*j+6 by omega]
    exact h2
  have h3 := oddTail (2*j+5) (5+4*k) [] (V m)
  rw [show 2*j+5=(2*j+4)+1 by omega,markerLast] at h3
  have h4 := oddBlank (2*k+3) (rep H (2*j+4)++U m)
  rw [show 2*j+4=(2*j+3)+1 by omega,show 2*k+3=(2*k+2)+1 by omega,marker] at h4
  simp only [List.append_nil,List.append_assoc] at h1 h2' h3 h4
  have h4' : run0 table (6+2*(2*k+3))
      (A (T (5+4*k+2)) (true::(rep H (2*j+4)++U m))) =
      some (A (T 2) (true::(rep H (2*k+2)++S++rep H (2*j+3)++U m))) := by
    rw [show 5+4*k+2=2*(2*k+2+1)+1 by omega]
    simpa only [List.append_assoc] using h4
  have hh := join0 (join0 (join0 h1 h2') h3) h4'
  rw [show 22+10*k+10*j+8+(6+2*(2*j+4+1))+(6+2*(2*k+3))=58+14*k+14*j by omega] at hh
  simpa only [List.append_assoc] using hh

-- Terminal stage recreates both markers and grows the far unary run.
theorem oddStageTerminal (k j m : Nat) :
    run0 table (65+14*k+14*j)
      (A (T 2) (true::(rep H (2*k+1)++S++rep H (2*j+1)++U (m+1)))) =
    some (A (T 2) (true::(S++rep H (2*k+1)++S++rep H (2*j+1)++V (m+2)))) := by
  have h1 := oddPrefix k j (U (m+1))
  have h2 := terminalTail (2*j+2) (5+4*k) m []
  have h2' : run0 table (17+2*(2*j+2))
      (A (T (5+4*j)++T (5+4*k)) (false::U (m+1))) =
      some (A (T (8+4*k)) (true::(rep H (2*j+2)++V (m+2)))) := by
    rw [markerV] at h2
    simpa only [List.append_nil,show 2*(2*j+2)+1=5+4*j by omega,
      show 5+4*k+3=8+4*k by omega] using h2
  have h3 := evenBlank (2*k+3) (rep H (2*j+2)++V (m+2))
  rw [show 2*k+3=(2*k+2)+1 by omega,show 2*j+2=(2*j+1)+1 by omega,marker] at h3
  have h3' : run0 table (8+2*(2*k+3))
      (A (T (8+4*k)) (true::(rep H (2*j+2)++V (m+2)))) =
      some (A (T 3) (true::(rep H (2*k+2)++S++rep H (2*j+1)++V (m+2)))) := by
    rw [show 8+4*k=2*(2*k+2+1)+2 by omega]
    exact h3
  have h4 := oddBlank 1 (rep H (2*k+2)++S++rep H (2*j+1)++V (m+2))
  have hm := marker 0 (2*k+1) (S++rep H (2*j+1)++V (m+2))
  simp only [List.append_assoc] at h4 hm
  rw [hm] at h4
  simp only [rep,List.nil_append,List.append_assoc] at h1 h2' h3' h4
  have hh := join0 (join0 (join0 h1 h2') h3') h4
  rw [show 22+10*k+10*j+(17+2*(2*j+2))+(8+2*(2*k+3))+(6+2*1)=65+14*k+14*j by omega] at hh
  simp only [rep,List.append_assoc]
  exact hh


inductive Phase where
  | i (x y z m : Nat)
  | ii (x y z m : Nat)
  | iii (x y m : Nat)
  | iv (x y m : Nat)

def cfg : Phase → Z0
  | .i x y z m => A (T 2) (true::(rep H (4*x)++S++rep H (4*y+3)++S++rep H (2*z+1)++V (m+1)))
  | .ii x y z m => A (T 2) (true::(rep H (4*x+3)++S++rep H (4*y+1)++S++rep H (2*z+1)++V (m+1)))
  | .iii x y m => A (T 2) (true::(rep H (4*x)++S++rep H (4*y+3)++U (m+1)))
  | .iv x y m => A (T 2) (true::(rep H (4*x+3)++S++rep H (4*y+1)++U (m+1)))

def next : Phase → Phase
  | .i x y z m => .ii x y z m
  | .ii x y 0 m => .iii (x+1) y m
  | .ii x y (z+1) m => .i (x+1) y z m
  | .iii x y m => .iv x y m
  | .iv x y m => .i 0 x (2*y) (m+1)

def cost : Phase → Nat
  | .i x _ _ _ | .iii x _ _ => 30+28*x
  | .ii x y _ _ => 72+28*x+28*y
  | .iv x y _ => 79+28*x+28*y

theorem cost_pos (p : Phase) : 0 < cost p := by
  cases p <;> simp only [cost] <;> omega

theorem phaseStep (p : Phase) : run0 table (cost p) (cfg p) = some (cfg (next p)) := by
  cases p with
  | i x y z m =>
    have h := evenStage (2*x) (4*y+1) (S++rep H (2*z+1)++V (m+1))
    simp only [cfg,cost,next]
    rw [show 4*x=2*(2*x) by omega,show 4*y+3=4*y+1+2 by omega,
      show 30+28*x=30+14*(2*x) by omega]
    simpa only [List.append_assoc,show 2*(2*x)+3=4*x+3 by omega] using h
  | ii x y z m =>
    cases z with
    | zero =>
      have h := oddStageLast (2*x+1) (2*y) (m+1)
      simp only [cfg,cost,next]
      rw [show 4*x+3=2*(2*x+1)+1 by omega,show 4*y+1=2*(2*y)+1 by omega,
        show 72+28*x+28*y=58+14*(2*x+1)+14*(2*y) by omega,
        show 4*(x+1)=2*(2*x+1)+2 by omega,show 4*y+3=2*(2*y)+3 by omega]
      simpa only [List.append_assoc,rep,List.nil_append] using h
    | succ z =>
      have h := oddStageMore (2*x+1) (2*y) (2*z+1) (V (m+1))
      simp only [cfg,cost,next]
      rw [show 4*x+3=2*(2*x+1)+1 by omega,show 4*y+1=2*(2*y)+1 by omega,
        show 72+28*x+28*y=58+14*(2*x+1)+14*(2*y) by omega,
        show 4*(x+1)=2*(2*x+1)+2 by omega,show 4*y+3=2*(2*y)+3 by omega,
        show 2*(z+1)+1=2*z+1+2 by omega]
      simpa only [List.append_assoc] using h
  | iii x y m =>
    have h := evenStage (2*x) (4*y+1) (U (m+1))
    simp only [cfg,cost,next]
    rw [show 4*x=2*(2*x) by omega,show 4*y+3=4*y+1+2 by omega,
      show 30+28*x=30+14*(2*x) by omega]
    simpa only [List.append_assoc,show 2*(2*x)+3=4*x+3 by omega] using h
  | iv x y m =>
    have h := oddStageTerminal (2*x+1) (2*y) m
    simp only [cfg,cost,next]
    rw [show 4*x+3=2*(2*x+1)+1 by omega,show 4*y+1=2*(2*y)+1 by omega,
      show 79+28*x+28*y=65+14*(2*x+1)+14*(2*y) by omega,
      show 2*(2*y)+1=4*y+1 by omega]
    rw [show 4*y=2*(2*y) by omega]
    simpa only [List.append_assoc,rep,List.nil_append,Nat.mul_zero] using h

def phaseAt : Nat → Phase
  | 0 => .i 0 0 3 1
  | n+1 => next (phaseAt n)

def family (n : Nat) : Z0 := cfg (phaseAt n)
def ticks (n : Nat) : Nat := cost (phaseAt n)

theorem familyStep (n : Nat) :
    run0 table (ticks n) (family n) = some (family (n+1)) :=
  phaseStep (phaseAt n)

theorem seed : run0 table 506 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 506 ticks seed (by intro n; exact cost_pos (phaseAt n)) familyStep m hm

#print axioms phaseStep
#print axioms familyStep
#print axioms never
end BB6.Agent32Raw30OneREOneRDR59
