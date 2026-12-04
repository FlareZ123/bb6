import Raw55OLF874Macro

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55RE1LB314
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none
def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩
def P : List Bool := [true,false,false]
def Q : List Bool := [true,false,true]
def one : List Bool := [true]
def zero : List Bool := [false]
def ones (k : Nat) := rep one k
def zeros (k : Nat) := rep zero k

theorem right_step (L R : List Bool) :
    run0 table 3 (B (false::L) (P++R)) = some (B (false::Q++L) R) := by rfl
theorem right_sweep (n : Nat) (L R : List Bool) :
    run0 table (3*n) (B (false::L) (rep P n++R)) =
      some (B (false::rep Q n++L) R) := by
  exact sweepR table 1 [false] [] P Q 3 right_step n L R
theorem left_step (L R : List Bool) :
    run0 table 5 (B (true::Q++L) R) = some (B (true::L) (P++R)) := by rfl
theorem left_sweep (n : Nat) (L R : List Bool) :
    run0 table (5*n) (B (true::rep Q n++L) R) =
      some (B (true::L) (rep P n++R)) := by
  exact sweepL table 1 [true] [] Q P 5 left_step n L R

theorem right_entry (n : Nat) (R : List Bool) :
    run0 table (3*(n+1)) (B [] (rep P (n+1)++R)) =
      some (B (false::rep Q (n+1)) R) := by
  have a : run0 table 3 (B [] (P++(rep P n++R))) =
    some (B (false::Q) (rep P n++R)) := by rfl
  have b := right_sweep n Q R
  have h := join0 a b
  rw [show 3*(n+1)=3+3*n by omega]
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,rep_snoc Q n] using h

theorem left_exit (n : Nat) (R : List Bool) :
    run0 table (5*n+3) (B (true::rep Q n) R) =
      some (B [] (rep P (n+1)++R)) := by
  have a := left_sweep n [] R
  have b : run0 table 3 (B [true] (rep P n++R)) =
    some (B [] (P++rep P n++R)) := by rfl
  have h := join0 a b
  simpa only [List.append_nil,rep,List.append_assoc] using h

theorem E_sweep (k : Nat) (L R : List Bool) :
    run0 table k (E (true::L) (ones k++R)) =
      some (E (true::ones k++L) R) := by
  simpa only [E,ones,Nat.one_mul,List.nil_append,List.cons_append] using
    (sweepR table 4 [true] [] one one 1 (by intro L R; rfl) k L R)
theorem F_sweep (k : Nat) (L R : List Bool) :
    run0 table k (F (ones k++L) R) =
      some (F L (zeros k++R)) := by
  simpa only [F,ones,zeros,Nat.one_mul,List.nil_append] using
    (sweepL table 5 [] [] one zero 1 (by intro L R; rfl) k L R)

theorem turn_to_E (L R : List Bool) :
    run0 table 5 (B (false::true::false::true::L) (false::false::R)) =
      some (E (true::false::true::false::true::L) (true::R)) := by rfl

theorem carry_turn (k : Nat) (L W : List Bool) :
    run0 table (2*k+8)
      (E (true::false::true::L) (true::ones k++false::W)) =
      some (B (true::L) (true::zeros (k+2)++[true]++W)) := by
  have a := E_sweep (k+1) (false::true::L) (false::W)
  have b : run0 table 2 (E (true::ones (k+1)++false::true::L) (false::W)) =
    some (B (true::ones (k+1)++false::true::L) (true::W)) := by rfl
  have c : run0 table 1 (B (true::ones (k+1)++false::true::L) (true::W)) =
    some (F (ones (k+1)++false::true::L) (false::true::W)) := by rfl
  have d := F_sweep (k+1) (false::true::L) (false::true::W)
  have e : run0 table 3 (F (false::true::L) (zeros (k+1)++false::true::W)) =
    some (B (true::L) (true::zeros (k+2)++[true]++W)) := by
    have hz : zeros (k+2) = zeros (k+1) ++ [false] := by
      unfold zeros zero
      rw [rep_snoc]; rfl
    rw [hz]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    rfl
  have h := join0 (join0 (join0 (join0 a b) c) d) e
  rw [show (k+1)+2+1+(k+1)+3=2*k+8 by omega] at h
  simpa only [ones,one,rep,List.append_assoc,List.cons_append,List.nil_append] using h

theorem middle4 (L R : List Bool) :
    run0 table 4 (B (Q++L) R) = some (B (true::L) ([true,false]++R)) := by rfl

theorem phase1 (n k : Nat) (W : List Bool) :
    run0 table (8*n+2*k+23)
      (B [] (rep P (n+1)++[false,false]++ones k++[false]++W)) =
    some (B [] (rep P (n+1)++Q++zeros (k+2)++[true]++W)) := by
  have a := right_entry n ([false,false]++ones k++[false]++W)
  have b := turn_to_E (rep Q n) (ones k++[false]++W)
  have c := carry_turn k (false::true::rep Q n) W
  have d := middle4 (rep Q n) (true::zeros (k+2)++[true]++W)
  have e := left_exit n (Q++zeros (k+2)++[true]++W)
  have h := join0 a (by simpa only [rep,Q,List.append_assoc,List.cons_append,List.nil_append] using b)
  have h := join0 h (by simpa only [Q,List.append_assoc,List.cons_append,List.nil_append] using c)
  have h := join0 h (by simpa only [Q,List.append_assoc,List.cons_append,List.nil_append] using d)
  have h := join0 h (by simpa only [Q,List.append_assoc,List.cons_append,List.nil_append] using e)
  rw [show 3*(n+1)+5+(2*k+8)+4+(5*n+3)=8*n+2*k+23 by omega] at h
  simpa only [Q,List.append_assoc,List.cons_append,List.nil_append] using h

theorem last_right3 (L R : List Bool) :
    run0 table 3 (B (false::L) (Q++R)) =
      some (B (true::Q++L) R) := by rfl

theorem phase2 (n : Nat) (R : List Bool) :
    run0 table (8*n+19) (B [] (rep P (n+1)++Q++R)) =
      some (B [] (rep P (n+3)++R)) := by
  have a := right_entry n (Q++R)
  have b := last_right3 (rep Q (n+1)) R
  have c := left_exit (n+2) R
  have h := join0 (join0 a b) c
  rw [show 3*(n+1)+3+(5*(n+2)+3)=8*n+19 by omega] at h
  simpa only [List.append_assoc] using h

theorem epoch (n k : Nat) (W : List Bool) :
    run0 table (16*n+2*k+42)
      (B [] (rep P (n+1)++[false,false]++ones k++[false]++W)) =
    some (B [] (rep P (n+3)++[false,false]++zeros k++[true]++W)) := by
  have a := phase1 n k W
  have b := phase2 n (zeros (k+2)++[true]++W)
  have h := join0 a (by simpa only [List.append_assoc] using b)
  rw [show 8*n+2*k+23+(8*n+19)=16*n+2*k+42 by omega] at h
  simpa only [zeros,zero,show k+2=k+1+1 by omega,rep,List.append_assoc,List.cons_append,List.nil_append] using h

theorem split_ones (W : List Bool) :
    ∃ k T, W++[false] = ones k++[false]++T := by
  induction W with
  | nil => exact ⟨0,[],rfl⟩
  | cons a W ih =>
    cases a with
    | false => exact ⟨0,W++[false],rfl⟩
    | true =>
      obtain ⟨k,T,h⟩ := ih
      refine ⟨k+1,T,?_⟩
      change true::(W++[false]) = true::(ones k++[false]++T)
      rw [h]

theorem entry0 :
    run0 table 91 ⟨0,[],[]⟩ =
      some (B [] (rep P 5++[false,false,true])) := by rfl

def Section (z : Z) : Prop :=
  ∃ n W, z.q = 1 ∧ z.l = [] ∧ z.r = rep P (n+1)++[false,false]++W

theorem entry_live (m : Machine) (hm : compatible table m) :
    ∃ z, run m 91 blank = some (embed z) ∧ Section z := by
  have h : (zrun table 91 start).map project =
      some (B [] (rep P 5++[false,false,true])) := by
    rw [run_project]
    exact entry0
  cases hz : zrun table 91 start with
  | none => simp [hz] at h
  | some z =>
    have he : project z = B [] (rep P 5++[false,false,true]) := by simpa [hz] using h
    have hrun := zrun_sound table m hm 91 start z hz
    rw [start_embed] at hrun
    exact ⟨z,hrun,4,[true],congrArg Z0.q he,congrArg Z0.l he,congrArg Z0.r he⟩

theorem section_progress (m : Machine) (hm : compatible table m)
    (z : Z) (hs : Section z) :
    ∃ t z', 0 < t ∧ run m t (embed z) = some (embed z') ∧ Section z' := by
  obtain ⟨n,W,hq,hl,hr⟩ := hs
  obtain ⟨k,T,hW⟩ := split_ones W
  let zp := BB6.Agent9Raw55OLF874Macro.padded z 0 1
  have hp : project zp = B [] (rep P (n+1)++[false,false]++ones k++[false]++T) := by
    change (⟨z.q,z.l++List.replicate 0 false,z.r++List.replicate 1 false⟩ : Z0) = _
    rw [hq,hl,hr]
    simp only [List.replicate_succ,List.replicate_zero,List.append_nil,List.append_assoc]
    rw [hW, List.append_assoc (ones k) [false] T]
    rfl
  have h : (zrun table (16*n+2*k+42) zp).map project =
      some (B [] (rep P (n+3)++[false,false]++zeros k++[true]++T)) := by
    rw [run_project,hp]
    exact epoch n k T
  cases hz : zrun table (16*n+2*k+42) zp with
  | none => simp [hz] at h
  | some z' =>
    have he : project z' = B [] (rep P (n+3)++[false,false]++zeros k++[true]++T) := by
      simpa [hz] using h
    have hrun := zrun_sound table m hm (16*n+2*k+42) zp z' hz
    rw [show embed zp = embed z from BB6.Agent9Raw55OLF874Macro.embed_padded z 0 1] at hrun
    refine ⟨16*n+2*k+42,z',by omega,hrun,n+2,zeros k++[true]++T,congrArg Z0.q he,congrArg Z0.l he,?_⟩
    simpa only [project, B, show n+2+1 = n+3 by omega, List.append_assoc] using congrArg Z0.r he

/-- All completions of the missing A1 transition are nonhalting. -/
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have live : ∀ n : Nat, ∃ t z, n ≤ t ∧ run m t blank = some (embed z) ∧ Section z := by
    intro n
    induction n with
    | zero =>
      obtain ⟨z,h,hs⟩ := entry_live m hm
      exact ⟨91,z,by decide,h,hs⟩
    | succ n ih =>
      obtain ⟨t,z,ht,hr,hs⟩ := ih
      obtain ⟨u,z',hu,hru,hs'⟩ := section_progress m hm z hs
      refine ⟨t+u,z',by omega,?_,hs'⟩
      rw [run_append,hr]
      exact hru
  intro n
  obtain ⟨t,z,ht,hr,hs⟩ := live n
  rw [show t=n+(t-n) by omega,run_append] at hr
  cases he : run m n blank with
  | none => simp [he] at hr
  | some _ => rfl

#print axioms epoch
#print axioms never
end BB6.Agent9Raw55RE1LB314
