import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E0Nine
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

inductive Tri where | z | f | o
inductive Pair where | z | o | f

def tri : Tri → List Bool | .z => [false,false,false] | .f => [true,true,true] | .o => [false,false,true]
def pair : Pair → List Bool | .z => [false,false] | .o => [false,true] | .f => [true,true]
def enc : List (Tri × Pair) → List Bool
  | [] => [true]
  | (t,p)::xs => tri t ++ pair p ++ enc xs
abbrev U (n : Nat) := List.replicate n true
abbrev Z (n : Nat) := List.replicate n false

theorem zcat (a b : Nat) : Z a ++ Z b = Z (a+b) := List.replicate_append_replicate

def home (R : List Bool) : Z0 := ⟨0,[false,true,true,false],R⟩
def scan (n : Nat) (xs : List (Tri × Pair)) : Z0 := ⟨0,false::(U (2+5*n)++[false]),enc xs⟩

theorem enc_pad (n : Nat) (xs : List (Tri × Pair)) :
    enc (List.replicate n (.z,.z)++xs) = Z (5*n)++enc xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,enc,ih,tri,pair]
    rw [show 5*(n+1)=5+5*n by omega,← zcat 5 (5*n),List.append_assoc]
    rfl

theorem cleanStep (L R : List Bool) : run0 table 3 ⟨0,true::true::L,R⟩ = some ⟨0,true::L,false::R⟩ := by rfl

theorem clean (n : Nat) (R : List Bool) : run0 table (3*n) ⟨0,true::(U n++[false]),R⟩ = some ⟨0,[true,false],Z n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (cleanStep (U n++[false]) R) (ih (false::R))
    have he : Z n ++ false::R = Z (n+1)++R := by
      simp only [← List.replicate_append_replicate,List.append_assoc]; rfl
    rw [he] at h
    simpa only [List.replicate_succ,List.cons_append,show 3*(n+1)=3+3*n by omega] using h

theorem finishTail (R : List Bool) : run0 table 4 ⟨0,[true,false],false::false::R⟩ = some (home R) := by rfl

theorem finish (n j : Nat) (R : List Bool) :
    run0 table (3*(2+5*n+j)+4) ⟨0,true::(U (2+5*n+j)++[false]),R⟩ =
      some (home (Z (5*n+j)++R)) := by
  have h := clean (2+5*n+j) R
  have he : Z (2+5*n+j)++R = false::false::(Z (5*n+j)++R) := by
    rw [show 2+5*n+j=2+(5*n+j) by omega]
    simp only [← List.replicate_append_replicate,List.append_assoc]; rfl
  rw [he] at h
  exact join0 h (finishTail _)

theorem fill (L R : List Bool) :
    run0 table 6 ⟨0,false::L,[false,false,false]++R⟩ = some ⟨0,true::L,[true,true,true]++R⟩ := by rfl

theorem erase (L R : List Bool) :
    run0 table 6 ⟨0,false::L,[true,true,true]++R⟩ = some ⟨0,true::L,[false,false,true]++R⟩ := by rfl

theorem carry (L R : List Bool) :
    run0 table 7 ⟨0,false::L,[false,false,true,false,false]++R⟩ =
      some ⟨0,false::(U 5++L),R⟩ := by rfl

theorem pairOne (L R : List Bool) :
    run0 table 7 ⟨0,false::L,[false,false,true,false,true]++R⟩ =
      some ⟨0,true::(U 5++L),R⟩ := by rfl

theorem pairTwo (L R : List Bool) :
    run0 table 7 ⟨0,false::L,[false,false,true,true,true]++R⟩ =
      some ⟨0,true::(U 3++L),[false,true]++R⟩ := by rfl

theorem grow (L : List Bool) :
    run0 table 9 ⟨0,false::L,[true]⟩ = some ⟨0,true::(U 3++L),U 3⟩ := by rfl

theorem ucat (a b : Nat) : U a ++ U b = U (a+b) := List.replicate_append_replicate

theorem resume (xs : List (Tri × Pair)) (n : Nat) :
    ∃ t ys, 0<t ∧ run0 table t (scan n xs) = some (home (enc ys)) := by
  induction xs generalizing n with
  | nil =>
    have h := grow (U (2+5*n)++[false])
    rw [← List.append_assoc (U 3),ucat,show 3+(2+5*n)=2+5*n+3 by omega] at h
    have hr := join0 h (finish n 3 (U 3))
    have he : Z (5*n+3)++U 3 = enc (List.replicate n (.z,.z)++[(.z,.f)]) := by
      rw [enc_pad,← zcat (5*n) 3,List.append_assoc]
      rfl
    rw [he] at hr
    exact ⟨9+(3*(2+5*n+3)+4),_,by omega,hr⟩
  | cons tp xs ih =>
    obtain ⟨t,p⟩ := tp
    cases t with
    | z =>
      have h := fill (U (2+5*n)++[false]) (pair p++enc xs)
      have hr := join0 h (finish n 0 (tri .f++pair p++enc xs))
      refine ⟨6+(3*(2+5*n+0)+4),List.replicate n (.z,.z)++(.f,p)::xs,by omega,?_⟩
      rw [enc_pad]
      simpa only [scan,enc,tri,List.append_assoc,Nat.add_zero] using hr
    | f =>
      have h := erase (U (2+5*n)++[false]) (pair p++enc xs)
      have hr := join0 h (finish n 0 (tri .o++pair p++enc xs))
      refine ⟨6+(3*(2+5*n+0)+4),List.replicate n (.z,.z)++(.o,p)::xs,by omega,?_⟩
      rw [enc_pad]
      simpa only [scan,enc,tri,List.append_assoc,Nat.add_zero] using hr
    | o =>
      cases p with
      | z =>
        have h := carry (U (2+5*n)++[false]) (enc xs)
        rw [← List.append_assoc (U 5),ucat,show 5+(2+5*n)=2+5*(n+1) by omega] at h
        obtain ⟨t,ys,ht,hr⟩ := ih (n+1)
        exact ⟨7+t,ys,by omega,join0 h hr⟩
      | o =>
        have h := pairOne (U (2+5*n)++[false]) (enc xs)
        rw [← List.append_assoc (U 5),ucat,show 5+(2+5*n)=2+5*n+5 by omega] at h
        have hr := join0 h (finish n 5 (enc xs))
        refine ⟨7+(3*(2+5*n+5)+4),List.replicate (n+1) (.z,.z)++xs,by omega,?_⟩
        rw [enc_pad,show 5*(n+1)=5*n+5 by omega]
        exact hr
      | f =>
        have h := pairTwo (U (2+5*n)++[false]) (enc xs)
        rw [← List.append_assoc (U 3),ucat,show 3+(2+5*n)=2+5*n+3 by omega] at h
        have hr := join0 h (finish n 3 (pair .o++enc xs))
        refine ⟨7+(3*(2+5*n+3)+4),List.replicate n (.z,.z)++(.z,.o)::xs,by omega,?_⟩
        rw [enc_pad]
        have he : Z (5*n+3)++(pair .o++enc xs) = Z (5*n)++enc ((.z,.o)::xs) := by
          rw [← zcat (5*n) 3,List.append_assoc]; rfl
        rw [he] at hr
        exact hr

theorem entry : run0 table 24 ⟨0,[],[]⟩ = some (home (enc [])) := by rfl

theorem arbitrary (k : Nat) : ∃ t xs, k≤t ∧ run0 table t ⟨0,[],[]⟩ = some (home (enc xs)) := by
  induction k with
  | zero => exact ⟨24,[],by omega,entry⟩
  | succ k ih =>
    obtain ⟨t,xs,ht,hr⟩ := ih
    obtain ⟨d,ys,hd,hs⟩ := resume xs 0
    exact ⟨t+d,ys,by omega,join0 hr hs⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,xs,ht,hr⟩ := arbitrary n
  have hp : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (home (enc xs)) :=
    (run_project table t start).trans hr
  cases hz : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [hz] at hp
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start z hz
    rw [start_embed,show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some _ => rfl
#print axioms never
end BB6.Agent19Raw40.E0Nine
