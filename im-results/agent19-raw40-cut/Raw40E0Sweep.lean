import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E0Sweep
open BB6Coverage BB6Coverage.Agent31Pump

inductive V where | a | b | c

def table (v : V) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨match v with | .a => false | _ => true,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,1⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,match v with | .c => true | _ => false,match v with | .c => 3 | _ => 1⟩)
  | _,_ => none

def trCost : V → Nat | .c => 5 | _ => 7
def threeCost : V → Nat | .c => 7 | _ => 9
def endCost : V → Nat | .c => 6 | _ => 8
def entryCost : V → Nat | .c => 12 | _ => 14
abbrev U (n : Nat) := List.replicate n true

theorem repU (a n : Nat) : rep (U a) n = U (a*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,Nat.mul_succ, Nat.add_comm (a*n) a, List.replicate_append_replicate]

theorem transfer (v : V) (L R : List Bool) :
    run0 (table v) (trCost v) ⟨0,[false]++L,[true]++U 3++R⟩ =
      some ⟨0,[false]++U 3++L,[true]++R⟩ := by cases v <;> rfl

theorem moveRight (v : V) (n : Nat) (L R : List Bool) :
    run0 (table v) (trCost v*n) ⟨0,[false]++L,[true]++U (3*n)++R⟩ =
      some ⟨0,[false]++U (3*n)++L,[true]++R⟩ := by
  have h := sweepR (table v) 0 [false] [true] (U 3) (U 3) (trCost v) (transfer v) n L R
  simpa only [repU] using h

theorem leftPair (v : V) (L R : List Bool) :
    run0 (table v) 2 ⟨0,U 2++L,R⟩ = some ⟨0,L,U 2++R⟩ := by cases v <;> rfl

theorem moveLeft (v : V) (n : Nat) (L R : List Bool) :
    run0 (table v) (2*n) ⟨0,U (2*n)++L,R⟩ = some ⟨0,L,U (2*n)++R⟩ := by
  have h := sweepL (table v) 0 [] [] (U 2) (U 2) 2 (leftPair v) n L R
  simpa only [repU,List.nil_append] using h

theorem startOne (v : V) (L : List Bool) :
    run0 (table v) 6 ⟨0,false::L,[true]⟩ = some ⟨0,true::L,U 3⟩ := by cases v <;> rfl

theorem startThree (v : V) (L : List Bool) :
    run0 (table v) (threeCost v) ⟨0,false::L,U 3⟩ = some ⟨0,U 2++L,U 3⟩ := by cases v <;> rfl

theorem finishOne (v : V) (z : Bool) (R : List Bool) :
    run0 (table v) (endCost v) ⟨0,[true]++(if z then [false] else []),U 5++R⟩ =
      some ⟨0,[false,true,true,false],U 3++R⟩ := by cases v <;> cases z <;> rfl

theorem ucat (a b : Nat) : U a ++ U b = U (a+b) := List.replicate_append_replicate

def C (r : Nat) : Z0 := ⟨0,[false,true,true,false],U r⟩
def D (r : Nat) : Z0 := ⟨0,[false],U r⟩

theorem firstPhase (v : V) (k : Nat) :
    ∃ t, 0<t ∧ run0 (table v) t (C (6*k+1)) = some (C (6*k+3)) := by
  have h := moveRight v (2*k) (U 2++[false]) []
  have h' : run0 (table v) (trCost v*(2*k)) (C (6*k+1)) = some ⟨0,false::(U (2+6*k)++[false]),[true]⟩ := by
    rw [List.append_nil,List.append_assoc [false],← List.append_assoc (U (3*(2*k))) (U 2) [false],ucat] at h
    change run0 (table v) _ ⟨0,[false,true,true,false],U 1++U (3*(2*k))⟩ = some ⟨0,false::(U (3*(2*k)+2)++[false]),[true]⟩ at h
    rw [ucat,show 1+3*(2*k)=6*k+1 by omega,show 3*(2*k)+2=2+6*k by omega] at h
    exact h
  have h1 := startOne v (U (2+6*k)++[false])
  have h2 := moveLeft v (1+3*k) [true,false] (U 3)
  have h2' : run0 (table v) (2*(1+3*k)) ⟨0,true::(U (2+6*k)++[false]),U 3⟩ = some ⟨0,[true,false],U (5+6*k)⟩ := by
    change run0 (table v) _ ⟨0,U (2*(1+3*k))++(U 1++[false]),U 3⟩ = some ⟨0,[true,false],U (2*(1+3*k))++U 3⟩ at h2
    rw [← List.append_assoc,ucat,ucat,show 2*(1+3*k)+1=1+(2+6*k) by omega,show 2*(1+3*k)+3=5+6*k by omega,← ucat 1 (2+6*k)] at h2
    exact h2
  have h3 := finishOne v true (U (6*k))
  rw [ucat,ucat,show 3+6*k=6*k+3 by omega] at h3
  exact ⟨trCost v*(2*k)+6+2*(1+3*k)+endCost v,by omega,join0 (join0 (join0 h' h1) h2') h3⟩

theorem secondPhase (v : V) (k : Nat) :
    ∃ t, 0<t ∧ run0 (table v) t (C (6*k+3)) = some (D (6*k+7)) := by
  have h := moveRight v (2*k) (U 2++[false]) (U 2)
  have h' : run0 (table v) (trCost v*(2*k)) (C (6*k+3)) = some ⟨0,false::(U (2+6*k)++[false]),U 3⟩ := by
    change run0 (table v) _ ⟨0,[false,true,true,false],(U 1++U (3*(2*k)))++U 2⟩ = some ⟨0,([false]++U (3*(2*k)))++(U 2++[false]),U 3⟩ at h
    rw [ucat,ucat,List.append_assoc [false],← List.append_assoc (U (3*(2*k))),ucat,show 1+3*(2*k)+2=6*k+3 by omega,show 3*(2*k)+2=2+6*k by omega] at h
    exact h
  have h1 := startThree v (U (2+6*k)++[false])
  have h2 := moveLeft v (2+3*k) [false] (U 3)
  rw [ucat,show 2*(2+3*k)=2+(2+6*k) by omega,← ucat 2 (2+6*k),List.append_assoc,show 2+(2+6*k)+3=6*k+7 by omega] at h2
  exact ⟨trCost v*(2*k)+threeCost v+(2+(2+6*k)),by omega,join0 (join0 h' h1) h2⟩

theorem thirdPhase (v : V) (k : Nat) :
    ∃ t, 0<t ∧ run0 (table v) t (D (6*k+7)) = some (C (6*(k+1)+1)) := by
  have h := moveRight v (2*k+2) [] []
  have h' : run0 (table v) (trCost v*(2*k+2)) (D (6*k+7)) = some ⟨0,false::U (6*k+6),[true]⟩ := by
    simp only [List.append_nil] at h
    change run0 (table v) _ ⟨0,[false],U 1++U (3*(2*k+2))⟩ = some ⟨0,false::U (3*(2*k+2)),[true]⟩ at h
    rw [ucat,show 1+3*(2*k+2)=6*k+7 by omega,show 3*(2*k+2)=6*k+6 by omega] at h
    exact h
  have h1 := startOne v (U (6*k+6))
  have h2 := moveLeft v (3*k+3) [true] (U 3)
  change run0 (table v) _ ⟨0,U (2*(3*k+3))++U 1,U 3⟩ = some ⟨0,[true],U (2*(3*k+3))++U 3⟩ at h2
  rw [ucat,ucat,show 2*(3*k+3)+1=1+(6*k+6) by omega,← ucat 1 (6*k+6),show 2*(3*k+3)+3=5+(6*k+4) by omega] at h2
  have h3 := finishOne v false (U (6*k+4))
  rw [ucat,ucat,show 3+(6*k+4)=6*(k+1)+1 by omega] at h3
  exact ⟨trCost v*(2*k+2)+6+2*(3*k+3)+endCost v,by omega,join0 (join0 (join0 h' h1) h2) h3⟩

theorem entry (v : V) : run0 (table v) (entryCost v) ⟨0,[],[]⟩ = some (C 1) := by cases v <;> rfl

theorem arbitrary (v : V) (k : Nat) : ∃ t, k≤t ∧ run0 (table v) t ⟨0,[],[]⟩ = some (C (6*k+1)) := by
  induction k with
  | zero => exact ⟨entryCost v,by omega,entry v⟩
  | succ k ih =>
    obtain ⟨t,ht,hr⟩ := ih
    obtain ⟨a,ha,h1⟩ := firstPhase v k
    obtain ⟨b,hb,h2⟩ := secondPhase v k
    obtain ⟨c,hc,h3⟩ := thirdPhase v k
    exact ⟨t+a+b+c,by omega,join0 (join0 (join0 hr h1) h2) h3⟩

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,ht,hr⟩ := arbitrary v n
  have hp : (BB6Coverage.Agent50Zipper.zrun (table v) t start).map project = some (C (6*n+1)) :=
    (run_project (table v) t start).trans hr
  cases hz : BB6Coverage.Agent50Zipper.zrun (table v) t start with
  | none => simp [hz] at hp
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound (table v) m hm t start z hz
    rw [start_embed,show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some _ => rfl
namespace M1697
def table := E0Sweep.table .a
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := E0Sweep.never .a m hm
end M1697
namespace M1784
def table := E0Sweep.table .b
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := E0Sweep.never .b m hm
end M1784
namespace M1788
def table := E0Sweep.table .c
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := E0Sweep.never .c m hm
end M1788
#print axioms never
end BB6.Agent19Raw40.E0Sweep
