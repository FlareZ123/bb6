import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E00RB988
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,1⟩)
  | 4,true => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
abbrev U (n : Nat) := List.replicate n true
abbrev V (n : Nat) := List.replicate n false

theorem rightStep (l r : List Bool) :
  run0 table 5 ⟨5,true::l,false::true::r⟩ = some ⟨5,true::false::l,false::r⟩ := by rfl

theorem rightSweep (n : Nat) (l r : List Bool) :
  run0 table (5*n) ⟨5,true::l,false::(U n++r)⟩ = some ⟨5,true::(V n++l),false::r⟩ := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have h := join0 (rightStep l (U n++r)) (ih (false::l))
    have hr : V (n+1) ++ l = V n ++ false::l := by
      change List.replicate (n+1) false ++ l = _
      rw [List.replicate_succ',List.append_assoc]; rfl
    rw [hr,show 5*(n+1)=5+5*n by omega]
    exact h

theorem turn (l : List Bool) :
  run0 table 2 ⟨5,true::l,[false]⟩ = some ⟨3,false::false::false::l,[]⟩ := by rfl

theorem leftStep (l r : List Bool) :
  run0 table 1 ⟨3,false::l,r⟩ = some ⟨3,l,true::r⟩ := by rfl

theorem leftSweep (n : Nat) (l r : List Bool) :
  run0 table n ⟨3,V n++l,r⟩ = some ⟨3,l,U n++r⟩ := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have h := join0 (leftStep (V n++l) r) (ih (true::r))
    have hr : U (n+1) ++ r = U n ++ true::r := by
      change List.replicate (n+1) true ++ r = _
      rw [List.replicate_succ',List.append_assoc]; rfl
    rw [hr]
    have hl : V (n+1) ++ l = false::(V n++l) := by rfl
    rw [hl,show n+1=1+n by omega]
    exact h

theorem reset (R : List Bool) :
  run0 table 129 ⟨3,U 11++[false],true::true::R⟩ = some ⟨5,U 12++[false],false::true::true::R⟩ := by rfl

def C (k : Nat) : Z0 := ⟨5,U 12++[false],false::U (3*k+2)⟩
theorem entry : run0 table 246 ⟨0,[],[]⟩ = some (C 0) := by rfl

theorem growth (k : Nat) : run0 table (146+18*k) (C k) = some (C (k+1)) := by
  have h1 := rightSweep (3*k+2) (U 11++[false]) []
  have h2 := turn (V (3*k+2)++(U 11++[false]))
  have h3 := leftSweep (3*k+5) (U 11++[false]) []
  have he : false::false::false::(V (3*k+2)++(U 11++[false])) = V (3*k+5)++(U 11++[false]) := by rfl
  rw [he] at h2
  have h4 := reset (U (3*k+3))
  simp only [List.append_nil] at h1 h3
  have hR : U (3*k+5) = true::true::U (3*k+3) := by rfl
  rw [hR] at h3
  have ht : 5*(3*k+2)+2+(3*k+5)+129=146+18*k := by omega
  have h := join0 (join0 (join0 h1 h2) h3) h4
  rw [ht] at h
  have hk : 3*(k+1)+2=3*k+5 := by omega
  have hl : true::(U 11++[false]) = U 12++[false] := rfl
  rw [hl] at h
  simpa only [C,hk,hR,List.append_nil] using h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table C 246 (fun k => 146+18*k) entry
    (fun k => by omega) growth m hm

#print axioms growth
#print axioms never
end BB6.Agent19Raw40.E00RB988
