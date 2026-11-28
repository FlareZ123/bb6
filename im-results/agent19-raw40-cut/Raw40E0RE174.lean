import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E0RE174
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨false,true,1⟩)
  | _,_ => none

abbrev U (n : Nat) := List.replicate n true

theorem repU (a n : Nat) : rep (U a) n = U (a*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,Nat.mul_succ,Nat.add_comm (a*n) a,List.replicate_append_replicate]

theorem rightStep (L R : List Bool) :
    run0 table 11 ⟨5,[true]++L,[false,false]++[true]++R⟩ =
      some ⟨5,[true]++[true]++L,[false,false]++R⟩ := by rfl

theorem leftStep (L R : List Bool) :
    run0 table 22 ⟨5,[true]++U 2++L,[false,false,true,false,true,true]++R⟩ =
      some ⟨5,[true]++L,[false,false,true,false,true,true]++U 2++R⟩ := by rfl

theorem turn (L : List Bool) :
    run0 table 11 ⟨5,U 4++L,[false,false]⟩ =
      some ⟨5,[true]++L,[false,false,true,false,true,true]⟩ := by rfl

theorem finish (R : List Bool) :
    run0 table 24 ⟨5,[true],[false,false,true,false,true,true]++R⟩ =
      some ⟨5,[true,true],[false,false,true,true,true,true]++R⟩ := by rfl

def C (k : Nat) : Z0 := ⟨5,[true,true],[false,false]++U (2*k+4)⟩

theorem entry : run0 table 44 ⟨0,[],[]⟩ = some (C 0) := by rfl

def cost (k : Nat) := 11*(2*k+4)+11+22*(k+1)+24

theorem growth (k : Nat) : run0 table (cost k) (C k) = some (C (k+1)) := by
  have h1 := sweepR table 5 [true] [false,false] [true] [true] 11 rightStep (2*k+4) [true] []
  change run0 table _ ⟨5,[true,true],[false,false]++rep (U 1) (2*k+4)++[]⟩ = some ⟨5,[true]++rep (U 1) (2*k+4)++[true],[false,false]⟩ at h1
  rw [repU] at h1
  simp only [Nat.one_mul,List.append_nil] at h1
  have eq1 : [true]++U (2*k+4)++[true] = U 4++(U (2*(k+1))) := by
    change U 1++U (2*k+4)++U 1 = U 4++U (2*(k+1))
    simp only [List.replicate_append_replicate]
    congr 1 <;> omega
  rw [eq1] at h1
  have h2 := turn (U (2*(k+1)))
  have h3 := sweepL table 5 [true] [false,false,true,false,true,true] (U 2) (U 2) 22 leftStep (k+1) [] []
  rw [repU] at h3
  simp only [List.append_nil] at h3
  have h4 := finish (U (2*(k+1)))
  have eq2 : [false,false,true,true,true,true]++U (2*(k+1)) = [false,false]++U (2*(k+1)+4) := by
    change ([false,false]++U 4)++U (2*(k+1)) = [false,false]++U (2*(k+1)+4)
    rw [List.append_assoc,List.replicate_append_replicate,show 4+2*(k+1)=2*(k+1)+4 by omega]
  rw [eq2] at h4
  exact join0 (join0 (join0 h1 h2) h3) h4

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table C 44 cost entry (fun k => by unfold cost; omega) growth m hm

#print axioms never
end BB6.Agent19Raw40.E0RE174
