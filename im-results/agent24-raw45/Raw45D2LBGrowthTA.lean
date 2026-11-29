import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2LBGrowthTA
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- False is the C1=0LA (t) residual; true is C1=0LE (aa). -/
def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some (if v then ⟨true,true,5⟩ else ⟨false,true,4⟩))
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some (if v then ⟨false,false,4⟩ else ⟨false,false,0⟩))
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,1⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some (if v then ⟨false,true,4⟩ else ⟨true,false,4⟩))
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

def P : List Bool := [true,true]
def phase (n : Nat) : Z0 := ⟨2,P,rep P (2*n+1)++[true]⟩
def packetCost (v : Bool) : Nat := if v then 2 else 4
private theorem turn (v : Bool) (R : List Bool) :
    run0 (table v) 4 ⟨2,P,P++R⟩ = some ⟨0,[true]++P++[false],R⟩ := by
  cases v <;> rfl
private theorem rightPair (v : Bool) (L R : List Bool) :
    run0 (table v) (packetCost v) ⟨0,[true]++L,P++R⟩ = some ⟨0,[true]++P++L,R⟩ := by
  cases v <;> rfl
private theorem rightEnd (v : Bool) (L : List Bool) :
    run0 (table v) (packetCost v) ⟨0,[true]++L,[true]⟩ = some ⟨0,[false]++P++L,[]⟩ := by
  cases v <;> rfl
private theorem setup (v : Bool) (L : List Bool) :
    run0 (table v) 6 ⟨0,[false]++L,[]⟩ = some ⟨1,[true,true,true]++L,[true]⟩ := by
  cases v <;> rfl
private theorem leftPair (v : Bool) (L R : List Bool) :
    run0 (table v) 2 ⟨1,P++L,R⟩ = some ⟨1,L,P++R⟩ := by
  cases v <;> rfl
private theorem leftEnd (v : Bool) (R : List Bool) :
    run0 (table v) 2 ⟨1,[true,false],R⟩ = some ⟨2,P,R⟩ := by
  cases v <;> rfl
private theorem oneComm (k : Nat) : [true]++rep P k = rep P k++[true] := by
  simpa only [P,List.cons_append,List.nil_append] using rotate true [true] k

theorem entry (v : Bool) : run0 (table v) 10 ⟨0,[],[]⟩ = some (phase 0) := by
  cases v <;> rfl

theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (if v then 8*n+20 else 12*n+22) (phase n) = some (phase (n+1)) := by
  let k := 2*n
  have h1 : run0 (table v) 4 (phase n) = some ⟨0,[true]++P++[false],rep P k++[true]⟩ := by
    simpa only [phase,k,rep,List.append_assoc] using turn v (rep P k++[true])
  have h2 : run0 (table v) (packetCost v*k) ⟨0,[true]++P++[false],rep P k++[true]⟩ =
      some ⟨0,[true]++rep P k++P++[false],[true]⟩ := by
    simpa only [List.nil_append,List.append_assoc] using
      sweepR (table v) 0 [true] [] P P (packetCost v) (rightPair v) k (P++[false]) [true]
  have h3 : run0 (table v) (packetCost v) ⟨0,[true]++rep P k++P++[false],[true]⟩ =
      some ⟨0,[false]++P++rep P k++P++[false],[]⟩ := by
    simpa only [List.append_assoc] using rightEnd v (rep P k++P++[false])
  have h4 : run0 (table v) 6 ⟨0,[false]++P++rep P k++P++[false],[]⟩ =
      some ⟨1,rep P (k+3)++[true,false],[true]⟩ := by
    have hs : [true,true,true]++(P++rep P k++P++[false]) = rep P (k+3)++[true,false] := by
      have hh : rep P k++P++[false] = P++rep P k++[false] := by rw [rep_snoc]
      calc
        _ = [true,true,true,true,true,true,true]++rep P k++[false] := by
          simp only [List.append_assoc] at hh ⊢
          rw [hh]
          rfl
        _ = rep P (k+3)++[true,false] := by
          have hc := congrArg (fun l : List Bool => [true,true,true,true,true,true]++l++[false]) (oneComm k)
          simpa only [rep,P,List.append_assoc,List.cons_append,List.nil_append] using hc
    have ht := setup v (P++rep P k++P++[false])
    rw [hs] at ht
    simpa only [List.append_assoc] using ht
  have h5 : run0 (table v) (2*(k+3)) ⟨1,rep P (k+3)++[true,false],[true]⟩ =
      some ⟨1,[true,false],rep P (k+3)++[true]⟩ := by
    simpa only [List.nil_append] using sweepL (table v) 1 [] [] P P 2 (leftPair v) (k+3) [true,false] [true]
  have h6 : run0 (table v) 2 ⟨1,[true,false],rep P (k+3)++[true]⟩ = some (phase (n+1)) := by
    have he : 2*(n+1)+1=k+3 := by dsimp [k]; omega
    simpa only [phase,he] using leftEnd v (rep P (k+3)++[true])
  have H := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
  have ht : 4+packetCost v*k+packetCost v+6+2*(k+3)+2=(if v then 8*n+20 else 12*n+22) := by
    cases v <;> simp [packetCost,k] <;> omega
  simpa only [ht] using H

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) phase 10 (fun n => if v then 8*n+20 else 12*n+22)
    (entry v) (fun n => by cases v <;> simp <;> omega) (growth v) m hm

#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2LBGrowthTA
