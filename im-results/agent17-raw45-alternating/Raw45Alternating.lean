import SweepPumping
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace BB6.Agent17Raw45Alternating
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- Three three-hole Raw45 cylinders. Variants 0, 1, 2 respectively set
E0 to 1RC, 0LD, 1RD. E1, F0, F1 are unconstrained. -/
def table (v : Fin 3) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,1⟩)
  | 4,false => if v = 0 then some (some ⟨true,true,2⟩)
               else if v = 1 then some (some ⟨false,false,3⟩)
               else some (some ⟨true,true,3⟩)
  | _,_ => none

def P : List Bool := [true,true]
def H : List Bool := [true,false]
def J : List Bool := [false,true]
def phase (k : Nat) : Z0 := ⟨2,[false]++rep P (2*k+1),[]⟩

def cost (v : Fin 3) (k : Nat) : Nat :=
  if v = 1 then 12*k+17 else 8*k+13

private theorem setup (v : Fin 3) (L : List Bool) :
    run0 (table v) 4 ⟨2,[false,true]++L,[]⟩ =
      some ⟨1,[true,true]++L,[true]⟩ := by rfl

private theorem leftPair (v : Fin 3) (L R : List Bool) :
    run0 (table v) 2 ⟨1,[true]++P++L,R⟩ =
      some ⟨1,[true]++L,H++R⟩ := by rfl

private theorem turn (v : Fin 3) (R : List Bool) :
    run0 (table v) 3 ⟨1,[true],H++R⟩ =
      some ⟨2,[true]++P,[false]++R⟩ := by rfl

private theorem shift (n : Nat) :
    [false] ++ (rep H n ++ [true]) = rep J (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      [false] ++ (rep H (n+1) ++ [true]) =
          J ++ ([false] ++ (rep H n ++ [true])) := by rfl
      _ = rep J (n+2) := by rw [ih]; rfl

private theorem doubleRep (W : List Bool) (k : Nat) :
    rep (W++W) k = rep W (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega]
    simp only [rep,ih,List.append_assoc]

theorem entry (v : Fin 3) :
    run0 (table v) 2 ⟨0,[],[]⟩ = some (phase 0) := by rfl

private theorem leftSweep (v : Fin 3) (k : Nat) :
    run0 (table v) (8+4*k+1) (phase k) =
      some ⟨2,[true]++P,rep J (2*k+1)⟩ := by
  let n := 2*k+1
  have h1 : run0 (table v) 4 (phase k) =
      some ⟨1,[true]++rep P n,[true]⟩ := setup v (true :: rep P (2*k))
  have h2 : run0 (table v) (2*n) ⟨1,[true]++rep P n,[true]⟩ =
      some ⟨1,[true],rep H n++[true]⟩ := by
    simpa only [List.append_nil,List.nil_append] using
      sweepL (table v) 1 [true] [] P H 2 (leftPair v) n [] [true]
  have h3 : run0 (table v) 3 ⟨1,[true],rep H n++[true]⟩ =
      some ⟨2,[true]++P,rep J n⟩ := by
    have ht := turn v (rep H (2*k)++[true])
    rw [shift] at ht
    simpa only [n,rep,List.append_assoc] using ht
  have Hrun := join0 (join0 h1 h2) h3
  have ht : 4+2*n+3=8+4*k+1 := by dsimp [n]; omega
  simpa only [ht,n] using Hrun

def packetCost (v : Fin 3) : Nat := if v = 0 then 2 else 4

private theorem rightPair (v : Fin 3) (hv : v ≠ 2) (L R : List Bool) :
    run0 (table v) (packetCost v) ⟨2,[true]++L,J++R⟩ =
      some ⟨2,[true]++P++L,R⟩ := by
  have h : v=0 ∨ v=1 := by omega
  rcases h with rfl|rfl <;> rfl

private theorem rightEnd (v : Fin 3) (hv : v ≠ 2) (L : List Bool) :
    run0 (table v) (packetCost v) ⟨2,[true]++L,[]⟩ =
      some ⟨2,[false]++P++L,[]⟩ := by
  have h : v=0 ∨ v=1 := by omega
  rcases h with rfl|rfl <;> rfl

private theorem rightPairTwo (L R : List Bool) :
    run0 (table 2) 4 ⟨2,[true]++L,(J++J)++R⟩ =
      some ⟨2,[true]++(P++P)++L,R⟩ := by rfl

private theorem rightEndTwo (L : List Bool) :
    run0 (table 2) 4 ⟨2,[true]++L,J⟩ =
      some ⟨2,[false]++(P++P)++L,[]⟩ := by rfl

theorem growth (v : Fin 3) (k : Nat) :
    run0 (table v) (cost v k) (phase k) = some (phase (k+1)) := by
  let n := 2*k+1
  by_cases hv : v = 2
  · subst v
    have h1 := leftSweep 2 k
    have hin : rep (J++J) k++J = rep J n := by
      rw [doubleRep,rep_snoc]
      rfl
    have h2 : run0 (table 2) (4*k) ⟨2,[true]++P,rep J n⟩ =
        some ⟨2,[true]++rep (P++P) k++P,J⟩ := by
      simpa only [List.nil_append,hin] using
        sweepR (table 2) 2 [true] [] (J++J) (P++P) 4 rightPairTwo k P J
    have h3 := rightEndTwo (rep (P++P) k++P)
    have hout : (P++P)++(rep (P++P) k++P) = rep P (2*(k+1)+1) := by
      rw [doubleRep,rep_snoc,show 2*(k+1)+1=2*k+3 by omega]
      rfl
    have h3' : run0 (table 2) 4 ⟨2,[true]++rep (P++P) k++P,J⟩ =
        some (phase (k+1)) := by
      rw [List.append_assoc, hout] at h3
      simpa only [phase,List.append_assoc] using h3
    have Hrun := join0 (join0 h1 h2) h3'
    have ht : 8+4*k+1+4*k+4=cost 2 k := by simp [cost]; omega
    simpa only [ht] using Hrun
  · have h1 := leftSweep v k
    have h2 : run0 (table v) (packetCost v*n) ⟨2,[true]++P,rep J n⟩ =
        some ⟨2,[true]++rep P n++P,[]⟩ := by
      simpa only [List.nil_append,List.append_nil] using
        sweepR (table v) 2 [true] [] J P (packetCost v) (rightPair v hv) n P []
    have hout : P++(rep P n++P) = rep P (2*(k+1)+1) := by
      rw [rep_snoc,show 2*(k+1)+1=n+2 by dsimp [n]; omega]
      rfl
    have h3 : run0 (table v) (packetCost v) ⟨2,[true]++rep P n++P,[]⟩ =
        some (phase (k+1)) := by
      have Hrun := rightEnd v hv (rep P n++P)
      rw [List.append_assoc, hout] at Hrun
      simpa only [phase,List.append_assoc] using Hrun
    have Hrun := join0 (join0 h1 h2) h3
    have ht : 8+4*k+1+packetCost v*n+packetCost v=cost v k := by
      have h : v=0 ∨ v=1 := by omega
      rcases h with rfl|rfl <;> simp [packetCost,cost,n] <;> omega
    simpa only [ht] using Hrun

theorem never (v : Fin 3) (m : Machine) (hm : compatible (table v) m) :
    NeverHalts m :=
  never_of_growth (table v) phase 2 (cost v) (entry v)
    (fun k => by unfold cost; split <;> omega) (growth v) m hm

theorem cover (v : Fin 3) (B : Nat) : Cover (DecidedBelow B) (table v) :=
  Cover.leaf (table v) (fun m hm => Or.inl (never v m hm))

#print axioms entry
#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent17Raw45Alternating
