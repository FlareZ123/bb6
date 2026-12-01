import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46Raw13Coupled7OneLBSweep
open BB6Coverage BB6Coverage.Agent31Pump
/-- 1RB1LD1RC1RE1LA1LB1RF0LA0RD0RA---1RA. -/
def p : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some {write := true, right := true, next := 1})
  | 0,true => some (some {write := true, right := false, next := 3})
  | 1,false => some (some {write := true, right := true, next := 2})
  | 1,true => some (some {write := true, right := true, next := 4})
  | 2,false => some (some {write := true, right := false, next := 0})
  | 2,true => some (some {write := true, right := false, next := 1})
  | 3,false => some (some {write := true, right := true, next := 5})
  | 3,true => some (some {write := false, right := false, next := 0})
  | 4,false => some (some {write := false, right := true, next := 3})
  | 4,true => some (some {write := false, right := true, next := 0})
  | 5,false => none
  | 5,true => some (some {write := true, right := true, next := 0})
  | _,_ => none
abbrev A (L R : List Bool) : Z0 := ⟨0,L,R⟩
abbrev X : List Bool := [false,true]
abbrev U : List Bool := [true,true]

theorem rep_add (P : List Bool) (a b : Nat) : rep P (a+b)=rep P a++rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [Nat.succ_add,rep,ih,rep]; simp only [List.append_assoc]

theorem rep_mul (P : List Bool) (a b : Nat) : rep (rep P a) b=rep P (a*b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [rep,ih,Nat.mul_succ,Nat.add_comm,rep_add]

theorem transfer (L R : List Bool) :
    run0 p 80 (A ([false]++L) (X++rep X 6++R)) =
      some (A ([false]++rep U 6++L) (X++R)) := by with_unfolding_all rfl

theorem transferMany (k : Nat) (L R : List Bool) :
    run0 p (80*k) (A ([false]++L) (rep X (6*k+1)++R)) =
      some (A ([false]++rep U (6*k)++L) (X++R)) := by
  have h := sweepR p 0 [false] X (rep X 6) (rep U 6) 80 transfer k L R
  rw [rep_mul,rep_mul] at h
  simpa only [rep_add,Nat.add_comm (6*k) 1,show rep X 1=X by with_unfolding_all rfl,List.append_assoc] using h

def remCost (r : Fin 6) : Nat := [11,73,255,41,215,157][r.val]!
def remPairs (r : Fin 6) : Nat := [3,6,14,5,13,11][r.val]!

theorem turn (r : Fin 6) (L : List Bool) :
    run0 p (remCost r) (A ([false]++L) (rep X (r.val+1)++[true])) =
      some (A (rep U (remPairs r)++L) [true]) := by
  have hr : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨ r.val=5 := by omega
  obtain ⟨r,hr'⟩ := r
  dsimp at hr
  rcases hr with h|h|h|h|h|h <;> subst r <;> with_unfolding_all rfl

theorem drain (n : Nat) (L R : List Bool) :
    run0 p (2*n) (A (rep U n++L) R) = some (A L (rep X n++R)) :=
  sweepL p 0 [] [] U X 2 (by intro L R; with_unfolding_all rfl) n L R

def root (n : Nat) : Z0 := A [] (rep X (n+1)++[true])
def nextN (n : Nat) : Nat := 6*(n/6)+remPairs ⟨n%6,Nat.mod_lt _ (by decide)⟩-1
def cost (n : Nat) : Nat := 80*(n/6)+remCost ⟨n%6,Nat.mod_lt _ (by decide)⟩+2*(nextN n+1)

theorem pair_pos (r : Fin 6) : 0<remPairs r := by decide +revert

theorem cost_pos (n : Nat) : 0<cost n := by unfold cost; omega

theorem advance (n : Nat) : run0 p (cost n) (root n) = some (root (nextN n)) := by
  let k := n/6
  let r : Fin 6 := ⟨n%6,Nat.mod_lt _ (by decide)⟩
  have hn : n=6*k+r.val := by dsimp [k,r]; omega
  have hp := pair_pos r
  have H : nextN n+1=6*k+remPairs r := by unfold nextN; change 6*k+remPairs r-1+1=_; omega
  have h := transferMany k [] (rep X r.val++[true])
  have h' : run0 p (80*k) (A [false] (rep X (n+1)++[true])) =
      some (A ([false]++rep U (6*k)) (rep X (r.val+1)++[true])) := by
    have w1 : rep X (n+1)++[true] = rep X (6*k+1)++(rep X r.val++[true]) := by
      rw [hn,show 6*k+r.val+1=(6*k+1)+r.val by omega,rep_add,List.append_assoc]
    have w2 : rep X (r.val+1)++[true]=X++(rep X r.val++[true]) := by
      rw [show r.val+1=1+r.val by omega,rep_add,List.append_assoc]; rfl
    rw [w1,w2]
    simpa only [List.append_nil] using h
  have g := turn r (rep U (6*k))
  have g' : run0 p (remCost r) (A ([false]++rep U (6*k)) (rep X (r.val+1)++[true])) =
      some (A (rep U (nextN n+1)) [true]) := by
    have w : rep U (nextN n+1)=rep U (remPairs r)++rep U (6*k) := by
      rw [H,show 6*k+remPairs r=remPairs r+6*k by omega,rep_add]
    rw [w]
    exact g
  have d := drain (nextN n+1) [] [true]
  have d' : run0 p (2*(nextN n+1)) (A (rep U (nextN n+1)) [true]) = some (root (nextN n)) := by
    simpa only [root,List.append_nil] using d
  have z := join0 (join0 h' g') d'
  unfold cost root
  change run0 p (80*k+remCost r+2*(nextN n+1)) (A [] (rep X (n+1)++[true])) = _
  have hh : 0<80*k+remCost r+2*(nextN n+1) := by omega
  generalize he : 80*k+remCost r+2*(nextN n+1)=t at z ⊢
  cases t with
  | zero => omega
  | succ t => exact z

theorem seed : run0 p 22 (A [] []) = some (root 2) := by with_unfolding_all rfl

def seq : Nat → Nat
  | 0 => 2
  | k+1 => nextN (seq k)

theorem seq_growth (k : Nat) : run0 p (cost (seq k)) (root (seq k)) = some (root (seq (k+1))) := advance _

#print axioms advance
#print axioms seed

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p (fun k => root (seq k)) 22 (fun k => cost (seq k)) seed (fun k => cost_pos _) seq_growth m hm

#print axioms never
end BB6.Agent46Raw13Coupled7OneLBSweep
