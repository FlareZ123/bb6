import SweepPumping
import Raw34Plan
open BB6Coverage BB6.Agent50Raw34Plan BB6Coverage.Agent31Pump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent23C1ZeroLE.Growth17244

def p : PartialMachine := table [21,18,22,0,11,6,16,23,25,4,8,14]
def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def O : List Bool := [true,true,true,true,false]
def Q : List Bool := [true,false,false,false,true]
def I : List Bool := [false,false,false,true,true]
def tailL : List Bool := [true,true,true,true,true,true,false,true,true]
def gate (k : Nat) (V : List Bool) : Z0 :=
  A ([true,false,true,true,true,false,true,true,true,true,true,true,false] ++ rep O k ++ tailL) V

-- The following are exact framed computations: U and V are arbitrary lists.
theorem pop (U V : List Bool) :
    run0 p 3 (A ([true,false] ++ U) (V)) =
      some (A ([true] ++ U) ([true] ++ V)) := by rfl

theorem drain3 (U V : List Bool) :
    run0 p 15 (A ([true,true,true,true,false] ++ U) (V)) =
      some (A ([true,true] ++ U) ([true,false,true] ++ V)) := by rfl

theorem drain5 (U V : List Bool) :
    run0 p 17 (A ([true,true,true,true,true,true,false] ++ U) (V)) =
      some (A ([true,true] ++ U) ([true,false,false,false,true] ++ V)) := by rfl

theorem drain7 (U V : List Bool) :
    run0 p 19 (A ([true,true,true,true,true,true,true,true,false] ++ U) (V)) =
      some (A ([true,true] ++ U) ([true,false,false,false,false,false,true] ++ V)) := by rfl

theorem last (V : List Bool) :
    run0 p 15 (A ([true,true,true,true]) (V)) =
      some (A ([true,true]) ([true,false,true] ++ V)) := by rfl

theorem transfer (V : List Bool) :
    run0 p 35 (A ([true,true]) ([true,false,true,true,false,false,false,false,false,true] ++ V)) =
      some (A ([false,false,true,true,true,true]) ([false,false,false,false,false,false,true] ++ V)) := by rfl

theorem reset (V : List Bool) :
    run0 p 101 (A ([false,false,true,true,true,true]) ([false,false,false,false,false,false,true,true] ++ V)) =
      some (A ([false,false,true,true,true,true,true,true,false,true,true]) ([false,false,false,true,true] ++ V)) := by rfl

theorem rebuild (U V : List Bool) :
    run0 p 21 (A ([false,false] ++ U) ([false,false,false,true,true,false,false,false,true,true] ++ V)) =
      some (A ([false,false,true,true,true,true,false] ++ U) ([false,false,false,true,true] ++ V)) := by rfl

theorem middle (U V : List Bool) :
    run0 p 31 (A ([false,false] ++ U) ([false,false,false,true,true,false,false,false,false,false,true,true,false,true,true] ++ V)) =
      some (A ([true,false,true,true,true,false,true,true,true,true,false] ++ U) ([false,true,true,false,true,true] ++ V)) := by rfl

theorem finish (U V : List Bool) :
    run0 p 51 (A ([false,false] ++ U) ([false,false,false,true,true,false,true,true,false,true,true,false,true,true] ++ V)) =
      some (A ([true,false,true,true,true,false,true,true,true,true,true,true,false] ++ U) ([true,true,true] ++ V)) := by rfl

theorem rotateQ (k : Nat) (V : List Bool) :
    rep Q k ++ true :: V = true :: (rep I k ++ V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep,List.append_assoc,ih]
    rfl

theorem drainMany (k : Nat) (U V : List Bool) :
    run0 p (17*k) (A ([true,true] ++ rep O k ++ U) V) =
      some (A ([true,true] ++ U) (rep Q k ++ V)) := by
  have h := sweepL p 0 [true,true] [] O Q 17
    (by intro L R; exact drain5 L R) k U V
  simpa only [A,List.nil_append] using h

theorem rebuildMany (k : Nat) (U V : List Bool) :
    run0 p (21*k) (A ([false,false] ++ U) (I ++ rep I k ++ V)) =
      some (A ([false,false] ++ rep O k ++ U) (I ++ V)) := by
  have h := sweepR p 0 [false,false] I I O 21
    (by intro L R; exact rebuild L R) k U V
  simpa only [A] using h

theorem drainCore (k : Nat) (V : List Bool) :
    run0 p (17*k+69) (A ([true,true] ++ rep O k ++ tailL) V) =
      some (A [false,false,true,true,true,true] ([false,false,false,false,false,false,true] ++ rep Q k ++ V)) := by
  have h1 := drainMany k tailL V
  have h2 := drain7 [true,true] (rep Q k ++ V)
  have h3 := last ([true,false,false,false,false,false,true] ++ rep Q k ++ V)
  have h4 := transfer (rep Q k ++ V)
  simp only [List.append_assoc] at h1 h2 h3 h4 ⊢
  have h := join0 h1 (join0 h2 (join0 h3 h4))
  simpa only [show 19+(15+35)=69 by decide] using h

theorem firstDrain (k : Nat) (V : List Bool) :
    run0 p (106+17*k) (gate k V) =
      some (A [false,false,true,true,true,true] ([false,false,false,false,false,false,true,true] ++ rep I k ++ [false,false,false,false,false,true,true,false,true,true] ++ V)) := by
  have h1 := pop ([true,true,true,false,true,true,true,true,true,true,false] ++ rep O k ++ tailL) V
  have h2 := drain3 ([true,true,true,true,true,true,false] ++ rep O k ++ tailL) (true::V)
  have h3 := drain7 (rep O k ++ tailL) ([true,false,true,true] ++ V)
  have h4 := drainCore k ([true,false,false,false,false,false,true,true,false,true,true] ++ V)
  simp only [List.append_assoc] at h1 h2 h3 h4
  have h := join0 h1 (join0 h2 (join0 h3 h4))
  have hr : rep Q k ++ ([true,false,false,false,false,false,true,true,false,true,true] ++ V) =
      true :: (rep I k ++ ([false,false,false,false,false,true,true,false,true,true] ++ V)) :=
    rotateQ k ([false,false,false,false,false,true,true,false,true,true] ++ V)
  have hc : 3+(15+(19+(17*k+69))) = 106+17*k := by omega
  rw [hr] at h
  simpa only [gate,List.append_assoc,List.cons_append,List.nil_append,hc] using h

theorem firstBuild (k : Nat) (V : List Bool) :
    run0 p (132+21*k) (A [false,false,true,true,true,true] ([false,false,false,false,false,false,true,true] ++ rep I k ++ [false,false,false,false,false,true,true,false,true,true] ++ V)) =
      some (A ([true,false,true,true,true,false] ++ rep O (k+1) ++ tailL) ([false,true,true,false,true,true] ++ V)) := by
  have h1 := reset (rep I k ++ [false,false,false,false,false,true,true,false,true,true] ++ V)
  have h2 := rebuildMany k tailL ([false,false,false,false,false,true,true,false,true,true] ++ V)
  have h3 := middle (rep O k ++ tailL) V
  simp only [List.append_assoc] at h1 h2 h3
  have h := join0 h1 (join0 h2 h3)
  have hc : 101+(21*k+31) = 132+21*k := by omega
  simpa only [rep,O,List.append_assoc,List.cons_append,List.nil_append,hc] using h

theorem secondDrain (k : Nat) (V : List Bool) :
    run0 p (104+17*k) (A ([true,false,true,true,true,false] ++ rep O (k+1) ++ tailL) ([false,true,true,false,true,true] ++ V)) =
      some (A [false,false,true,true,true,true] ([false,false,false,false,false,false,true,true] ++ rep I (k+1) ++ [false,true,true,false,true,true,false,true,true] ++ V)) := by
  have h1 := pop ([true,true,true,false] ++ rep O (k+1) ++ tailL) ([false,true,true,false,true,true] ++ V)
  have h2 := drain3 (rep O (k+1) ++ tailL) ([true,false,true,true,false,true,true] ++ V)
  have h3 := drainCore (k+1) ([true,false,true,true,false,true,true,false,true,true] ++ V)
  simp only [List.append_assoc] at h1 h2 h3
  have h := join0 h1 (join0 h2 h3)
  have hr : rep Q (k+1) ++ ([true,false,true,true,false,true,true,false,true,true] ++ V) =
      true :: (rep I (k+1) ++ ([false,true,true,false,true,true,false,true,true] ++ V)) :=
    rotateQ (k+1) ([false,true,true,false,true,true,false,true,true] ++ V)
  have hc : 3+(15+(17*(k+1)+69)) = 104+17*k := by omega
  rw [hr] at h
  simpa only [List.append_assoc,List.cons_append,List.nil_append,hc] using h

theorem secondBuild (k : Nat) (V : List Bool) :
    run0 p (173+21*k) (A [false,false,true,true,true,true] ([false,false,false,false,false,false,true,true] ++ rep I (k+1) ++ [false,true,true,false,true,true,false,true,true] ++ V)) =
      some (gate (k+1) ([true,true,true] ++ V)) := by
  have h1 := reset (rep I (k+1) ++ [false,true,true,false,true,true,false,true,true] ++ V)
  have h2 := rebuildMany (k+1) tailL ([false,true,true,false,true,true,false,true,true] ++ V)
  have h3 := finish (rep O (k+1) ++ tailL) V
  simp only [List.append_assoc] at h1 h2 h3
  have h := join0 h1 (join0 h2 h3)
  have hc : 101+(21*(k+1)+51) = 173+21*k := by omega
  simpa only [gate,List.append_assoc,hc] using h

theorem returnStep (k : Nat) (V : List Bool) :
    run0 p (76*k+515) (gate k V) = some (gate (k+1) ([true,true,true] ++ V)) := by
  have h := join0 (firstDrain k V) (join0 (firstBuild k V) (join0 (secondDrain k V) (secondBuild k V)))
  have hc : (106+17*k)+((132+21*k)+((104+17*k)+(173+21*k))) = 76*k+515 := by omega
  simpa only [hc] using h

def family (n : Nat) : Z0 := gate (n+1) (rep [true,true,true] (n+1))
def cost (n : Nat) : Nat := 76*(n+1)+515
theorem first : run0 p 922 ⟨0,[],[]⟩ = some (family 0) := by decide +kernel
theorem positive (n : Nat) : 0 < cost n := by unfold cost; omega
theorem growth (n : Nat) :
    run0 p (cost n) (family n) = some (family (n+1)) :=
  returnStep (n+1) (rep [true,true,true] (n+1))
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 922 cost first positive growth m hm

#print axioms returnStep
#print axioms never
end BB6.Agent23C1ZeroLE.Growth17244
