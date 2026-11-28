import Raw54Return56Macros
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.Returns.Case56
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.SymbolicSweep BB6.Agent13BlankDelay BB6.Agent8Raw54.Returns

def A (n : Nat) : Z0 := ⟨0,[],[true,false] ++ List.replicate n true⟩
def Dtail (a : Nat) (L : List Bool) : Z0 := ⟨3,[false,false] ++ List.replicate (a+2) true ++ L,[]⟩
def D (a j : Nat) : Z0 := Dtail a (rep [false,true] j)

theorem ones_append (a b : Nat) (L : List Bool) : rep [true] a ++ (List.replicate b true ++ L) = List.replicate (a+b) true ++ L := by
  rw [rep_single,← List.append_assoc,List.replicate_append_replicate]

theorem inner (a : Nat) (L : List Bool) : run0 p (33+10*a) (Dtail a ([false,true]++L)) = some (Dtail (a+3) L) := by
  have h := innerRun a L []
  simp only [innerSrc,innerDst,eval,evalWord,List.append_nil] at h
  change run0 p (33+10*a) ⟨3,[false,false]++(rep [true] a ++ (List.replicate 2 true ++ ([false,true]++L))),[]⟩ = some ⟨3,[false,false]++(rep [true] a ++ (List.replicate 5 true ++ L)),[]⟩ at h
  rw [ones_append,ones_append] at h
  simpa only [Dtail,List.append_assoc,show a+5=a+3+2 by omega] using h

theorem finish (a : Nat) : run0 p (7+3*a) (D a 0) = some (A (a+3)) := by
  have h := finishRun a [] []
  change run0 p (7+3*a) ⟨3,[false,false]++(rep [true] a ++ List.replicate 2 true),[]⟩ = some ⟨0,[],[true,false]++(rep [true] a ++ List.replicate 3 true)⟩ at h
  simpa only [rep_single,List.replicate_append_replicate,D,Dtail,A,rep,List.append_nil,List.append_assoc] using h

theorem e1 (k : Nat) : run0 p (7+8*k) (A (4*k+1)) = some (D 0 (2*k+2)) := by
  have h := entry1Run k [] []
  change run0 p (7+8*k) ⟨0,[],[true,false]++(rep (List.replicate 4 true) k ++ List.replicate 1 true)⟩ = some ⟨3,[false,false]++(List.replicate 2 true ++ (rep (rep [false,true] 2) k ++ rep [false,true] 2)),[]⟩ at h
  simpa only [rep_replicate,List.replicate_append_replicate,rep_mul,← rep_add,A,D,Dtail,List.append_assoc,Nat.zero_add] using h

theorem e3 (k : Nat) : run0 p (9+8*k) (A (4*k+3)) = some (D 0 (2*k+2)) := by
  have h := entry3Run k [] []
  change run0 p (9+8*k) ⟨0,[],[true,false]++(rep (List.replicate 4 true) k ++ List.replicate 3 true)⟩ = some ⟨3,[false,false]++(List.replicate 2 true ++ (rep (rep [false,true] 2) k ++ rep [false,true] 2)),[]⟩ at h
  simpa only [rep_replicate,List.replicate_append_replicate,rep_mul,← rep_add,A,D,Dtail,List.append_assoc,Nat.zero_add] using h

def drainCost : Nat → Nat → Nat
  | _,0 => 0
  | a,j+1 => (33+10*a)+drainCost (a+3) j

theorem drain (a j : Nat) : run0 p (drainCost a j) (D a j) = some (D (a+3*j) 0) := by
  induction j generalizing a with
  | zero => simp [drainCost,run0]
  | succ j ih =>
    have h1 : run0 p (33+10*a) (D a (j+1)) = some (D (a+3) j) := by simpa only [D,rep] using inner a (rep [false,true] j)
    have h := join0 h1 (ih (a+3))
    simpa only [drainCost,show a+3+3*j=a+3*(j+1) by omega] using h

def I (z : Z0) : Prop := ∃ n : Nat, n%2=1 ∧ z=A n

theorem loop (z : Z0) (hz : I z) : ∃ t y, 0<t ∧ run0 p t z=some y ∧ I y := by
  obtain ⟨n,hn,rfl⟩ := hz
  have hr : n=4*(n/4)+1 ∨ n=4*(n/4)+3 := by omega
  rcases hr with h|h
  · rw [h]
    let k := n/4
    let a := 3*(2*k+2)
    have hd : run0 p (drainCost 0 (2*k+2)) (D 0 (2*k+2)) = some (D a 0) := by simpa only [a,Nat.zero_add] using drain 0 (2*k+2)
    have H := join0 (join0 (e1 k) hd) (finish a)
    refine ⟨(7+8*k)+drainCost 0 (2*k+2)+(7+3*a),A (a+3),by omega,?_,⟨a+3,by dsimp [a]; omega,rfl⟩⟩
    simpa only [k,a,Nat.zero_add] using H
  · rw [h]
    let k := n/4
    let a := 3*(2*k+2)
    have hd : run0 p (drainCost 0 (2*k+2)) (D 0 (2*k+2)) = some (D a 0) := by simpa only [a,Nat.zero_add] using drain 0 (2*k+2)
    have H := join0 (join0 (e3 k) hd) (finish a)
    refine ⟨(9+8*k)+drainCost 0 (2*k+2)+(7+3*a),A (a+3),by omega,?_,⟨a+3,by dsimp [a]; omega,rfl⟩⟩
    simpa only [k,a,Nat.zero_add] using H

theorem first : run0 p 10 ⟨0,[],[]⟩ = some (A 3) := by decide +kernel

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_return p I 10 (A 3) first ⟨3,by decide,rfl⟩ loop m hm

theorem cover (B : Nat) : Cover (WeightedBound B) p := Cover.leaf p (fun m hm => weighted_never B m (never m hm))
#print axioms never
#print axioms cover
end BB6.Agent8Raw54.Returns.Case56
