import Raw54Return126Macros
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.Returns.Case126
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.SymbolicSweep BB6.Agent13BlankDelay BB6.Agent8Raw54.Returns

def F (n : Nat) : Z0 := ⟨5,[],[true,false] ++ List.replicate n true⟩
def Dtail (a : Nat) (L : List Bool) : Z0 := ⟨3,[false,false] ++ List.replicate (a+2) true ++ L,[]⟩
def P : List Bool := [false,true,true]
def Q : List Bool := [false,true,true,true,true]
def D (a j : Nat) : Z0 := Dtail a (rep P j ++ Q)
def special (j : Nat) : Z0 := ⟨3,[false,false,true,true,false,false,true,true] ++ rep P j ++ Q,[]⟩

theorem ones_append (a b : Nat) (L : List Bool) : rep [true] a ++ (List.replicate b true ++ L) = List.replicate (a+b) true ++ L := by
  rw [rep_single,← List.append_assoc,List.replicate_append_replicate]

theorem inner (a : Nat) (L : List Bool) : run0 p (33+10*a) (Dtail a (P++L)) = some (Dtail (a+4) L) := by
  have h := innerRun a L []
  simp only [innerSrc,innerDst,eval,evalWord,List.append_nil] at h
  change run0 p (33+10*a) ⟨3,[false,false]++(rep [true] a ++ (List.replicate 2 true ++ (P++L))),[]⟩ = some ⟨3,[false,false]++(rep [true] a ++ (List.replicate 6 true ++ L)),[]⟩ at h
  rw [ones_append,ones_append] at h
  simpa only [Dtail,List.append_assoc,show a+6=a+4+2 by omega] using h

theorem lastblock (a : Nat) : run0 p (33+10*a) (D a 0) = some (Dtail (a+6) []) := by
  have h := lastblockRun a [] []
  change run0 p (33+10*a) ⟨3,[false,false]++(rep [true] a ++ (List.replicate 2 true ++ Q)),[]⟩ = some ⟨3,[false,false]++(rep [true] a ++ List.replicate 8 true),[]⟩ at h
  rw [ones_append] at h
  simpa only [rep_single,List.replicate_append_replicate,D,Dtail,rep,List.append_nil,List.nil_append,List.append_assoc,show a+8=a+6+2 by omega] using h

theorem finish (a : Nat) : run0 p (7+3*a) (Dtail a []) = some (F (a+3)) := by
  have h := finishRun a [] []
  change run0 p (7+3*a) ⟨3,[false,false]++(rep [true] a ++ List.replicate 2 true),[]⟩ = some ⟨5,[],[true,false]++(rep [true] a ++ List.replicate 3 true)⟩ at h
  simpa only [rep_single,List.replicate_append_replicate,Dtail,F,List.append_nil,List.append_assoc] using h

theorem e3 (k : Nat) : run0 p (13+5*k) (F (3*k+3)) = some (D 0 k) := by
  have h := entry3Run k [] []
  change run0 p (13+5*k) ⟨5,[],[true,false]++(rep (List.replicate 3 true) k ++ List.replicate 3 true)⟩ = some ⟨3,[false,false]++(List.replicate 2 true ++ (rep P k ++ Q)),[]⟩ at h
  simpa only [rep_replicate,List.replicate_append_replicate,F,D,Dtail,List.append_assoc] using h

theorem e4 (k : Nat) : run0 p (17+5*k) (F (3*k+4)) = some (D 2 k) := by
  have h := entry4Run k [] []
  change run0 p (17+5*k) ⟨5,[],[true,false]++(rep (List.replicate 3 true) k ++ List.replicate 4 true)⟩ = some ⟨3,[false,false]++(List.replicate 4 true ++ (rep P k ++ Q)),[]⟩ at h
  simpa only [rep_replicate,List.replicate_append_replicate,F,D,Dtail,List.append_assoc] using h

theorem e11 (k : Nat) : run0 p (27+5*k) (F (3*k+11)) = some (special (k+2)) := by
  have h := entry11Run k [] []
  change run0 p (27+5*k) ⟨5,[],[true,false]++(rep (List.replicate 3 true) k ++ List.replicate 11 true)⟩ = some ⟨3,[false,false,true,true,false,false,true,true]++(rep P k ++ (rep P 2 ++ Q)),[]⟩ at h
  simpa only [rep_replicate,List.replicate_append_replicate,F,special,rep_add,List.append_assoc] using h

theorem resolveSpecial (k : Nat) : run0 p 197 (special (k+3)) = some (D 14 k) := by
  have h := doublezeroRun k [] []
  simp only [Nat.zero_mul,Nat.add_zero] at h
  change run0 p 197 ⟨3,[false,false,true,true,false,false,true,true]++(rep P k ++ (rep P 3 ++ Q)),[]⟩ = some ⟨3,[false,false]++(List.replicate 16 true ++ (rep P k ++ Q)),[]⟩ at h
  simpa only [special,D,Dtail,rep_add,List.append_assoc] using h

theorem e14 (k : Nat) : run0 p (229+5*k) (F (3*k+14)) = some (D 14 k) := by
  have h1 := e11 (k+1)
  have h2 := resolveSpecial k
  rw [show 3*(k+1)+11=3*k+14 by omega,show k+1+2=k+3 by omega] at h1
  have h := join0 h1 h2
  rw [show 229+5*k=27+5*(k+1)+197 by omega]
  exact h

def drainCost : Nat → Nat → Nat
  | _,0 => 0
  | a,j+1 => (33+10*a)+drainCost (a+4) j

theorem drain (a j : Nat) : run0 p (drainCost a j) (D a j) = some (D (a+4*j) 0) := by
  induction j generalizing a with
  | zero => simp [drainCost,run0]
  | succ j ih =>
    have h1 : run0 p (33+10*a) (D a (j+1)) = some (D (a+4) j) := by simpa only [D,rep,List.append_assoc] using inner a (rep P j ++ Q)
    have h := join0 h1 (ih (a+4))
    simpa only [drainCost,show a+4+4*j=a+4*(j+1) by omega] using h

def endCost (a j : Nat) : Nat := drainCost a j+(33+10*(a+4*j))+(7+3*(a+4*j+6))
theorem endRun (a j : Nat) : run0 p (endCost a j) (D a j) = some (F (a+4*j+9)) := by
  have h := join0 (join0 (drain a j) (lastblock (a+4*j))) (finish (a+4*j+6))
  simpa only [endCost,show a+4*j+6+3=a+4*j+9 by omega] using h

def I (z : Z0) : Prop := ∃ n : Nat, 8≤n ∧ z=F n

theorem loop (z : Z0) (hz : I z) : ∃ t y, 0<t ∧ run0 p t z=some y ∧ I y := by
  obtain ⟨n,hn,rfl⟩ := hz
  by_cases h8 : n=8
  · subst n
    exact ⟨129,F 15,by decide,by decide +kernel,⟨15,by decide,rfl⟩⟩
  by_cases h11 : n=11
  · subst n
    exact ⟨279,F 19,by decide,by decide +kernel,⟨19,by decide,rfl⟩⟩
  have hr : n=3*((n-3)/3)+3 ∨ n=3*((n-4)/3)+4 ∨ n=3*((n-14)/3)+14 := by omega
  rcases hr with h|h|h
  · rw [h]
    let k := (n-3)/3
    refine ⟨(13+5*k)+endCost 0 k,F (4*k+9),by omega,?_,⟨4*k+9,by omega,rfl⟩⟩
    simpa only [Nat.zero_add] using join0 (e3 k) (endRun 0 k)
  · rw [h]
    let k := (n-4)/3
    refine ⟨(17+5*k)+endCost 2 k,F (2+4*k+9),by omega,join0 (e4 k) (endRun 2 k),⟨2+4*k+9,by omega,rfl⟩⟩
  · rw [h]
    let k := (n-14)/3
    refine ⟨(229+5*k)+endCost 14 k,F (14+4*k+9),by omega,join0 (e14 k) (endRun 14 k),⟨14+4*k+9,by omega,rfl⟩⟩

theorem first : run0 p 81 ⟨0,[],[]⟩ = some (F 9) := by decide +kernel

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_return p I 81 (F 9) first ⟨9,by decide,rfl⟩ loop m hm

theorem cover (B : Nat) : Cover (WeightedBound B) p := Cover.leaf p (fun m hm => weighted_never B m (never m hm))
#print axioms never
#print axioms cover
end BB6.Agent8Raw54.Returns.Case126
