import Agent23C1LBNested

namespace BB6.Agent23C1LBNestedA
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan BB6.Agent23C1LBNested
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pA : PartialMachine := table [21,6,22,8,11,15,16,23,14,7,3,0]
def U : List Bool := [false,true,true,true]
def V : List Bool := [true,false,true,true]
def T : List Bool := [false,true,true]

theorem innerA (k : Nat) (R : List Bool) (b : Bool) :
    run0 pA (4*k+(if b then 10 else 12)) ⟨0,[],P ++ rep P k ++ [b,true] ++ R⟩ =
      some ⟨0,[],P ++ P ++ P ++ rep P k ++ R⟩ := by
  have h1 : run0 pA 1 ⟨0,[],P ++ rep P k ++ [b,true] ++ R⟩ =
      some ⟨1,[true,true],[false] ++ rep P k ++ [b,true] ++ R⟩ := by rfl
  have h2 := sweepR pA 1 [true,true] [false] P Q 2
    (by intro L R; rfl) k [] ([b,true] ++ R)
  have h3 : run0 pA (if b then 3 else 5) ⟨1,[true,true] ++ rep Q k,[false] ++ [b,true] ++ R⟩ =
      some ⟨0,[true,false,true,false,true] ++ rep Q k,R⟩ := by cases b <;> rfl
  have h4 := sweepL pA 0 [true,false,true,false,true] [] Q P 2
    (by intro L R; rfl) k [] R
  have h5 : run0 pA 6 ⟨0,[true,false,true,false,true],rep P k ++ R⟩ =
      some ⟨0,[],P ++ P ++ P ++ rep P k ++ R⟩ := by rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5 ⊢
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show 1+2*k+(if b then 3 else 5)+2*k+6=4*k+(if b then 10 else 12) by cases b <;> simp <;> omega] at H
  exact H

theorem rotateWord (u v : List Bool) (n : Nat) : u ++ rep (v++u) n = rep (u++v) n ++ u := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep,List.append_assoc]
    rw [← List.append_assoc u v (u ++ rep (v++u) n), ih]
    simp only [List.append_assoc]

theorem outerA (k : Nat) :
    run0 pA (34*k+81) ⟨0,[],PP ++ rep PP k ++ [true]⟩ =
      some ⟨0,[],PP ++ [true,true] ++ rep U (k+1) ++ T⟩ := by
  have h1 : run0 pA 1 ⟨0,[],PP ++ rep PP k ++ [true]⟩ =
      some ⟨1,[true,true],[false,true,false] ++ rep PP k ++ [true]⟩ := by rfl
  have h2 := sweepR pA 1 [true,true] [false,true,false] PP QQ 4
    (by intro L R; rfl) k [] [true]
  have h3 : run0 pA 11 ⟨1,[true,true] ++ rep QQ k,[false,true,false,true]⟩ =
      some ⟨3,[false,true,false,true,true,false,true,false,true,false,true] ++ rep QQ k,[]⟩ := by rfl
  have h4 := sweepL pA 3 [false,true,false,true,true,false,true,false,true,false,true] [] QQ V 30
    (by intro L R; rfl) k [] []
  have h5 : run0 pA 69 ⟨3,[false,true,false,true,true,false,true,false,true,false,true],rep V k⟩ =
      some ⟨0,[],[true,false,true,false,true,true,false,true,true,true,false,true,true] ++ rep V k⟩ := by rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5 ⊢
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show 1+4*k+11+30*k+69=34*k+81 by omega] at H
  have he : T ++ rep V k = rep U k ++ T := rotateWord T [true] k
  have ht : [true,false,true,false,true,true,false,true,true,true,false,true,true] ++ rep V k =
      PP ++ ([true,true] ++ (rep U (k+1) ++ T)) := by
    have h := congrArg (fun l : List Bool => PP ++ [true,true] ++ U ++ l) he
    simpa only [PP,P,U,T,rep,List.append_assoc,List.cons_append,List.nil_append] using h
  rw [ht] at H
  exact H

def phaseA (k m : Nat) : Z0 := ⟨0,[],P ++ rep P k ++ [true,true] ++ rep U m ++ T⟩
def terminalA (k : Nat) : Z0 := ⟨0,[],P ++ rep P k ++ [true]⟩
def costA (k : Nat) : Nat → Nat
  | 0 => 8*k+30
  | m+1 => (8*k+30) + costA (k+4) m

theorem pairA (k m : Nat) : run0 pA (8*k+30) (phaseA k (m+1)) = some (phaseA (k+4) m) := by
  have h1 := innerA k (rep U (m+1) ++ T) true
  have h2 := innerA (k+2) ([true,true] ++ rep U m ++ T) false
  have h1' : run0 pA (4*k+10) (phaseA k (m+1)) =
      some ⟨0,[],P ++ rep P (k+2) ++ Q ++ [true,true] ++ rep U m ++ T⟩ := by
    simpa [phaseA,rep,List.append_assoc,Q,U] using h1
  have h2' : run0 pA (4*(k+2)+12) ⟨0,[],P ++ rep P (k+2) ++ Q ++ [true,true] ++ rep U m ++ T⟩ =
      some (phaseA (k+4) m) := by
    simpa [phaseA,show k+4=k+2+2 by omega,rep,List.append_assoc,Q] using h2
  have h := join0 h1' h2'
  rw [show 4*k+10+(4*(k+2)+12)=8*k+30 by omega] at h
  exact h

theorem pairBaseA (k : Nat) : run0 pA (8*k+30) (phaseA k 0) = some (terminalA (k+4)) := by
  have h1 := innerA k T true
  have h2 := innerA (k+2) [true] false
  have h1' : run0 pA (4*k+10) (phaseA k 0) = some ⟨0,[],P ++ rep P (k+2) ++ Q ++ [true]⟩ := by
    simpa [phaseA,rep,List.append_assoc,Q,T] using h1
  have h2' : run0 pA (4*(k+2)+12) ⟨0,[],P ++ rep P (k+2) ++ Q ++ [true]⟩ = some (terminalA (k+4)) := by
    simpa [terminalA,show k+4=k+2+2 by omega,rep,List.append_assoc,Q] using h2
  have h := join0 h1' h2'
  rw [show 4*k+10+(4*(k+2)+12)=8*k+30 by omega] at h
  exact h

theorem drainA (k m : Nat) : run0 pA (costA k m) (phaseA k m) = some (terminalA (k+4*(m+1))) := by
  induction m generalizing k with
  | zero => simpa only [costA] using pairBaseA k
  | succ m ih =>
    have h := join0 (pairA k m) (ih (k+4))
    simpa only [costA,show k+4+4*(m+1)=k+4*(m+1+1) by omega] using h

theorem repPP (k : Nat) : rep PP k = rep P (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega]
    simp only [rep,ih]
    simp only [PP,List.append_assoc]

def baseA (k : Nat) : Z0 := ⟨0,[],PP ++ rep PP k ++ [true]⟩
theorem returnA (k : Nat) : run0 pA (34*k+81+costA 1 (k+1)) (baseA k) = some (baseA (2*k+4)) := by
  have h1 : run0 pA (34*k+81) (baseA k) = some (phaseA 1 (k+1)) := by
    simpa only [baseA,phaseA,rep,PP,List.append_nil,List.append_assoc] using outerA k
  have h := join0 h1 (drainA 1 (k+1))
  have he : terminalA (1+4*(k+1+1)) = baseA (2*k+4) := by
    unfold terminalA baseA
    rw [repPP,show 1+4*(k+1+1)=2*(2*k+4)+1 by omega]
    rfl
  rw [he] at h
  exact h

def indexA : Nat → Nat
  | 0 => 16
  | n+1 => 2*indexA n+4

theorem neverA (m : Machine) (hm : compatible pA m) : NeverHalts m :=
  never_of_growth pA (fun n => baseA (indexA n)) 1861
    (fun n => 34*indexA n+81+costA 1 (indexA n+1))
    (by decide +kernel) (by intro n; omega)
    (by intro n; exact returnA (indexA n)) m hm

#print axioms neverA
end BB6.Agent23C1LBNestedA
