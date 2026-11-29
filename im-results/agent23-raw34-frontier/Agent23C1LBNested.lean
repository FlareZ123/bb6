import Raw34CompactPlan

namespace BB6.Agent23C1LBNested
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def P : List Bool := [true,false]
def Q : List Bool := [false,true]
def S : List Bool := [false,false,true,false,true]
def p : PartialMachine := table [21,6,22,8,11,15,16,23,14,7,18,0]

theorem inner (k : Nat) (R : List Bool) :
    run0 p (4*k+12) ⟨0,[],P ++ rep P k ++ Q ++ R⟩ =
      some ⟨0,[],P ++ P ++ P ++ rep P k ++ R⟩ := by
  have h1 : run0 p 1 ⟨0,[],P ++ rep P k ++ Q ++ R⟩ =
      some ⟨1,[true,true],[false] ++ rep P k ++ Q ++ R⟩ := by rfl
  have h2 := sweepR p 1 [true,true] [false] P Q 2
    (by intro L R; rfl) k [] (Q ++ R)
  have h3 : run0 p 5 ⟨1,[true,true] ++ rep Q k,[false] ++ Q ++ R⟩ =
      some ⟨0,[true,false,true,false,true] ++ rep Q k,R⟩ := by rfl
  have h4 := sweepL p 0 [true,false,true,false,true] [] Q P 2
    (by intro L R; rfl) k [] R
  have h5 : run0 p 6 ⟨0,[true,false,true,false,true],rep P k ++ R⟩ =
      some ⟨0,[],P ++ P ++ P ++ rep P k ++ R⟩ := by rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5 ⊢
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show 1+2*k+5+2*k+6=4*k+12 by omega] at H
  exact H

theorem outer (k : Nat) (R : List Bool) :
    run0 p (4*k+25) ⟨0,[],P ++ rep P k ++ S ++ R⟩ =
      some ⟨0,[],P ++ P ++ rep Q (k+1) ++ S ++ [true] ++ R⟩ := by
  have h1 : run0 p 1 ⟨0,[],P ++ rep P k ++ S ++ R⟩ =
      some ⟨1,[true,true],[false] ++ rep P k ++ S ++ R⟩ := by rfl
  have h2 := sweepR p 1 [true,true] [false] P Q 2
    (by intro L R; rfl) k [] (S ++ R)
  have h3 : run0 p 13 ⟨1,[true,true] ++ rep Q k,[false] ++ S ++ R⟩ =
      some ⟨4,[true,false,true] ++ rep Q k,[false,true,false,true,true] ++ R⟩ := by rfl
  have h4 := sweepL p 4 [true,false,true] [] Q P 2
    (by intro L R; rfl) k [] ([false,true,false,true,true] ++ R)
  have h5 : run0 p 11 ⟨4,[true,false,true],rep P k ++ [false,true,false,true,true] ++ R⟩ =
      some ⟨0,[],[true,false,true,false,false,true,false] ++ rep P k ++ [false,true,false,true,true] ++ R⟩ := by rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5 ⊢
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show 1+2*k+13+2*k+11=4*k+25 by omega] at H
  have he : [false] ++ rep P k = rep Q k ++ [false] := rotate false [true] k
  have ht : [true,false,true,false,false,true,false] ++ (rep P k ++ ([false,true,false,true,true] ++ R)) =
      P ++ (P ++ (rep Q (k+1) ++ (S ++ ([true] ++ R)))) := by
    have h := congrArg (fun l : List Bool => [true,false,true,false,false,true] ++ l ++ [false,true,false,true,true] ++ R) he
    simpa only [P,Q,S,rep,List.append_assoc,List.cons_append,List.nil_append] using h
  rw [ht] at H
  exact H

def mid (k m : Nat) (R : List Bool) : Z0 :=
  ⟨0,[],P ++ rep P k ++ rep Q m ++ S ++ R⟩

def drainCost (k : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => (4*k+12) + drainCost (k+2) m

theorem drain (k m : Nat) (R : List Bool) :
    run0 p (drainCost k m) (mid k m R) = some (mid (k+2*m) 0 R) := by
  induction m generalizing k with
  | zero => simp [drainCost,run0]
  | succ m ih =>
    have h1 : run0 p (4*k+12) (mid k (m+1) R) = some (mid (k+2) m R) := by
      simpa only [mid,rep,List.append_assoc] using inner k (rep Q m ++ S ++ R)
    have h := join0 h1 (ih (k+2))
    simpa only [drainCost,show k+2+2*m=k+2*(m+1) by omega] using h

theorem returnMap (k : Nat) (R : List Bool) :
    run0 p (4*k+25+drainCost 1 (k+1)) (mid k 0 R) =
      some (mid (2*k+3) 0 (true::R)) := by
  have h1 : run0 p (4*k+25) (mid k 0 R) = some (mid 1 (k+1) (true::R)) := by
    simpa only [mid,rep,List.nil_append,List.append_assoc,List.cons_append] using outer k R
  have H := join0 h1 (drain 1 (k+1) (true::R))
  simpa only [show 1+2*(k+1)=2*k+3 by omega] using H

def index : Nat → Nat
  | 0 => 1
  | n+1 => 2*index n+3

def family (n : Nat) : Z0 := mid (index n) 0 (List.replicate n true)

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 23 (fun n => 4*index n+25+drainCost 1 (index n+1))
    (by decide +kernel) (by intro n; omega)
    (by intro n; simpa only [family,index,List.replicate_succ] using returnMap (index n) (List.replicate n true)) m hm

#print axioms never
def pC : PartialMachine := table [21,6,22,8,11,15,16,23,19,0,14,7]

def PP : List Bool := P ++ P
def QQ : List Bool := Q ++ Q
def SC : List Bool := [false,false,true]

theorem innerC (k : Nat) (R : List Bool) :
    run0 pC (8*k+16) ⟨0,[],PP ++ rep PP k ++ Q ++ R⟩ =
      some ⟨0,[],PP ++ PP ++ rep PP k ++ R⟩ := by
  have h1 : run0 pC 1 ⟨0,[],PP ++ rep PP k ++ Q ++ R⟩ =
      some ⟨1,[true,true],[false,true,false] ++ rep PP k ++ Q ++ R⟩ := by rfl
  have h2 := sweepR pC 1 [true,true] [false,true,false] PP QQ 4
    (by intro L R; rfl) k [] (Q ++ R)
  have h3 : run0 pC 7 ⟨1,[true,true] ++ rep QQ k,[false,true,false] ++ Q ++ R⟩ =
      some ⟨0,[true,false,true,false,true,false,true] ++ rep QQ k,R⟩ := by rfl
  have h4 := sweepL pC 0 [true,false,true,false,true,false,true] [] QQ PP 4
    (by intro L R; rfl) k [] R
  have h5 : run0 pC 8 ⟨0,[true,false,true,false,true,false,true],rep PP k ++ R⟩ =
      some ⟨0,[],PP ++ PP ++ rep PP k ++ R⟩ := by rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5 ⊢
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show 1+4*k+7+4*k+8=8*k+16 by omega] at H
  exact H

theorem repQQ (k : Nat) : rep QQ k = rep Q (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega]
    simp only [rep,ih]
    simp only [QQ,List.append_assoc]

theorem outerC (k : Nat) :
    run0 pC (16*k+49) ⟨0,[],PP ++ rep PP k ++ SC⟩ =
      some ⟨0,[],PP ++ rep Q (2*k+4) ++ SC⟩ := by
  have h1 : run0 pC 1 ⟨0,[],PP ++ rep PP k ++ SC⟩ =
      some ⟨1,[true,true],[false,true,false] ++ rep PP k ++ SC⟩ := by rfl
  have h2 := sweepR pC 1 [true,true] [false,true,false] PP QQ 4
    (by intro L R; rfl) k [] SC
  have h3 : run0 pC 15 ⟨1,[true,true] ++ rep QQ k,[false,true,false] ++ SC⟩ =
      some ⟨5,[true,false,true,false,true] ++ rep QQ k,[false,true,false,true]⟩ := by rfl
  have h4 := sweepL pC 5 [true,false,true,false,true] [] QQ PP 4
    (by intro L R; rfl) k [] [false,true,false,true]
  have h5 : run0 pC 7 ⟨5,[true,false,true,false,true],rep PP k ++ [false,true,false,true]⟩ =
      some ⟨1,[true,true],[false,true,false,true,false] ++ rep PP k ++ [false,true,false,true]⟩ := by rfl
  have h6 := sweepR pC 1 [true,true] [false,true,false,true,false] PP QQ 4
    (by intro L R; rfl) k [] [false,true,false,true]
  have h7 : run0 pC 9 ⟨1,[true,true] ++ rep QQ k,[false,true,false,true,false,false,true,false,true]⟩ =
      some ⟨0,[true,false,true,false,true,false,true,false,true] ++ rep QQ k,[false,true]⟩ := by rfl
  have h8 := sweepL pC 0 [true,false,true,false,true,false,true,false,true] [] QQ PP 4
    (by intro L R; rfl) k [] [false,true]
  have h9 : run0 pC 17 ⟨0,[true,false,true,false,true,false,true,false,true],rep PP k ++ [false,true]⟩ =
      some ⟨0,[],[true,false,true,false,false,true,false,true,false,true,false,true,false] ++ rep PP k ++ [false,true]⟩ := by rfl
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  have H := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6) h7) h8) h9
  rw [show 1+4*k+15+4*k+7+4*k+9+4*k+17=16*k+49 by omega] at H
  have he : [false] ++ rep PP k = rep QQ k ++ [false] := rotate false [true,false,true] k
  have ht : [true,false,true,false,false,true,false,true,false,true,false,true,false] ++ (rep PP k ++ [false,true]) =
      PP ++ (rep Q (2*k+4) ++ SC) := by
    rw [show 2*k+4=2*k+1+1+1+1 by omega]
    have h := congrArg (fun l : List Bool => [true,false,true,false,false,true,false,true,false,true,false,true] ++ l ++ [false,true]) he
    rw [repQQ] at h
    simpa only [PP,P,Q,SC,rep,List.append_assoc,List.cons_append,List.nil_append] using h
  rw [ht] at H
  exact H

def midC (k m : Nat) : Z0 := ⟨0,[],PP ++ rep PP k ++ rep Q m ++ SC⟩
def drainCostC (k : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => (8*k+16) + drainCostC (k+1) m

theorem drainC (k m : Nat) :
    run0 pC (drainCostC k m) (midC k m) = some (midC (k+m) 0) := by
  induction m generalizing k with
  | zero => simp [drainCostC,run0]
  | succ m ih =>
    have h1 : run0 pC (8*k+16) (midC k (m+1)) = some (midC (k+1) m) := by
      simpa only [midC,rep,List.append_assoc] using innerC k (rep Q m ++ SC)
    have h := join0 h1 (ih (k+1))
    simpa only [drainCostC,show k+1+m=k+(m+1) by omega] using h

theorem returnC (k : Nat) :
    run0 pC (16*k+49+drainCostC 0 (2*k+4)) (midC k 0) =
      some (midC (2*k+4) 0) := by
  have h1 : run0 pC (16*k+49) (midC k 0) = some (midC 0 (2*k+4)) := by
    simpa only [midC,rep,List.nil_append,List.append_assoc] using outerC k
  simpa only [Nat.zero_add] using join0 h1 (drainC 0 (2*k+4))

def indexC : Nat → Nat
  | 0 => 2
  | n+1 => 2*indexC n+4

theorem neverC (m : Machine) (hm : compatible pC m) : NeverHalts m :=
  never_of_growth pC (fun n => midC (indexC n) 0) 75
    (fun n => 16*indexC n+49+drainCostC 0 (2*indexC n+4))
    (by decide +kernel) (by intro n; omega)
    (by intro n; exact returnC (indexC n)) m hm

#print axioms neverC
end BB6.Agent23C1LBNested
