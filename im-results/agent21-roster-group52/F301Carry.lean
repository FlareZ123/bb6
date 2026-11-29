import F301Phase
namespace BB6.Agent21F301
open BB6.RosterMerge

/-- Finite even-phase paths, with the exact sum of primitive clocks. -/
inductive EvenPath : List Bool → List Bool → Nat → List Bool → List Bool → Prop where
 | refl (l t) : EvenPath l t 0 l t
 | step (l t l' t' L T) (n : Nat)
   (h : (evenStep l t).next = phaseCfg false l' t')
   (ht : EvenPath l' t' n L T) : EvenPath l t ((evenStep l t).clock+n) L T

theorem EvenPath.trans {l t l' t' L T : List Bool} {a b : Nat}
 (h : EvenPath l t a l' t') (h' : EvenPath l' t' b L T) : EvenPath l t (a+b) L T := by
 induction h with
 | refl => simpa using h'
 | step l t l' t' L' T' n h ht ih => simpa [Nat.add_assoc] using EvenPath.step l t l' t' L T (n+b) h (ih h')

theorem EvenPath.one {l t l' t' : List Bool} {n : Nat}
 (h : evenStep l t = ⟨n,phaseCfg false l' t'⟩) : EvenPath l t n l' t' := by
 have h' : (evenStep l t).next = phaseCfg false l' t' := by rw [h]
 have h'' := EvenPath.step l t l' t' l' t' 0 h' (EvenPath.refl l' t')
 simpa [h] using h''

theorem EvenPath.run {l t L T : List Bool} {n : Nat} (h : EvenPath l t n L T) :
    runR machine n (phaseCfg false l t) = phaseCfg false L T := by
  induction h with
  | refl => rfl
  | step l t l' t' L T n h ht ih =>
    rw [runR_add, evenStep_run_phase301, h]
    exact ih

def rep (w : List Bool) : Nat → List Bool
 | 0 => []
 | n+1 => w ++ rep w n

theorem rep_add (w : List Bool) (m n : Nat) : rep w (m+n) = rep w m ++ rep w n := by
 induction m with
 | zero => simp [rep]
 | succ m ih => rw [show m+1+n = m+n+1 by omega, rep, ih, rep, List.append_assoc]

def carryWord : Nat → List Bool := rep [false,true,true,true]
def pairWord : Nat → List Bool := rep [false,true]
def frameWord : Nat → List Bool := rep [true,false,false,true]

theorem carry_one (l u : List Bool) : evenStep ([false,true,true,true] ++ l) ([false,false] ++ u) = ⟨16,phaseCfg false l ([false,false,false,true,false,true] ++ u)⟩ := by
 simp [evenStep,evenLeft,evenSweepClock,evenSuffix,splitOnes,clearPush,push,RosterMerge.get]
 rw [leftExit]
 simp [RosterMerge.get]
 rw [leftExit]
 simp [RosterMerge.get]
 rw [leftExit]
 simp [RosterMerge.get,push]

theorem carry_stop (l u : List Bool) : evenStep ([false,false] ++ l) ([false,false] ++ u) = ⟨8,phaseCfg false l ([false,true,false,true] ++ u)⟩ := by
 simp [evenStep,evenLeft,evenSweepClock,evenSuffix,splitOnes,clearPush,push,RosterMerge.get]
 rw [leftExit]
 simp [RosterMerge.get]
 rw [leftExit]
 simp [RosterMerge.get]

theorem carry_overflow (u : List Bool) : evenStep [false,true] ([false,false] ++ u) = ⟨10,phaseCfg false [] ([false,true,false,true,false,true] ++ u)⟩ := by
 simp [evenStep,evenLeft,evenSweepClock,evenSuffix,splitOnes,clearPush,push,RosterMerge.get]
 rw [leftExit]
 simp [RosterMerge.get]
 rw [leftExit]
 simp [RosterMerge.get]
 rw [leftExit]
 simp [RosterMerge.get]

theorem cross_first (l u : List Bool) : evenStep l ([false,true,false] ++ u) = ⟨5,phaseCfg false ([true,false,true] ++ l) u⟩ := by
 simp [evenStep,evenLeft,evenSweepClock,evenSuffix,splitOnes,clearPush,push,RosterMerge.get]

theorem cross_one (l u : List Bool) : evenStep l ([true,false,true,false] ++ u) = ⟨6,phaseCfg false ([true,false,false,true] ++ l) u⟩ := by
 simp [evenStep,evenLeft,evenSweepClock,evenSuffix,splitOnes,clearPush,push,RosterMerge.get]

theorem carry_descent (c : Nat) (l u : List Bool) :
 EvenPath (carryWord c ++ [false,false] ++ l) ([false,false] ++ u) (16*c+8) l (pairWord (2*c+2) ++ u) := by
 induction c generalizing u with
 | zero => simpa [carryWord,pairWord,rep] using EvenPath.one (carry_stop l u)
 | succ c ih =>
   have h := (EvenPath.one (carry_one (carryWord c ++ [false,false] ++ l) u)).trans
     (ih ([false,true,false,true] ++ u))
   rw [show 16*(c+1)+8 = 16+(16*c+8) by omega]
   have hp : pairWord (2*(c+1)+2) = pairWord (2*c+2) ++ [false,true,false,true] := by
     unfold pairWord
     rw [show 2*(c+1)+2 = (2*c+2)+2 by omega, rep_add]
     rfl
   rw [hp]
   simpa [carryWord,rep,List.append_assoc] using h

theorem carry_descent_overflow (c : Nat) (u : List Bool) :
 EvenPath (carryWord c ++ [false,true]) ([false,false] ++ u) (16*c+10) [] (pairWord (2*c+3) ++ u) := by
 induction c generalizing u with
 | zero => simpa [carryWord,pairWord,rep] using EvenPath.one (carry_overflow u)
 | succ c ih =>
   have h := (EvenPath.one (carry_one (carryWord c ++ [false,true]) u)).trans
     (ih ([false,true,false,true] ++ u))
   rw [show 16*(c+1)+10 = 16+(16*c+10) by omega]
   have hp : pairWord (2*(c+1)+3) = pairWord (2*c+3) ++ [false,true,false,true] := by
     unfold pairWord
     rw [show 2*(c+1)+3 = (2*c+3)+2 by omega, rep_add]
     rfl
   rw [hp]
   simpa [carryWord,rep,List.append_assoc] using h

theorem cross_repeat (c : Nat) (l u : List Bool) :
 EvenPath l (true :: (pairWord (2*c) ++ u)) (6*c) (frameWord c ++ l) (true :: u) := by
 induction c generalizing l with
 | zero => simpa [pairWord,frameWord,rep] using EvenPath.refl l (true :: u)
 | succ c ih =>
   have h := (EvenPath.one (cross_one l (true :: (pairWord (2*c) ++ u)))).trans (ih ([true,false,false,true] ++ l))
   rw [show 6*(c+1)=6+6*c by omega]
   have hp : pairWord (2*(c+1)) = [false,true,false,true] ++ pairWord (2*c) := by
     unfold pairWord
     rw [show 2*(c+1)=2+2*c by omega, rep_add]
     rfl
   have hf : frameWord (c+1) = frameWord c ++ [true,false,false,true] := by
     unfold frameWord
     rw [rep_add]
     rfl
   rw [hp,hf]
   simpa [List.append_assoc] using h

theorem cross_pairs (c : Nat) (l u : List Bool) :
 EvenPath l (pairWord (2*c+2) ++ u) (6*c+5) (frameWord c ++ [true,false,true] ++ l) (true :: u) := by
 have h := (EvenPath.one (cross_first l (true :: (pairWord (2*c) ++ u)))).trans (cross_repeat c ([true,false,true] ++ l) u)
 rw [show 6*c+5=5+6*c by omega]
 have hp : pairWord (2*c+2) = [false,true,false,true] ++ pairWord (2*c) := by
   unfold pairWord
   rw [show 2*c+2=2+2*c by omega, rep_add]
   rfl
 rw [hp]
 simpa [List.append_assoc] using h

theorem carry_cross (c : Nat) (l u : List Bool) :
 EvenPath (carryWord c ++ [false,false] ++ l) ([false,false] ++ u) (22*c+13)
   (frameWord c ++ [true,false,true] ++ l) (true :: u) := by
 rw [show 22*c+13=(16*c+8)+(6*c+5) by omega]
 exact (carry_descent c l u).trans (cross_pairs c l u)

theorem carry_cross_overflow (c : Nat) (u : List Bool) :
 EvenPath (carryWord c ++ [false,true]) ([false,false] ++ u) (22*c+15)
   (frameWord c ++ [true,false,true]) (true :: false :: true :: u) := by
 have h := carry_descent_overflow c u
 have hp : pairWord (2*c+3) = pairWord (2*c+2) ++ [false,true] := by
   unfold pairWord
   rw [show 2*c+3=(2*c+2)+1 by omega,rep_add]
   rfl
 rw [hp,List.append_assoc] at h
 have h' := h.trans (cross_pairs c [] ([false,true] ++ u))
 rw [show 22*c+15=(16*c+10)+(6*c+5) by omega]
 simpa using h'

/-- Unbounded binary carry, stopping at a zero digit, transported to the actual
    six-state tape dynamics. The two arbitrary suffixes are unchanged. -/
theorem run_carry_cross_carry301 (c : Nat) (l u : List Bool) :
 runR machine (22*c+13) (phaseCfg false (carryWord c ++ [false,false] ++ l) ([false,false] ++ u)) =
 phaseCfg false (frameWord c ++ [true,false,true] ++ l) (true :: u) :=
 (carry_cross c l u).run

/-- The overflow case preserves the right data, with an extra marker. -/
theorem run_carry_overflow_carry301 (c : Nat) (u : List Bool) :
 runR machine (22*c+15) (phaseCfg false (carryWord c ++ [false,true]) ([false,false] ++ u)) =
 phaseCfg false (frameWord c ++ [true,false,true]) (true :: false :: true :: u) :=
 (carry_cross_overflow c u).run

theorem run_carry_descent_carry301 (c : Nat) (l u : List Bool) :
 runR machine (16*c+8) (phaseCfg false (carryWord c ++ [false,false] ++ l) ([false,false] ++ u)) =
 phaseCfg false l (pairWord (2*c+2) ++ u) :=
 (carry_descent c l u).run

#print axioms run_carry_cross_carry301
#print axioms run_carry_overflow_carry301
#print axioms run_carry_descent_carry301
end BB6.Agent21F301
