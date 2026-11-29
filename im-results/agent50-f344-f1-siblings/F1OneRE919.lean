import SweepPumping
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344F1.OneRE919
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := FAR.fromCodes [7,9,0,24,14,17,18,10,23,12,3,19]
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def D (L R : List Bool) : Z0 := ⟨3,L,R⟩
def A : List Bool := [true,false,false,true,false,false]
def B : List Bool := [true,false,true,false,false,true,true,false]
def W : List Bool := [true,false,true,false,false,true,true,false,true,false,false,true,false,false,true,false,true,false,false,true,true,false]
def P : List Bool := [false,false,false,true,true,true,true,true,true]
def V : List Bool := [false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true]
def Q : List Bool := [false,true,false,true,true,true,true,true,true]
def H : List Bool := [false,false,true,true]
def X : List Bool := [false,true,false,false,true,false,false,true,false,true,false,false,true,true,false,true,false,true,false,false,true,true]
def Y : List Bool := [true,false,true,false,false,true,true]
def T0 : List Bool := [true,true,true,false,true,true]
def T1 : List Bool := [true,false,true,false,false,true,true,true,true]
def T2 : List Bool := [true,false,true,false,false,true,true,false,true,false,false,true,false,false,true,true]
def T3 : List Bool := [true,false,true,false,false,true,true,false,true,false,false,true,false,false,true,false,true,false,false,true,true]
def R0 : List Bool := [true,true]
def R1 : List Bool := [false,true,false,false,true,false,false,true,true]
def R2 : List Bool := [false,true,false,false,true,false,false,true,false,true,false,false,true,true]
def R3 : List Bool := [false,true,false,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,false,true,true]

def blocks (w : List Bool) : Nat → List Bool
 | 0 => []
 | n+1 => w ++ blocks w n

def Exec (s t : Z0) : Prop := ∃ k, 0<k ∧ run0 table k s = some t

theorem exec_of {k s t} (hk : 0<k) (h : run0 table k s = some t) : Exec s t := ⟨k,hk,h⟩
theorem Exec.trans {s t u} (h : Exec s t) (g : Exec t u) : Exec s u := by
 obtain ⟨k,hk,hr⟩ := h
 obtain ⟨j,hj,hs⟩ := g
 exact ⟨k+j,by omega,join0 hr hs⟩

theorem prep (R : List Bool) : Exec (E [] (A++R)) (E [] (B++R)) :=
 exec_of (by decide : 0<14) rfl

theorem enter (R : List Bool) : Exec (E [] (B++R)) (E P R) :=
 exec_of (by decide : 0<8) rfl

theorem forward (L R : List Bool) : Exec (E (P++L) (W++R)) (E (P++V++L) R) :=
 exec_of (by decide : 0<38) rfl

theorem backward (L R : List Bool) : Exec (D (Q++V++L) (H++R)) (D (Q++L) (H++X++R)) :=
 exec_of (by decide : 0<58) rfl

theorem finish (R : List Bool) : Exec (D Q (H++R)) (E [] (A++Y++R)) :=
 exec_of (by decide : 0<13) rfl

theorem turn0 (L : List Bool) : Exec (E (P++L) T0) (D (Q++L) (H++R0)) :=
 exec_of (by decide : 0<18) rfl

theorem turn1 (L : List Bool) : Exec (E (P++L) T1) (D (Q++L) (H++R1)) :=
 exec_of (by decide : 0<52) rfl

theorem turn2 (L : List Bool) : Exec (E (P++L) T2) (D (Q++L) (H++R2)) :=
 exec_of (by decide : 0<84) rfl

theorem turn3 (L : List Bool) : Exec (E (P++L) T3) (D (Q++L) (H++R3)) :=
 exec_of (by decide : 0<104) rfl

theorem forward_all (n : Nat) (L R : List Bool) : Exec (E (P++L) (blocks W (n+1)++R)) (E (P++blocks V (n+1)++L) R) := by
 induction n generalizing L with
 | zero => simpa [blocks] using forward L R
 | succ n ih =>
   have a := forward L (blocks W (n+1)++R)
   have b := ih (V++L)
   have h := a.trans (by simpa only [List.append_assoc] using b)
   -- Repeated blocks commute with one additional copy.
   have commute (w : List Bool) (i : Nat) : blocks w i ++ w = w ++ blocks w i := by
     induction i with
     | zero => simp [blocks]
     | succ i hi => simp only [blocks,List.append_assoc,hi]
   simp only [blocks,List.append_assoc] at h ⊢
   rw [← List.append_assoc (blocks V n) V L,commute V n,List.append_assoc] at h
   exact h

theorem backward_all (n : Nat) (L R : List Bool) : Exec (D (Q++blocks V (n+1)++L) (H++R)) (D (Q++L) (H++blocks X (n+1)++R)) := by
 induction n generalizing R with
 | zero => simpa [blocks] using backward L R
 | succ n ih =>
   have a := backward (blocks V (n+1)++L) R
   have b := ih (X++R)
   have h := a.trans (by simpa only [List.append_assoc] using b)
   have commute (w : List Bool) (i : Nat) : blocks w i ++ w = w ++ blocks w i := by
     induction i with
     | zero => simp [blocks]
     | succ i hi => simp only [blocks,List.append_assoc,hi]
   simp only [blocks,List.append_assoc] at h ⊢
   rw [← List.append_assoc (blocks X n) X R,commute X n,List.append_assoc] at h
   exact h

theorem rotate (n : Nat) : Y ++ blocks X n = blocks W n ++ Y := by
 induction n with
 | zero => simp [blocks]
 | succ n ih =>
   simp only [blocks,← List.append_assoc]
   rw [show Y++X=W++Y by rfl]
   simp only [List.append_assoc,ih]

theorem sweep (n : Nat) (T U : List Bool) (turn : ∀ L, Exec (E (P++L) T) (D (Q++L) (H++U))) : Exec (E [] (A++blocks W n++T)) (E [] (A++blocks W n++Y++U)) := by
 cases n with
 | zero =>
   have c : Exec (E P T) (D Q (H++U)) := by simpa using turn []
   simpa [blocks,List.append_assoc] using (prep T).trans ((enter T).trans (c.trans (finish U)))
 | succ n =>
   have a := (prep (blocks W (n+1)++T)).trans (enter (blocks W (n+1)++T))
   have b : Exec (E P (blocks W (n+1)++T)) (E (P++blocks V (n+1)) T) := by simpa only [List.nil_append,List.append_nil] using forward_all n [] T
   have c := turn (blocks V (n+1))
   have d : Exec (D (Q++blocks V (n+1)) (H++U)) (D Q (H++blocks X (n+1)++U)) := by simpa only [List.append_nil] using backward_all n [] U
   have e := finish (blocks X (n+1)++U)
   have d' : Exec (D (Q++blocks V (n+1)) (H++U)) (D Q (H++(blocks X (n+1)++U))) := by simpa only [List.append_assoc] using d
   have h := a.trans (b.trans (c.trans (d'.trans e)))
   rw [List.append_assoc A Y,← List.append_assoc Y (blocks X (n+1)) U,rotate] at h
   simpa only [List.append_assoc] using h

def seed (n : Nat) : Z0 := E [] (A++blocks W n++T0)

theorem cycle (n : Nat) : Exec (seed n) (seed (n+1)) := by
 have a := sweep n T0 R0 turn0
 have b := sweep n T1 R1 turn1
 have c := sweep n T2 R2 turn2
 have d := sweep n T3 R3 turn3
 rw [List.append_assoc (A++blocks W n) Y R0,show Y++R0=T1 by rfl] at a
 rw [List.append_assoc (A++blocks W n) Y R1,show Y++R1=T2 by rfl] at b
 rw [List.append_assoc (A++blocks W n) Y R2,show Y++R2=T3 by rfl] at c
 rw [List.append_assoc (A++blocks W n) Y R3,show Y++R3=W++T0 by rfl,← List.append_assoc (A++blocks W n) W T0] at d
 have commute (w : List Bool) (i : Nat) : blocks w i ++ w = blocks w (i+1) := by
   induction i with
   | zero => simp [blocks]
   | succ i hi => simp only [blocks,List.append_assoc,hi]
 have h := a.trans (b.trans (c.trans d))
 simpa only [seed,List.append_assoc,← List.append_assoc (blocks W n),commute] using h

theorem first : run0 table 57 ⟨0,[],[]⟩ = some (seed 0) := rfl

theorem live (n : Nat) : ∃ t g, n≤t ∧ run0 table t ⟨0,[],[]⟩ = some (seed g) := by
 induction n with
 | zero => exact ⟨57,0,by decide,first⟩
 | succ n ih =>
   obtain ⟨t,g,ht,hr⟩ := ih
   obtain ⟨k,hk,hk'⟩ := cycle g
   exact ⟨t+k,g+1,by omega,join0 hr hk'⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
 intro n
 obtain ⟨t,g,ht,hr⟩ := live n
 have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (seed g) :=
   (run_project table t start).trans hr
 cases h : BB6Coverage.Agent50Zipper.zrun table t start with
 | none => simp [h] at hz
 | some a =>
   have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start a h
   rw [start_embed] at H
   rw [show t=n+(t-n) by omega,run_append] at H
   cases he : run m n blank with
   | none => simp [he] at H
   | some c => rfl
#print axioms never
end BB6.Agent50F344F1.OneRE919
