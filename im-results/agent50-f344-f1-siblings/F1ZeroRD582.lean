import F1CounterFamily
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344F1.ZeroRD582
open BB6Coverage BB6Coverage.Agent31Pump CounterFamily

def table : PartialMachine := FAR.fromCodes [7,9,0,24,14,18,18,3,23,16,10,13]
def A2 (L R : List Bool) : Z0 := ⟨4,false::L,true::R⟩
def Fret (L R : List Bool) : Z0 := ⟨4,L,R⟩
def seed (n : Nat) (R : List Bool) : Z0 := Fret [] (four ++ z n ++ R)

theorem erase (k : Nat) (L R : List Bool) :
 run0 table k ⟨4,o k ++ L,R⟩ = some ⟨4,L,z k ++ R⟩ := by
 induction k generalizing R with
 | zero => rfl
 | succ k ih =>
   have h : run0 table 1 ⟨4,o (k+1) ++ L,R⟩ = some ⟨4,o k ++ L,false::R⟩ := rfl
   have H := join0 h (ih (false::R))
   have eq : z k ++ false::R = z (k+1) ++ R := rep_cons false k R
   rw [eq] at H
   simpa only [Nat.add_comm 1 k] using H

theorem frame3 (L R : List Bool) :
 run0 table 3 ⟨4,false::L,false::R⟩ = some (Fret L (two ++ R)) := rfl

theorem frame (k : Nat) (L R : List Bool) :
 run0 table ((k+1)+3) (Fret (o (k+1) ++ false::L) R) = some (Fret L (two ++ z k ++ R)) := by
 have h := erase (k+1) (false::L) R
 exact join0 h (frame3 L (z k ++ R))

theorem consume_one (L R : List Bool) : run0 table 3 (A2 L (false::R)) = some (A2 (true::L) R) := rfl

theorem consume (g : Nat) (L R : List Bool) :
 run0 table (3*g) (A2 L (z g ++ R)) = some (A2 (o g ++ L) R) := by
 induction g generalizing L with
 | zero => rfl
 | succ g ih =>
   have h : run0 table 3 (A2 L (z (g+1) ++ R)) = some (A2 (true::L) (z g ++ R)) := rfl
   have H := join0 h (ih (true::L))
   rw [show 3*(g+1)=3+3*g by omega]
   have he : o g ++ true::L = o (g+1) ++ L := rep_cons true g L
   rwa [he] at H

theorem scan_six (L R : List Bool) :
 run0 table 10 (A2 L (six ++ R)) = some (A2 ([true,false,true,true,false,true] ++ L) R) := by cases R <;> rfl

theorem flip0 (L R : List Bool) :
 run0 table 10 (A2 (true::L) (digit0 ++ R)) = some (Fret (true::true::L) (six ++ R)) := rfl

theorem terminal2 (L : List Bool) : run0 table 10 (A2 (true::L) two) = some (Fret (true::true::L) four) := rfl

theorem terminal4 (L : List Bool) : run0 table 22 (A2 (true::L) four) = some (Fret (true::true::L) (digit0 ++ two)) := rfl

theorem carry {R : List Bool} (h : Digits R) (L : List Bool) :
 ∃ k R', 0<k ∧ Digits R' ∧ run0 table k (A2 (true::L) R) = some (Fret (true::true::L) R') := by
 induction h generalizing L with
 | two => exact ⟨10,four,by decide,Digits.four,terminal2 L⟩
 | four => exact ⟨22,digit0++two,by decide,Digits.zero 0 Digits.two,terminal4 L⟩
 | @zero g R h =>
   exact ⟨10,six++z g++R,by decide,Digits.one g h,by simpa only [List.append_assoc] using flip0 L (z g++R)⟩
 | @one g R h ih =>
   have h1 := scan_six (true::L) (z g++R)
   have h2 := consume g ([true,false,true,true,false,true,true]++L) R
   have H12 := join0 h1 h2
   have eq : o g ++ ([true,false,true,true,false,true,true]++L) = true::(o g ++ false::true::true::false::true::true::L) := rep_cons true g _
   rw [eq] at H12
   obtain ⟨k,U,hk,hU,h3⟩ := ih (o g ++ false::true::true::false::true::true::L)
   have H123 := join0 H12 h3
   have h4 := frame (g+1) (true::true::false::true::true::L) U
   have h5 := frame 1 (true::true::L) (two++z (g+1)++U)
   have H := join0 (join0 H123 h4) h5
   refine ⟨10+3*g+k+((g+1+1)+3)+(2+3),digit0++z (g+1)++U,by omega,Digits.zero (g+1) hU,?_⟩
   simpa only [List.append_assoc,digit0,two,z,List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append] using H

theorem seed_entry (n : Nat) (R : List Bool) :
 run0 table 5 (seed n R) = some (A2 [true,false,true] (z n++R)) := by cases n <;> cases R <;> rfl

theorem seed_return {R : List Bool} (h : Digits R) (n : Nat) :
 ∃ k R', 0<k ∧ Digits R' ∧ run0 table k (seed n R) = some (seed (n+1) R') := by
 have h1 := seed_entry n R
 have h2 := consume n [true,false,true] R
 have H12 := join0 h1 h2
 have eq : o n ++ [true,false,true] = true::(o n ++ [false,true]) := rep_cons true n [false,true]
 rw [eq] at H12
 obtain ⟨k,U,hk,hU,h3⟩ := carry h (o n++[false,true])
 have H123 := join0 H12 h3
 have h4 := frame (n+1) [true] U
 have H1234 := join0 H123 h4
 have h5 : run0 table 1 (Fret [true] (two++z (n+1)++U)) = some ⟨4,[],false::(two++z (n+1)++U)⟩ := rfl
 have h6 : run0 table 3 ⟨4,[],false::(two++z (n+1)++U)⟩ = some (seed (n+1) U) := rfl
 exact ⟨5+3*n+k+((n+1+1)+3)+1+3,U,by omega,hU,join0 (join0 H1234 h5) h6⟩

theorem first : run0 table 21 ⟨0,[],[]⟩ = some (seed 0 two) := rfl

theorem live (n : Nat) : ∃ t g R, n≤t ∧ Digits R ∧ run0 table t ⟨0,[],[]⟩ = some (seed g R) := by
 induction n with
 | zero => exact ⟨21,0,two,by decide,Digits.two,first⟩
 | succ n ih =>
   obtain ⟨t,g,R,ht,hR,hr⟩ := ih
   obtain ⟨k,U,hk,hU,hs⟩ := seed_return hR g
   exact ⟨t+k,g+1,U,by omega,hU,join0 hr hs⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
 intro n
 obtain ⟨t,g,R,ht,_,hr⟩ := live n
 have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (seed g R) :=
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
end BB6.Agent50F344F1.ZeroRD582
