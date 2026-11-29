import SweepPumping
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344F1.CounterFamily
open BB6Coverage BB6Coverage.Agent31Pump

def table (code : Nat) : PartialMachine := FAR.fromCodes [7,9,0,24,14,15,18,3,23,16,14,code]
variable {code : Nat}
def z (n : Nat) := List.replicate n false
def o (n : Nat) := List.replicate n true
def two : List Bool := [true,true]
def four : List Bool := [true,true,true,true]
def six : List Bool := [true,true,true,true,true,true]
def digit0 : List Bool := [true,true,false,true,true]
inductive Digits : List Bool → Prop where
 | two : Digits two
 | four : Digits four
 | zero (g : Nat) {R : List Bool} : Digits R → Digits (digit0 ++ z g ++ R)
 | one (g : Nat) {R : List Bool} : Digits R → Digits (six ++ z g ++ R)

def A2 (L R : List Bool) : Z0 := ⟨0,true::L,true::R⟩
def Fret (L R : List Bool) : Z0 := ⟨4,L,false::R⟩
def seed (n : Nat) (R : List Bool) : Z0 := Fret [] (four ++ z n ++ R)

theorem rep_add (a : Bool) (m n : Nat) : List.replicate (m+n) a = List.replicate m a ++ List.replicate n a := by
 induction m with
 | zero => simp
 | succ m ih =>
   rw [show m+1+n=m+n+1 by omega]
   simp only [List.replicate_succ,List.cons_append,ih]

theorem rep_cons (a : Bool) (n : Nat) (L : List Bool) : List.replicate n a ++ a::L = a::List.replicate n a ++ L := by
 induction n with
 | zero => rfl
 | succ n ih => simp only [List.replicate_succ,List.cons_append,ih]

theorem erase (k : Nat) (L R : List Bool) :
 run0 (table code) k ⟨4,o k ++ L,R⟩ = some ⟨4,L,z k ++ R⟩ := by
 induction k generalizing R with
 | zero => rfl
 | succ k ih =>
   have h : run0 (table code) 1 ⟨4,o (k+1) ++ L,R⟩ = some ⟨4,o k ++ L,false::R⟩ := rfl
   have H := join0 h (ih (false::R))
   have eq : z k ++ false::R = z (k+1) ++ R := by
     exact rep_cons false k R
   rw [eq] at H
   simpa only [Nat.add_comm 1 k] using H

theorem frame7 (L R : List Bool) :
 run0 (table code) 7 ⟨4,false::L,false::false::R⟩ = some (Fret L (two ++ R)) := rfl

theorem frame (k : Nat) (L R : List Bool) :
 run0 (table code) ((k+1)+7) (Fret (o (k+1) ++ false::L) R) = some (Fret L (two ++ z k ++ R)) := by
 have h := erase (code := code) (k+1) (false::L) (false::R)
 have he : z (k+1) ++ false::R = false::false::(z k ++ R) := by
   simp only [z,List.replicate_succ,List.cons_append]
   rw [rep_cons false k R]
   rfl
 have h' : run0 (table code) (k+1) (Fret (o (k+1) ++ false::L) R) = some ⟨4,false::L,false::false::(z k ++ R)⟩ := by
   rw [← he]; exact h
 simpa only [List.append_assoc] using join0 h' (frame7 (code := code) L (z k ++ R))

theorem consume_one (L R : List Bool) : run0 (table code) 7 (A2 L (false::R)) = some (A2 (true::L) R) := rfl

theorem consume (g : Nat) (L R : List Bool) :
 run0 (table code) (7*g) (A2 L (z g ++ R)) = some (A2 (o g ++ L) R) := by
 induction g generalizing L with
 | zero => rfl
 | succ g ih =>
   have h : run0 (table code) 7 (A2 L (z (g+1) ++ R)) = some (A2 (true::L) (z g ++ R)) := rfl
   have H := join0 h (ih (true::L))
   rw [show 7*(g+1)=7+7*g by omega]
   have he : o g ++ true::L = o (g+1) ++ L := by
     unfold o
     exact rep_cons true g L
   rwa [he] at H

theorem scan_six (L R : List Bool) :
 run0 (table code) 6 (A2 L (six ++ R)) = some (A2 ([true,true,false,true,true,false] ++ L) R) := by cases R <;> rfl

theorem flip0 (L R : List Bool) :
 run0 (table code) 15 (A2 (true::L) (digit0 ++ R)) = some (Fret (true::L) (six ++ R)) := rfl

theorem terminal2 (L : List Bool) : run0 (table code) 15 (A2 (true::L) two) = some (Fret (true::L) four) := rfl

theorem terminal4start (L : List Bool) :
 run0 (table code) 12 (A2 (true::L) four) = some (Fret ([true,false,true,true,false,true] ++ L) two) := rfl

theorem carry {R : List Bool} (h : Digits R) (L : List Bool) :
 ∃ k R', 0<k ∧ Digits R' ∧ run0 (table code) k (A2 (true::L) R) = some (Fret (true::L) R') := by
 induction h generalizing L with
 | two => exact ⟨15,four,by decide,Digits.four,terminal2 (code := code) L⟩
 | four =>
   have h1 := terminal4start (code := code) L
   have h2 := frame (code := code) 0 (true::true::false::true::L) two
   have h3 := frame (code := code) 1 (true::L) (two ++ z 0 ++ two)
   have H := join0 (join0 h1 h2) h3
   exact ⟨12+(1+7)+(2+7),digit0++z 0++two,by decide,Digits.zero 0 Digits.two,H⟩
 | @zero g R h =>
   exact ⟨15,six++z g++R,by decide,Digits.one g h,by simpa only [List.append_assoc] using flip0 (code := code) L (z g++R)⟩
 | @one g R h ih =>
   have h1 := scan_six (code := code) (true::L) (z g++R)
   have h2 := consume (code := code) g ([true,true,false,true,true,false,true]++L) R
   have H12 := join0 h1 h2
   have eq : o g ++ ([true,true,false,true,true,false,true]++L) = true::(o (g+1) ++ false::true::true::false::true::L) := by
     change List.replicate g true ++ true::true::false::true::true::false::true::L = true::(List.replicate (g+1) true ++ false::true::true::false::true::L)
     exact (rep_cons true g (true::false::true::true::false::true::L)).trans (congrArg (List.cons true) (rep_cons true g (false::true::true::false::true::L)))
   rw [eq] at H12
   obtain ⟨k,U,hk,hU,h3⟩ := ih (o (g+1) ++ false::true::true::false::true::L)
   have H123 := join0 H12 h3
   have h4 := frame (code := code) (g+1) (true::true::false::true::L) U
   have h5 := frame (code := code) 1 (true::L) (two++z (g+1)++U)
   have H := join0 (join0 H123 h4) h5
   refine ⟨6+7*g+k+((g+1+1)+7)+(2+7),digit0++z (g+1)++U,by omega,Digits.zero (g+1) hU,?_⟩
   simpa only [List.append_assoc,digit0,two,z,List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append] using H

theorem seed_entry (n : Nat) (R : List Bool) :
 run0 (table code) 6 (seed n R) = some (A2 [true,true,false,true] (z n++R)) := by cases n <;> cases R <;> rfl

theorem seed_return {R : List Bool} (h : Digits R) (n : Nat) :
 ∃ k R', 0<k ∧ Digits R' ∧ run0 (table code) k (seed n R) = some (seed (n+1) R') := by
 have h1 := seed_entry (code := code) n R
 have h2 := consume (code := code) n [true,true,false,true] R
 have H12 := join0 h1 h2
 have eq : o n ++ [true,true,false,true] = true::(o (n+1) ++ [false,true]) := by
   change List.replicate n true ++ true::true::false::true::[] = true::(List.replicate (n+1) true ++ [false,true])
   exact (rep_cons true n [true,false,true]).trans (congrArg (List.cons true) (rep_cons true n [false,true]))
 rw [eq] at H12
 obtain ⟨k,U,hk,hU,h3⟩ := carry (code := code) h (o (n+1)++[false,true])
 have H123 := join0 H12 h3
 have h4 := frame (code := code) (n+1) [true] U
 have H1234 := join0 H123 h4
 have h5 : run0 (table code) 1 (Fret [true] (two++z (n+1)++U)) = some ⟨4,[],false::false::(two++z (n+1)++U)⟩ := rfl
 have h6 : run0 (table code) 7 ⟨4,[],false::false::(two++z (n+1)++U)⟩ = some (seed (n+1) U) := rfl
 exact ⟨6+7*n+k+((n+1+1)+7)+1+7,U,by omega,hU,join0 (join0 H1234 h5) h6⟩

theorem live (entry : ∃ t g R, Digits R ∧ run0 (table code) t ⟨0,[],[]⟩ = some (seed g R)) (n : Nat) : ∃ t g R, n≤t ∧ Digits R ∧ run0 (table code) t ⟨0,[],[]⟩ = some (seed g R) := by
 induction n with
 | zero =>
   obtain ⟨t,g,R,hR,hr⟩ := entry
   exact ⟨t,g,R,by omega,hR,hr⟩
 | succ n ih =>
   obtain ⟨t,g,R,ht,hR,hr⟩ := ih
   obtain ⟨k,U,hk,hU,hs⟩ := seed_return (code := code) hR g
   exact ⟨t+k,g+1,U,by omega,hU,join0 hr hs⟩

theorem never (entry : ∃ t g R, Digits R ∧ run0 (table code) t ⟨0,[],[]⟩ = some (seed g R)) (m : Machine) (hm : compatible (table code) m) : NeverHalts m := by
 intro n
 obtain ⟨t,g,R,ht,_,hr⟩ := live entry n
 have hz : (BB6Coverage.Agent50Zipper.zrun (table code) t start).map project = some (seed g R) :=
   (run_project (table code) t start).trans hr
 cases h : BB6Coverage.Agent50Zipper.zrun (table code) t start with
 | none => simp [h] at hz
 | some a =>
   have H := BB6Coverage.Agent50Zipper.zrun_sound (table code) m hm t start a h
   rw [start_embed] at H
   rw [show t=n+(t-n) by omega,run_append] at H
   cases he : run m n blank with
   | none => simp [he] at H
   | some c => rfl
/-- Four exact blank entries, all using the same parametric recurrence. -/
theorem entry8 : ∃ t g R, Digits R ∧ run0 (table 8) t ⟨0,[],[]⟩ = some (seed g R) :=
 ⟨38,0,two,Digits.two,rfl⟩
theorem entry16 : ∃ t g R, Digits R ∧ run0 (table 16) t ⟨0,[],[]⟩ = some (seed g R) :=
 ⟨41,0,two,Digits.two,rfl⟩
theorem entry18 : ∃ t g R, Digits R ∧ run0 (table 18) t ⟨0,[],[]⟩ = some (seed g R) :=
 ⟨36,0,two,Digits.two,rfl⟩
theorem entry19 : ∃ t g R, Digits R ∧ run0 (table 19) t ⟨0,[],[]⟩ = some (seed g R) :=
 ⟨45,0,two,Digits.two,rfl⟩
theorem never8 (m : Machine) (hm : compatible (table 8) m) : NeverHalts m := never entry8 m hm
theorem never16 (m : Machine) (hm : compatible (table 16) m) : NeverHalts m := never entry16 m hm
theorem never18 (m : Machine) (hm : compatible (table 18) m) : NeverHalts m := never entry18 m hm
theorem never19 (m : Machine) (hm : compatible (table 19) m) : NeverHalts m := never entry19 m hm
#print axioms never
#print axioms never19
end BB6.Agent50F344F1.CounterFamily
