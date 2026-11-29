import F1CounterFamily
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344F1.OneLD1339
open BB6Coverage BB6Coverage.Agent31Pump CounterFamily

def table : PartialMachine := FAR.fromCodes [7,9,0,24,14,1,18,15,23,16,9,14]
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def C (L R : List Bool) : Z0 := ⟨2,R.headD false::L,R.tail⟩
def Exec (s t : Z0) : Prop := ∃ k, 0<k ∧ run0 table k s = some t

theorem exec_of {k s t} (hk : 0<k) (h : run0 table k s = some t) : Exec s t := ⟨k,hk,h⟩
theorem Exec.trans {s t u} (h : Exec s t) (g : Exec t u) : Exec s u := by
 obtain ⟨k,hk,hr⟩ := h
 obtain ⟨j,hj,hs⟩ := g
 exact ⟨k+j,by omega,join0 hr hs⟩

def inc : List Bool → List Bool
 | [] => [true]
 | false::R => true::R
 | true::R => false::inc R

def incAt : Nat → List Bool → List Bool
 | 0,R => inc R
 | n+1,[] => false::incAt n []
 | n+1,b::R => b::incAt n R

theorem inc_double (R : List Bool) : inc (inc R) = incAt 1 R := by
 cases R with
 | nil => rfl
 | cons b R => cases b <;> rfl

theorem incAt_double (n : Nat) (R : List Bool) : incAt n (incAt n R) = incAt (n+1) R := by
 induction n generalizing R with
 | zero => exact inc_double R
 | succ n ih =>
   cases R with
   | nil => simp only [incAt,List.cons.injEq,true_and]; exact ih []
   | cons b R => simp only [incAt,List.cons.injEq,true_and]; exact ih R

theorem incAt_power (n : Nat) : incAt n (z n ++ [true]) = z n ++ [false,true] := by
 induction n with
 | zero => rfl
 | succ n ih =>
   simp only [z,List.replicate_succ,List.cons_append,incAt,List.cons.injEq,true_and]
   exact ih

theorem pairs (n : Nat) (L R : List Bool) :
 run0 table (2*n) (C L (o (2*n) ++ R)) = some (C (z (2*n) ++ L) R) := by
 induction n generalizing L with
 | zero => rfl
 | succ n ih =>
   have h : run0 table 2 (C L (true::true::(o (2*n)++R))) = some (C (false::false::L) (o (2*n)++R)) := by cases n <;> cases R <;> rfl
   have H := join0 h (ih (false::false::L))
   rw [show 2*(n+1)=2+2*n by omega]
   have ho : o (2+2*n) = true::true::o (2*n) := by unfold o; rw [rep_add]; rfl
   have hz : z (2*n) ++ false::false::L = z (2+2*n) ++ L := by
     unfold z
     rw [show 2+2*n=2*n+2 by omega,CounterFamily.rep_add,List.append_assoc]
     rfl
   rw [ho]
   rw [hz] at H
   exact H

theorem load (n : Nat) (L S : List Bool) :
 Exec (E (false::L) (false::(o (2*n)++false::S))) (E (z (2*n)++true::L) (two++S)) := by
 have h1 : run0 table 2 (E (false::L) (false::(o (2*n)++false::S))) = some (C (false::true::L) (o (2*n)++false::S)) := by cases n <;> rfl
 have h2 := pairs n (false::true::L) (false::S)
 have h3 : run0 table 2 (C (z (2*n)++false::true::L) (false::S)) = some (E (z (2*n)++true::L) (two++S)) := by
   rw [show z (2*n) ++ false::true::L = false::(z (2*n)++true::L) from rep_cons false (2*n) (true::L)]
   rfl
 exact exec_of (by omega) (join0 (join0 h1 h2) h3)

theorem loadBlank (n : Nat) (S : List Bool) :
 Exec (E [] (false::(o (2*n)++false::S))) (E (z (2*n)++[true]) (two++S)) := by
 have h1 : run0 table 2 (E [] (false::(o (2*n)++false::S))) = some (C [false,true] (o (2*n)++false::S)) := by cases n <;> rfl
 have h2 := pairs n [false,true] (false::S)
 have h3 : run0 table 2 (C (z (2*n)++[false,true]) (false::S)) = some (E (z (2*n)++[true]) (two++S)) := by
   rw [show z (2*n) ++ [false,true] = false::(z (2*n)++[true]) from rep_cons false (2*n) [true]]
   rfl
 exact exec_of (by omega) (join0 (join0 h1 h2) h3)

theorem erase1 (L R : List Bool) : Exec (E (true::L) R) (E L (false::R)) := exec_of (by decide : 0<1) rfl

theorem turnD (L S : List Bool) : Exec ⟨3,true::L,S⟩ (E L (false::inc S)) := by
 induction S generalizing L with
 | nil => exact exec_of (by decide : 0<3) rfl
 | cons b S ih =>
   cases b with
   | false => exact exec_of (by decide : 0<3) rfl
   | true =>
     have h1 : Exec ⟨3,true::L,true::S⟩ ⟨3,true::true::L,S⟩ := exec_of (by decide : 0<1) rfl
     exact h1.trans ((ih (true::L)).trans (erase1 L (false::inc S)))

theorem turn (L S : List Bool) : Exec (E (false::L) (two++S)) (E L (false::false::false::inc S)) := by
 have h1 : Exec (E (false::L) (two++S)) ⟨3,true::L,two++S⟩ := exec_of (by decide : 0<2) rfl
 exact h1.trans (turnD L (two++S))

theorem firstPair (L S : List Bool) :
 Exec (E (false::false::L) (two++S)) (E L (false::(two++false::inc S))) := by
 have h1 := turn (false::L) S
 have h2 := load 0 L (false::inc S)
 exact h1.trans (h2.trans (erase1 L (two++false::inc S)))

def Good (n : Nat) : Prop := ∀ L S : List Bool,
 Exec (E (z (2*(n+1))++true::L) (two++S))
      (E L (false::false::(o (2*(n+1))++false::incAt n S)))

theorem nextPair (n : Nat) (h : Good n) (L T : List Bool) :
 Exec (E (false::false::L) (false::(o (2*(n+1))++false::T)))
      (E L (false::(o (2*(n+2))++false::incAt n T))) := by
 have h1 := load (n+1) (false::L) T
 have h2 := h (false::L) T
 have h3 := load 0 L (o (2*(n+1))++false::incAt n T)
 have h4 := erase1 L (two++(o (2*(n+1))++false::incAt n T))
 have H := h1.trans (h2.trans (h3.trans h4))
 have ho : two++o (2*(n+1)) = o (2*(n+2)) := by
   unfold o
   rw [show 2*(n+2)=2+2*(n+1) by omega,rep_add]; rfl
 rw [← List.append_assoc,ho] at H
 exact H

theorem good (n : Nat) : Good n := by
 induction n using Nat.strongRecOn with
 | ind n ih =>
   intro L S
   have aux (j : Nat) (hj : j≤n) :
       Exec (E (z (2*(n+1))++true::L) (two++S))
            (E (z (2*(n-j))++true::L) (false::(o (2*(j+1))++false::incAt j S))) := by
     induction j with
     | zero =>
       have h := firstPair (z (2*n)++true::L) S
       have hz : z (2*(n+1)) = false::false::z (2*n) := by unfold z; rw [show 2*(n+1)=2+2*n by omega,rep_add]; rfl
       rw [Nat.sub_zero,hz]
       exact h
     | succ j ihj =>
       have h0 := ihj (by omega)
       have hz : z (2*(n-j)) = false::false::z (2*(n-(j+1))) := by
         unfold z; rw [show 2*(n-j)=2+2*(n-(j+1)) by omega,rep_add]; rfl
       have h1 := nextPair j (ih j (by omega)) (z (2*(n-(j+1)))++true::L) (incAt j S)
       rw [incAt_double] at h1
       rw [hz] at h0
       exact h0.trans h1
   have H := aux n (by omega)
   have h2 := erase1 L (false::(o (2*(n+1))++false::incAt n S))
   rw [Nat.sub_self] at H
   exact H.trans h2

def seed (n : Nat) : Z0 := E [] (false::(o (2*(n+1))++z (n+1)++[true]))

theorem seed_return (n : Nat) : Exec (seed n) (seed (n+1)) := by
 have h1 := loadBlank (n+1) (z n++[true])
 have h2 := good n [] (z n++[true])
 have h3 := loadBlank 0 (o (2*(n+1))++false::(z n++[false,true]))
 have h4 := erase1 [] (two++(o (2*(n+1))++false::(z n++[false,true])))
 rw [incAt_power] at h2
 have H := h1.trans (h2.trans (h3.trans h4))
 have hz : z (n+2)++[true] = false::(z n++[false,true]) := by
   unfold z
   rw [show n+2=1+n+1 by omega,rep_add,rep_add,List.append_assoc,List.append_assoc]
   rfl
 have ho : o (2*(n+1+1)) = two++o (2*(n+1)) := by
   unfold o
   rw [show 2*(n+1+1)=2+2*(n+1) by omega,rep_add]; rfl
 rw [← List.append_assoc,← ho,← hz] at H
 simpa only [seed, z,List.replicate_succ,List.cons_append,List.append_assoc] using H

theorem first : run0 table 19 ⟨0,[],[]⟩ = some (seed 0) := rfl

theorem live (n : Nat) : ∃ t g, n≤t ∧ run0 table t ⟨0,[],[]⟩ = some (seed g) := by
 induction n with
 | zero => exact ⟨19,0,by decide,first⟩
 | succ n ih =>
   obtain ⟨t,g,ht,hr⟩ := ih
   obtain ⟨k,hk,hs⟩ := seed_return g
   exact ⟨t+k,g+1,by omega,join0 hr hs⟩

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
end BB6.Agent50F344F1.OneLD1339
