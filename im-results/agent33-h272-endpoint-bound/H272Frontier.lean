import H272MapSound
import Frontier

namespace H272Frontier
open H272Tape H272RankBound
open BB6Coverage (Machine Config HaltsAfter)
open H272Tape.Q

def state : Q → Fin 6
  | A => 0 | B => 1 | C => 2 | D => 3 | E => 4 | F => 5

def machine : Machine
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => some ⟨false,false,5⟩
  | (1,false) => some ⟨true,true,2⟩
  | (1,true) => some ⟨true,true,0⟩
  | (2,false) => some ⟨false,true,3⟩
  | (2,true) => some ⟨false,true,1⟩
  | (3,false) => some ⟨true,false,4⟩
  | (3,true) => none
  | (4,false) => some ⟨false,false,0⟩
  | (4,true) => some ⟨true,false,4⟩
  | (5,false) => some ⟨true,true,3⟩
  | (5,true) => some ⟨true,false,0⟩

def relative (c : Cfg) (x : Int) : Bool :=
  if 0 ≤ x then c.r x.toNat else c.l (-x-1).toNat

def absolute (c : Cfg) (h : Int) : Config := ⟨state c.q,h,fun x => relative c (x-h)⟩

theorem absolute_right (c : Cfg) (h : Int) (q : Q) (w : Bool) :
    BB6Coverage.applyMove (absolute c h) ⟨w,true,state q⟩ = absolute (right q w c) (h+1) := by
  unfold BB6Coverage.applyMove absolute
  simp only [right,R,ite_true]
  congr 1
  funext x
  unfold relative cons tail
  by_cases hx : x = h
  · subst x
    simp only [ite_true, show h-(h+1) = -1 by omega]
    rfl
  · by_cases hh : h < x
    · have h1 : 0 ≤ x-h := by omega
      have h2 : 0 ≤ x-(h+1) := by omega
      simp only [hx,ite_false,h1,h2,ite_true]
      congr 1
      omega
    · have h1 : ¬ 0 ≤ x-h := by omega
      have h2 : ¬ 0 ≤ x-(h+1) := by omega
      have ht : (-(x-(h+1))-1).toNat = (- (x-h)-1).toNat+1 := by omega
      simp only [hx,ite_false,h1,h2,ht]

theorem absolute_left (c : Cfg) (h : Int) (q : Q) (w : Bool) :
    BB6Coverage.applyMove (absolute c h) ⟨w,false,state q⟩ = absolute (left q w c) (h-1) := by
  unfold BB6Coverage.applyMove absolute
  simp only [left,L]
  congr 1
  funext x
  unfold relative cons tail
  by_cases hx : x = h
  · subst x
    simp only [ite_true, show h-(h-1) = 1 by omega]
    rfl
  · by_cases hh : x < h-1
    · have h1 : ¬ 0 ≤ x-h := by omega
      have h2 : ¬ 0 ≤ x-(h-1) := by omega
      simp only [hx,ite_false,h1,h2]
      congr 1
      omega
    · by_cases he : x = h-1
      · subst x
        have hh : h-1 ≠ h := by omega
        simp only [hh,ite_false, show h-1-h = -1 by omega, show h-1-(h-1) = 0 by omega]
        rfl
      · have h1 : 0 ≤ x-h := by omega
        have h2 : 0 ≤ x-(h-1) := by omega
        have ht : (x-(h-1)).toNat = (x-h).toNat+1 := by omega
        have ht2 : (x-h).toNat = (x-h-1).toNat+1 := by omega
        simp only [hx,ite_false,h1,h2,ite_true,ht]
        rw [ht2]

theorem read_absolute (c : Cfg) (h : Int) : BB6Coverage.readSlot (absolute c h) = (state c.q,c.r 0) := by
  simp [absolute,relative]

theorem step_transport (c : Cfg) (h : Int) :
    (∀ d, step c = some d → ∃ h', BB6Coverage.rawStep machine (absolute c h) = some (absolute d h')) ∧
    (step c = none → BB6Coverage.rawStep machine (absolute c h) = none) := by
  have hr := read_absolute c h
  unfold BB6Coverage.rawStep
  rw [hr]
  cases hq : c.q <;> cases hb : c.r 0 <;>
    simp [step,machine,hq,hb,state]
  · exact ⟨h+1, absolute_right c h B true⟩
  · exact ⟨h-1, absolute_left c h F false⟩
  · exact ⟨h+1, absolute_right c h C true⟩
  · exact ⟨h+1, absolute_right c h A true⟩
  · exact ⟨h+1, absolute_right c h D false⟩
  · exact ⟨h+1, absolute_right c h B false⟩
  · exact ⟨h-1, absolute_left c h E true⟩
  · exact ⟨h-1, absolute_left c h A false⟩
  · exact ⟨h-1, absolute_left c h E true⟩
  · exact ⟨h+1, absolute_right c h D true⟩
  · exact ⟨h-1, absolute_left c h A true⟩

theorem run_add (m : Machine) (n k : Nat) (c : Config) :
    BB6Coverage.run m (n+k) c = (BB6Coverage.run m n c).bind (BB6Coverage.run m k) := by
  induction k with
  | zero => simp [BB6Coverage.run]
  | succ k ih => rw [Nat.add_succ,BB6Coverage.run,ih]; cases BB6Coverage.run m n c <;> rfl

theorem run_transport {n : Nat} {c d : Cfg} (h : Int) (hr : Runs n c d) :
    ∃ h', BB6Coverage.run machine n (absolute c h) = some (absolute d h') := by
  induction n generalizing c h with
  | zero => have he : c = d := Option.some.inj hr; subst d; exact ⟨h,rfl⟩
  | succ n ih =>
    unfold Runs at hr
    rw [H272Tape.run] at hr
    cases hs : step c with
    | none => simp [hs] at hr
    | some e =>
      have htail : Runs n e d := by simpa only [Runs,hs,Option.bind_some] using hr
      obtain ⟨h',hfirst⟩ := (step_transport c h).1 e hs
      obtain ⟨h'',htail'⟩ := ih h' htail
      refine ⟨h'',?_⟩
      rw [show n+1=1+n by omega,run_add]
      simpa [BB6Coverage.run,hfirst] using htail'

theorem blank_eq : absolute blankCfg 0 = BB6Coverage.blank := by
  simp [absolute,blankCfg,R,state,BB6Coverage.blank,relative,blankSide]

theorem bounded_halt (h : ∃ n r, Reach 6 1 haltA (haltA+3) n r) :
    ∃ t, HaltsAfter machine t ∧ t+2 ≤ 2^280 := by
  obtain ⟨t,c,ht,hh,hb⟩ := H272MapSound.bounded_halt_of_endpoint h
  obtain ⟨p,hp⟩ := run_transport 0 ht
  rw [blank_eq] at hp
  exact ⟨t,⟨by simp [hp],by rw [BB6Coverage.run,hp]; exact (step_transport c p).2 hh⟩,hb⟩

#print axioms bounded_halt
end H272Frontier
