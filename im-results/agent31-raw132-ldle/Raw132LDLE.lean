import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6.Agent31Raw132LDLE
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def table (rf : Bool) : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,if rf then 5 else 3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => none
  | 3,false => some (some ⟨false,true,4⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨true,false,4⟩)
  | 5,false => some (some ⟨true,true,2⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none
def live (rf : Bool) (a b : Z0) : Prop := ∃ n, 0 < n ∧ run0 (table rf) n a = some b

theorem trans {rf a b c} (h : live rf a b) (g : live rf b c) : live rf a c := by
  obtain ⟨n,hn,h⟩ := h; obtain ⟨k,hk,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩
def mk (L R : List Bool) : Z0 := ⟨0,R.headD false::L,R.tail⟩
def ones (n : Nat) := List.replicate n true
def zeros (n : Nat) := List.replicate n false

theorem first_shift (rf : Bool) (R : List Bool) :
  live rf (mk [true] (true::R)) (mk [true,false,true] R) := ⟨5,by decide, rfl⟩
theorem shift (rf : Bool) (L R : List Bool) :
  live rf (mk (true::false::L) (true::R)) (mk (true::false::true::L) R) := ⟨5,by decide,rfl⟩
theorem rep_comm (b : Bool) (n : Nat) (L : List Bool) :
    List.replicate n b ++ b::L = b::(List.replicate n b ++ L) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,ih]

theorem shift_many (rf : Bool) (n : Nat) (L R : List Bool) :
  ∃ k, run0 (table rf) k (mk (true::false::L) (ones n ++ R)) = some (mk (true::false::(ones n ++ L)) R) := by
  induction n generalizing L with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih (true::L)
    have h : run0 (table rf) 5 (mk (true::false::L) (true::(ones n ++ R))) = some (mk (true::false::true::L) (ones n ++ R)) := rfl
    refine ⟨5+k,?_⟩
    have hh := join0 h hk
    simpa only [ones,List.replicate_succ,List.cons_append,rep_comm,List.append_assoc] using hh

theorem cross (rf : Bool) (L R : List Bool) :
  live rf (mk (true::false::L) (false::true::true::true::R))
    (mk (true::false::true::true::true::false::L) R) := by
  cases rf
  · exact ⟨8,by decide,rfl⟩
  · exact ⟨6,by decide,rfl⟩

theorem gap4 (rf : Bool) (L R : List Bool) :
  live rf (mk (true::false::L) (false::false::false::false::true::R))
    (mk (true::true::true::false::L) (true::true::true::R)) := ⟨10,by decide,rfl⟩

theorem gap5 (rf : Bool) (L R : List Bool) :
  live rf (mk (true::false::L) (false::false::false::false::false::R))
    (mk (true::true::true::false::L) (true::true::true::R)) := ⟨12,by decide,rfl⟩

theorem gap_blank (rf : Bool) (L : List Bool) (n : Nat) :
  ∃ z, live rf (mk (true::false::L) (zeros n))
    (mk (true::true::true::false::L) (true::true::true::zeros z)) := by
  cases n with
  | zero => exact ⟨0,12,by decide,rfl⟩
  | succ n => cases n with
    | zero => exact ⟨0,12,by decide,rfl⟩
    | succ n => cases n with
      | zero => exact ⟨0,12,by decide,rfl⟩
      | succ n => cases n with
        | zero => exact ⟨0,12,by decide,rfl⟩
        | succ n => cases n with
          | zero => exact ⟨0,12,by decide,rfl⟩
          | succ n => exact ⟨n,12,by decide,rfl⟩

theorem erase (rf : Bool) (n : Nat) (L R : List Bool) :
  run0 (table rf) n ⟨5,ones n ++ L,R⟩ = some ⟨5,L,zeros n ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    change run0 (table rf) n ⟨5,ones n ++ L,false::R⟩ = some ⟨5,L,zeros (n+1) ++ R⟩
    have h := ih (false::R)
    simpa only [zeros,List.replicate_succ,rep_comm,List.cons_append] using h

theorem carry (rf : Bool) (n : Nat) (L R : List Bool) :
  live rf (mk (ones (n+3) ++ false::L) (true::R))
    (mk (true::L) (ones 3 ++ zeros n ++ true::R)) := by
  have h : run0 (table rf) 1 (mk (ones (n+3) ++ false::L) (true::R)) = some ⟨5,ones (n+3) ++ false::L,true::R⟩ := rfl
  have e := erase rf (n+3) (false::L) (true::R)
  have f : run0 (table rf) 11 ⟨5,false::L,zeros (n+3) ++ true::R⟩ = some (mk (true::L) (ones 3 ++ zeros n ++ true::R)) := rfl
  exact ⟨1+(n+3)+11,by omega,join0 (join0 h e) f⟩

theorem carry_bottom (rf : Bool) (n : Nat) (R : List Bool) :
  live rf (mk (ones (n+3)) (true::R))
    (mk [true] (ones 3 ++ zeros n ++ true::R)) := by
  have h : run0 (table rf) 1 (mk (ones (n+3)) (true::R)) = some ⟨5,ones (n+3),true::R⟩ := rfl
  have e := erase rf (n+3) [] (true::R)
  simp only [List.append_nil] at e
  have f : run0 (table rf) 11 ⟨5,[],zeros (n+3) ++ true::R⟩ = some (mk [true] (ones 3 ++ zeros n ++ true::R)) := rfl
  exact ⟨1+(n+3)+11,by omega,join0 (join0 h e) f⟩

def goodRun (l : Nat) : Prop := 3 ≤ l ∧ (l % 5 = 1 ∨ l % 5 = 3)
def goodGap (g : Nat) : Prop := 1 ≤ g ∧ (g % 5 = 1 ∨ g % 5 = 4)
inductive SafeTail : List Bool → Prop
  | blank (z : Nat) : SafeTail (zeros z)
  | next (g l : Nat) (R : List Bool) : goodGap g → goodRun l → SafeTail R →
      SafeTail (zeros g ++ ones l ++ R)
inductive Stack : List Bool → Prop
  | base : Stack (ones 3)
  | push (l : Nat) (L : List Bool) : goodRun l → Stack L → Stack (ones l ++ false::L)
def safe (z : Z0) : Prop := ∃ R, SafeTail R ∧ z = mk [true] (ones 3 ++ R)

theorem carry_stack (rf : Bool) (L : List Bool) (hs : Stack L) (j : Nat) (R : List Bool)
  (hj : goodRun j) (hR : SafeTail R) : ∃ z, live rf (mk (true::L) (ones j ++ R)) z ∧ safe z := by
  induction hs generalizing j R with
  | base =>
    obtain ⟨n,hn⟩ : ∃ n, j = n+3 := ⟨j-3,by unfold goodRun at hj; omega⟩
    subst j
    have h := carry_bottom rf 1 (ones (n+2) ++ R)
    have hh : live rf (mk (true::ones 3) (ones (n+3) ++ R))
      (mk [true] (ones 3 ++ (zeros 1 ++ ones (n+3) ++ R))) := h
    exact ⟨_,hh,_,SafeTail.next 1 (n+3) R (by unfold goodGap; decide) hj hR,rfl⟩
  | push l L hl hL ih =>
    obtain ⟨n,hn⟩ : ∃ n, l = n+3 := ⟨l-3,by unfold goodRun at hl; omega⟩
    obtain ⟨m,hm⟩ : ∃ m, j = m+3 := ⟨j-3,by unfold goodRun at hj; omega⟩
    subst l; subst j
    have h := carry rf (n+1) L (ones (m+2) ++ R)
    have hh : live rf (mk (true::(ones (n+3) ++ false::L)) (ones (m+3) ++ R))
        (mk (true::L) (ones 3 ++ (zeros (n+1) ++ ones (m+3) ++ R))) := by
      simpa only [ones,zeros,List.replicate_succ,List.cons_append,List.append_assoc] using h
    have hg : goodGap (n+1) := by unfold goodRun at hl; unfold goodGap; omega
    obtain ⟨z,hz,hgood⟩ := ih 3 (zeros (n+1) ++ ones (m+3) ++ R) (by unfold goodRun; decide)
      (SafeTail.next (n+1) (m+3) R hg hj hR)
    exact ⟨z,trans hh hz,hgood⟩

theorem live_from_run {rf a b c} (h : live rf a b) {n : Nat} (g : run0 (table rf) n b = some c) : live rf a c := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k+n,by omega,join0 h g⟩

theorem carry_three (rf : Bool) (L R : List Bool) :
    live rf (mk (ones 3 ++ false::L) (ones 3 ++ R))
      (mk (true::L) (ones 6 ++ R)) := carry rf 0 L (ones 2 ++ R)

theorem scan (rf : Bool) (R : List Bool) (hR : SafeTail R) (L : List Bool) (hL : Stack L) :
  ∃ z, live rf (mk (true::false::L) R) z ∧ safe z := by
  induction hR generalizing L with
  | blank n =>
    obtain ⟨m,h⟩ := gap_blank rf L n
    have hc := carry_three rf L (zeros m)
    obtain ⟨z,hz,hs⟩ := carry_stack rf L hL 6 (zeros m) (by unfold goodRun; decide) (.blank m)
    exact ⟨z,trans (trans h hc) hz,hs⟩
  | next g l R hg hl hR ih =>
    by_cases h1 : g=1
    · subst g
      obtain ⟨n,hn⟩ : ∃ n, l = n+3 := ⟨l-3,by unfold goodRun at hl; omega⟩
      subst l
      have h := cross rf L (ones n ++ R)
      obtain ⟨k,hk⟩ := shift_many rf n (ones 3 ++ false::L) R
      have hh := live_from_run h hk
      have hc : live rf (mk (true::false::L) (zeros 1 ++ ones (n+3) ++ R))
        (mk (true::false::(ones (n+3) ++ false::L)) R) := by
        simpa only [ones,zeros,List.replicate_succ,List.append_assoc,List.cons_append,rep_comm,List.replicate_zero,List.nil_append] using hh
      obtain ⟨z,hz,hs⟩ := ih (ones (n+3) ++ false::L) (.push (n+3) L hl hL)
      exact ⟨z,trans hc hz,hs⟩
    · by_cases h4 : g=4
      · subst g
        obtain ⟨n,hn⟩ : ∃ n, l = n+3 := ⟨l-3,by unfold goodRun at hl; omega⟩
        subst l
        have h := gap4 rf L (ones (n+2) ++ R)
        have hc := carry rf 0 L (ones (n+4) ++ R)
        have hh : live rf (mk (true::false::L) (zeros 4 ++ ones (n+3) ++ R))
          (mk (true::L) (ones (n+8) ++ R)) := trans h hc
        have hg' : goodRun (n+8) := by unfold goodRun at hl ⊢; omega
        obtain ⟨z,hz,hs⟩ := carry_stack rf L hL (n+8) R hg' hR
        exact ⟨z,trans hh hz,hs⟩
      · have hg6 : 6 ≤ g := by unfold goodGap at hg; omega
        obtain ⟨n,hn⟩ : ∃ n, g = n+5 := ⟨g-5,by omega⟩
        subst g
        have h := gap5 rf L (zeros n ++ ones l ++ R)
        have hc := carry_three rf L (zeros n ++ ones l ++ R)
        have hh : live rf (mk (true::false::L) (zeros (n+5) ++ ones l ++ R))
          (mk (true::L) (ones 6 ++ (zeros n ++ ones l ++ R))) := trans h hc
        have hg' : goodGap n := by unfold goodGap at hg ⊢; omega
        obtain ⟨z,hz,hs⟩ := carry_stack rf L hL 6 (zeros n ++ ones l ++ R) (by unfold goodRun; decide) (.next n l R hg' hl hR)
        exact ⟨z,trans hh hz,hs⟩

theorem safe_step (rf : Bool) (a : Z0) (ha : safe a) : ∃ z, live rf a z ∧ safe z := by
  obtain ⟨R,hR,rfl⟩ := ha
  have h := first_shift rf (ones 2 ++ R)
  obtain ⟨k,hk⟩ := shift_many rf 2 [true] R
  have hh : live rf (mk [true] (ones 3 ++ R)) (mk (true::false::ones 3) R) := live_from_run h hk
  obtain ⟨z,hz,hs⟩ := scan rf R hR (ones 3) Stack.base
  exact ⟨z,trans hh hz,hs⟩

def entry : Z0 := mk [true] (ones 3 ++ zeros 1 ++ ones 3 ++ zeros 6 ++ ones 6)
theorem first (rf : Bool) : run0 (table rf) 202 ⟨0,[],[]⟩ = some entry := by cases rf <;> decide

theorem entry_safe : safe entry := by
  refine ⟨zeros 1 ++ ones 3 ++ (zeros 6 ++ ones 6 ++ zeros 0),?_,?_⟩
  · exact .next 1 3 _ (by unfold goodGap; decide) (by unfold goodRun; decide) (.next 6 6 _ (by unfold goodGap; decide) (by unfold goodRun; decide) (.blank 0))
  · rfl

theorem arbitrarily_live (rf : Bool) (n : Nat) : ∃ k z, n ≤ k ∧ run0 (table rf) k ⟨0,[],[]⟩ = some z := by
  have h : ∃ k z, n ≤ k ∧ run0 (table rf) k ⟨0,[],[]⟩ = some z ∧ safe z := by
    induction n with
    | zero => exact ⟨202,entry,by omega,first rf,entry_safe⟩
    | succ n ih =>
      obtain ⟨k,z,hk,hr,hs⟩ := ih
      obtain ⟨z',⟨p,hp,hp'⟩,hs'⟩ := safe_step rf z hs
      exact ⟨k+p,z',by omega,join0 hr hp',hs'⟩
  obtain ⟨k,z,hk,hr,_⟩ := h
  exact ⟨k,z,hk,hr⟩
#print axioms first
#print axioms safe_step
#print axioms arbitrarily_live

/-- Every completion of either partial machine is nonhalting. -/
theorem never (rf : Bool) (m : Machine) (hm : compatible (table rf) m) : NeverHalts m := by
  intro n
  obtain ⟨t,z,ht,hr⟩ := arbitrarily_live rf n
  have hz : (zrun (table rf) t start).map project = some z :=
    (run_project (table rf) t start).trans hr
  cases h : zrun (table rf) t start with
  | none => simp [h] at hz
  | some z' =>
    have H := zrun_sound (table rf) m hm t start z' h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem neverRD (m : Machine) (hm : compatible (table false) m) : NeverHalts m := never false m hm
theorem neverRF (m : Machine) (hm : compatible (table true) m) : NeverHalts m := never true m hm
#print axioms never
#print axioms neverRD
#print axioms neverRF
end BB6.Agent31Raw132LDLE
