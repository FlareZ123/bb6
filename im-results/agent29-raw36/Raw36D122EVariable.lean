import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D122EVariable
open BB6Coverage BB6Coverage.Agent31Pump

/-- Two D122 residual tables differing only at F0 (0LB or 0LF). -/
def p (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => none
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨false,false,if v then 5 else 1⟩)
  | 5,true => some (some ⟨false,true,1⟩)
  | _,_ => none

def root (R : List Bool) : Z0 := ⟨4,[false,true,true],R⟩
def enc : List Bool → List Bool
  | [] => [false]
  | b::ds => false::false::b::b::enc ds

def even (ds : List Bool) : Z0 := root (enc ds)
def tailR : Option (List Bool) → List Bool
  | none => []
  | some ds => false::enc ds

def odd (k : Nat) (ds : Option (List Bool)) : Z0 :=
  root (rep [true,true] (2*k+1)++false::tailR ds)

def Dscan (k : Nat) (b : Bool) (R : List Bool) : Z0 :=
  ⟨3,b::(rep [false,true] (2*k+2)++[true]),R⟩
def scan (k : Nat) : List Bool → Z0
  | [] => Dscan k false []
  | b::ds => Dscan k b (b::enc ds)

theorem pair_comm (b : Bool) (n : Nat) (R : List Bool) :
    rep [b,b] n++b::R = b::(rep [b,b] n++R) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep,List.cons_append,List.nil_append,ih]

theorem even_entry (v : Bool) (ds : List Bool) :
    run0 (p v) 7 (even ds) = some (scan 0 ds) := by cases v <;> cases ds <;> rfl

theorem scan_carry (v : Bool) (k : Nat) (ds : List Bool) :
    run0 (p v) 6 (scan k (true::ds)) = some (scan (k+1) ds) := by cases v <;> cases ds <;> rfl

theorem e_one (v : Bool) (L R : List Bool) :
    run0 (p v) 4 ⟨4,[false,true,false,true]++L,R⟩ =
      some ⟨4,[false,true]++L,[true,true]++R⟩ := by cases v <;> rfl

theorem scan_reset (v : Bool) (k : Nat) (R : List Bool) :
    run0 (p v) (3+4*(2*k+1)) (Dscan k false R) =
      some (root (rep [true,true] (2*k+1)++false::R)) := by
  have h0 : run0 (p v) 3 (Dscan k false R) =
      some ⟨4,[false,true]++rep [false,true] (2*k+1)++[true],false::R⟩ := by cases v <;> rfl
  have h1 := sweepL (p v) 4 [false,true] [] [false,true] [true,true] 4
    (e_one v) (2*k+1) [true] (false::R)
  exact join0 h0 h1

theorem scan_return (v : Bool) (k : Nat) (ds : List Bool) :
    ∃ t k' ds', 0 < t ∧ run0 (p v) t (scan k ds) = some (odd k' ds') := by
  induction ds generalizing k with
  | nil => exact ⟨_,k,none,by omega,scan_reset v k []⟩
  | cons b ds ih =>
    cases b with
    | false => exact ⟨_,k,some ds,by omega,scan_reset v k (false::enc ds)⟩
    | true =>
      obtain ⟨t,k',ds',ht,h⟩ := ih (k+1)
      exact ⟨6+t,k',ds',by omega,join0 (scan_carry v k ds) h⟩

theorem even_return (v : Bool) (ds : List Bool) :
    ∃ t k ds', 0 < t ∧ run0 (p v) t (even ds) = some (odd k ds') := by
  obtain ⟨t,k,ds',ht,h⟩ := scan_return v 0 ds
  exact ⟨7+t,k,ds',by omega,join0 (even_entry v ds) h⟩

def Bscan (j : Nat) (b : Bool) (R : List Bool) : Z0 :=
  ⟨1,b::(rep [false,false] j++[false,true,true]),R⟩

theorem b_one (v : Bool) (L R : List Bool) :
    run0 (p v) 2 ⟨1,true::L,[true,true]++R⟩ =
      some ⟨1,[true,false,false]++L,R⟩ := by cases v <;> rfl

theorem odd_entry (v : Bool) (k : Nat) (ds : Option (List Bool)) :
    run0 (p v) (5+2*(2*k)+2) (odd k ds) =
      some (Bscan (2*k+1) false (tailR ds)) := by
  have h0 : run0 (p v) 5 (odd k ds) =
      some (Bscan 0 true (rep [true,true] (2*k)++true::false::tailR ds)) := by
    unfold odd
    change run0 (p v) 5 (root (true::true::(rep [true,true] (2*k)++false::tailR ds))) = _
    rw [← pair_comm true (2*k) (false::tailR ds)]
    cases v <;> rfl
  have h1 := sweepR (p v) 1 [true] [] [true,true] [false,false] 2
    (b_one v) (2*k) [false,true,true] (true::false::tailR ds)
  have h1' : run0 (p v) (2*(2*k))
      (Bscan 0 true (rep [true,true] (2*k)++true::false::tailR ds)) =
      some (Bscan (2*k) true (true::false::tailR ds)) := by
    simpa only [Bscan,rep,List.nil_append,List.cons_append] using h1
  have h2 : run0 (p v) 2 (Bscan (2*k) true (true::false::tailR ds)) =
      some (Bscan (2*k+1) false (tailR ds)) := by cases v <;> rfl
  exact join0 (join0 h0 h1') h2

theorem b_exit (v : Bool) (j : Nat) (ds : Option (List Bool)) :
    run0 (p v) 7 (Bscan j false (tailR ds)) =
      some ⟨3,rep [false,false] j++[false,true,true],true::true::enc (ds.getD [])⟩ := by
  cases v <;> cases ds with
  | none => rfl
  | some ds => cases ds <;> rfl

theorem d_one (v : Bool) (L R : List Bool) :
    run0 (p v) 2 ⟨3,[false,false]++L,R⟩ =
      some ⟨3,L,[false,false]++R⟩ := by cases v <;> rfl

theorem d_reset (v : Bool) (j : Nat) (R : List Bool) :
    run0 (p v) (2*j+2) ⟨3,rep [false,false] j++[false,true,true],true::true::R⟩ =
      some (root (rep [false,false] j++true::true::R)) := by
  have h := sweepL (p v) 3 [] [] [false,false] [false,false] 2
    (d_one v) j [false,true,true] (true::true::R)
  have h' : run0 (p v) (2*j) ⟨3,rep [false,false] j++[false,true,true],true::true::R⟩ =
      some ⟨3,[false,true,true],rep [false,false] j++true::true::R⟩ := by
    simpa only [List.nil_append] using h
  have e : run0 (p v) 2 ⟨3,[false,true,true],rep [false,false] j++true::true::R⟩ =
      some (root (rep [false,false] j++true::true::R)) := by cases v <;> rfl
  exact join0 h' e

theorem enc_reset (k : Nat) (ds : List Bool) :
    rep [false,false] (2*k+1)++true::true::enc ds =
      enc (List.replicate k false++true::ds) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,enc]
    change false::false::false::false::(rep [false,false] (2*k+1)++true::true::enc ds) = _
    rw [ih]

theorem odd_return (v : Bool) (k : Nat) (ds : Option (List Bool)) :
    ∃ t, 0 < t ∧ run0 (p v) t (odd k ds) =
      some (even (List.replicate k false++true::ds.getD [])) := by
  have h := join0 (join0 (odd_entry v k ds) (b_exit v (2*k+1) ds))
    (d_reset v (2*k+1) (enc (ds.getD [])))
  exact ⟨(5+2*(2*k)+2)+7+(2*(2*k+1)+2),by omega,by simpa only [enc_reset,even] using h⟩

inductive Phase : Z0 → Prop where
  | even (ds) : Phase (BB6.Agent29D122EVariable.even ds)
  | odd (k ds) : Phase (BB6.Agent29D122EVariable.odd k ds)

theorem closed (v : Bool) {z : Z0} (hz : Phase z) :
    ∃ t z', 0 < t ∧ run0 (p v) t z = some z' ∧ Phase z' := by
  cases hz with
  | even ds =>
    obtain ⟨t,k,ds',ht,h⟩ := even_return v ds
    exact ⟨t,_,ht,h,Phase.odd k ds'⟩
  | odd k ds =>
    obtain ⟨t,ht,h⟩ := odd_return v k ds
    exact ⟨t,_,ht,h,Phase.even _⟩

theorem entry (v : Bool) : run0 (p v) 20 ⟨0,[],[]⟩ = some (odd 0 none) := by cases v <;> rfl

theorem arbitrary (v : Bool) (n : Nat) :
    ∃ t z, n ≤ t ∧ run0 (p v) t ⟨0,[],[]⟩ = some z ∧ Phase z := by
  induction n with
  | zero => exact ⟨20,_,by omega,entry v,Phase.odd 0 none⟩
  | succ n ih =>
    obtain ⟨t,z,ht,h,hz⟩ := ih
    obtain ⟨u,z',hu,g,hz'⟩ := closed v hz
    exact ⟨t+u,z',by omega,join0 h g,hz'⟩

theorem never (v : Bool) (m : Machine) (hm : compatible (p v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,z,ht,h,_⟩ := arbitrary v n
  have hz : (Agent50Zipper.zrun (p v) t start).map project = some z :=
    (run_project (p v) t start).trans h
  cases he : Agent50Zipper.zrun (p v) t start with
  | none => simp [he] at hz
  | some w =>
    have H := Agent50Zipper.zrun_sound (p v) m hm t start w he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he' : run m n blank with
    | none => simp [he'] at H
    | some c => rfl

namespace LB
def table := p false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D122EVariable.never false m hm
end LB
namespace LF
def table := p true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D122EVariable.never true m hm
end LF
#print axioms LB.never
#print axioms LF.never
end BB6.Agent29D122EVariable
