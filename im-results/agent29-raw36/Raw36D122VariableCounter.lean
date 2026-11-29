import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D122VariableCounter
open BB6Coverage BB6Coverage.Agent31Pump

/-- 1RB1LD_1RC0RB_0RD---_0LD1RE_1LA0RF_1RC1LA. -/
def p : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => none
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,true,2⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

def A (R : List Bool) : Z0 := ⟨0,[false,true],R⟩
def enc : List Bool → List Bool
  | [] => [false]
  | b::ds => false::false::b::b::enc ds

def even (ds : List Bool) : Z0 := A (true::enc ds)
def tail : Option (List Bool) → List Bool
  | none => [false]
  | some ds => false::false::enc ds

def odd (k : Nat) (ds : Option (List Bool)) : Z0 :=
  A (true::(rep [true,true] (2*k+1)++tail ds))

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

theorem even_entry (ds : List Bool) : run0 p 4 (even ds) = some (scan 0 ds) := by
  cases ds <;> rfl

theorem scan_carry (k : Nat) (ds : List Bool) :
    run0 p 4 (scan k (true::ds)) = some (scan (k+1) ds) := by
  cases ds <;> rfl

theorem a_sweep_one (L R : List Bool) :
    run0 p 4 ⟨0,[true,false,true]++L,R⟩ = some ⟨0,true::L,[true,true]++R⟩ := by
  rfl

theorem a_finish (R : List Bool) :
    run0 p 4 ⟨0,[true,true],true::R⟩ = some (A (true::R)) := by rfl

theorem scan_reset (k : Nat) (R : List Bool) :
    run0 p (4+4*(2*k+1)+4) (Dscan k false R) =
      some (A (true::(rep [true,true] (2*k+1)++false::R))) := by
  have h0 : run0 p 4 (Dscan k false R) =
      some ⟨0,true::(rep [false,true] (2*k+1)++[true]),true::false::R⟩ := by rfl
  have h1 := sweepL p 0 [true] [] [false,true] [true,true] 4
    (by intro L R; exact a_sweep_one L R) (2*k+1) [true] (true::false::R)
  have h1' : run0 p (4*(2*k+1))
      ⟨0,true::(rep [false,true] (2*k+1)++[true]),true::false::R⟩ =
      some ⟨0,[true,true],true::(rep [true,true] (2*k+1)++false::R)⟩ := by
    simpa only [List.cons_append,List.nil_append,pair_comm] using h1
  exact join0 (join0 h0 h1') (a_finish (rep [true,true] (2*k+1)++false::R))

theorem scan_return (k : Nat) (ds : List Bool) :
    ∃ t k' ds', 0 < t ∧ run0 p t (scan k ds) = some (odd k' ds') := by
  induction ds generalizing k with
  | nil => exact ⟨_,k,none,by omega,scan_reset k []⟩
  | cons b ds ih =>
    cases b with
    | false => exact ⟨_,k,some ds,by omega,scan_reset k (false::enc ds)⟩
    | true =>
      obtain ⟨t,k',ds',ht,h⟩ := ih (k+1)
      exact ⟨4+t,k',ds',by omega,join0 (scan_carry k ds) h⟩

theorem even_return (ds : List Bool) :
    ∃ t k ds', 0 < t ∧ run0 p t (even ds) = some (odd k ds') := by
  obtain ⟨t,k,ds',ht,h⟩ := scan_return 0 ds
  exact ⟨4+t,k,ds',by omega,join0 (even_entry ds) h⟩

def Bscan (j : Nat) (R : List Bool) : Z0 :=
  ⟨1,true::(rep [false,false] j++[true,true]),R⟩

def Dpost (j : Nat) (R : List Bool) : Z0 :=
  ⟨3,[false,false,true,false]++rep [false,false] j++[true,true],R⟩

theorem b_one (L R : List Bool) :
    run0 p 2 ⟨1,true::L,[true,true]++R⟩ = some ⟨1,[true,false,false]++L,R⟩ := by rfl

theorem odd_entry (k : Nat) (ds : Option (List Bool)) :
    run0 p (1+2*(2*k+1)) (odd k ds) = some (Bscan (2*k+1) (tail ds)) := by
  have h0 : run0 p 1 (odd k ds) =
      some ⟨1,[true,true,true],rep [true,true] (2*k+1)++tail ds⟩ := by rfl
  have h1 := sweepR p 1 [true] [] [true,true] [false,false] 2
    (by intro L R; exact b_one L R) (2*k+1) [true,true] (tail ds)
  exact join0 h0 (by simpa only [Bscan,List.cons_append,List.nil_append] using h1)

theorem b_exit (j : Nat) (ds : Option (List Bool)) :
    run0 p 3 (Bscan j (tail ds)) = some (Dpost j (enc (ds.getD [])).tail) := by
  cases ds with
  | none => rfl
  | some ds => cases ds <;> rfl

theorem d_one (L R : List Bool) :
    run0 p 2 ⟨3,[false,false]++L,R⟩ = some ⟨3,L,[false,false]++R⟩ := by rfl

theorem d_post_reset (j : Nat) (R : List Bool) :
    run0 p (6+2*j+2+4) (Dpost j R) =
      some (A (true::(rep [false,false] j++true::true::false::R))) := by
  have h0 : run0 p 6 (Dpost j R) =
      some ⟨3,rep [false,false] j++[true,true],[false,true,true,false]++R⟩ := by rfl
  have h1 := sweepL p 3 [] [] [false,false] [false,false] 2
    (by intro L R; exact d_one L R) j [true,true] ([false,true,true,false]++R)
  have h1' : run0 p (2*j)
      ⟨3,rep [false,false] j++[true,true],[false,true,true,false]++R⟩ =
      some ⟨3,[true,true],false::(rep [false,false] j++true::true::false::R)⟩ := by
    simpa only [List.nil_append,List.cons_append,pair_comm] using h1
  have h2 : run0 p 2 ⟨3,[true,true],false::(rep [false,false] j++true::true::false::R)⟩ =
      some ⟨0,[true,true],true::(rep [false,false] j++true::true::false::R)⟩ := by rfl
  exact join0 (join0 (join0 h0 h1') h2) (a_finish (rep [false,false] j++true::true::false::R))

theorem enc_head (ds : List Bool) : false::(enc ds).tail = enc ds := by cases ds <;> rfl

theorem enc_odd_reset (k : Nat) (ds : List Bool) :
    rep [false,false] (2*k+1)++true::true::false::(enc ds).tail =
      enc (List.replicate k false++true::ds) := by
  rw [enc_head]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,enc]
    change false::false::false::false::(rep [false,false] (2*k+1)++true::true::enc ds) = _
    rw [ih]

theorem odd_return (k : Nat) (ds : Option (List Bool)) :
    run0 p (16+4*(2*k+1)) (odd k ds) =
      some (even (List.replicate k false++true::ds.getD [])) := by
  have h := join0 (join0 (odd_entry k ds) (b_exit (2*k+1) ds))
    (d_post_reset (2*k+1) (enc (ds.getD [])).tail)
  rw [show 16+4*(2*k+1)=(1+2*(2*k+1))+3+(6+2*(2*k+1)+2+4) by omega]
  simpa only [enc_odd_reset,even] using h

inductive Phase : Z0 → Prop where
  | even (ds) : Phase (BB6.Agent29D122VariableCounter.even ds)
  | odd (k ds) : Phase (BB6.Agent29D122VariableCounter.odd k ds)

theorem closed {z : Z0} (hz : Phase z) :
    ∃ t z', 0 < t ∧ run0 p t z = some z' ∧ Phase z' := by
  cases hz with
  | even ds =>
    obtain ⟨t,k,ds',ht,h⟩ := even_return ds
    exact ⟨t,_,ht,h,Phase.odd k ds'⟩
  | odd k ds => exact ⟨_,_,by omega,odd_return k ds,Phase.even _⟩

theorem entry : run0 p 11 ⟨0,[],[]⟩ = some (even []) := by rfl

theorem arbitrary (n : Nat) : ∃ t z, n ≤ t ∧ run0 p t ⟨0,[],[]⟩ = some z ∧ Phase z := by
  induction n with
  | zero => exact ⟨11,_,by omega,entry,Phase.even []⟩
  | succ n ih =>
    obtain ⟨t,z,ht,h,hz⟩ := ih
    obtain ⟨u,z',hu,g,hz'⟩ := closed hz
    exact ⟨t+u,z',by omega,join0 h g,hz'⟩

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,z,ht,h,_⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun p t start).map project = some z :=
    (run_project p t start).trans h
  cases he : Agent50Zipper.zrun p t start with
  | none => simp [he] at hz
  | some w =>
    have H := Agent50Zipper.zrun_sound p m hm t start w he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he' : run m n blank with
    | none => simp [he'] at H
    | some c => rfl

#print axioms even_return
#print axioms odd_return
#print axioms closed
#print axioms never
end BB6.Agent29D122VariableCounter
