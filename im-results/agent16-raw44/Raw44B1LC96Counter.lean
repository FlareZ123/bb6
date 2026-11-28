import Agent46CounterCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B1LC96
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def p : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,false,4⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none

def z5 : List Bool := [false,false,false,false,false]
def z4 : List Bool := [false,false,false,false]
def o5 : List Bool := [true,true,true,true,true]
def enc : List Bool → List Bool
  | [] => []
  | b::bs => (if b then o5 else z5) ++ enc bs

def rword : Option (List Bool) → List Bool
  | none => []
  | some bs => z4 ++ enc bs

def frame (n : Nat) (r : Option (List Bool)) : Z0 :=
  ⟨5,false::(rep z5 n++o5),rword r⟩

theorem enc_append (a b : List Bool) : enc (a++b) = enc a++enc b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [enc,ih,List.append_assoc]

theorem enc_repeat (b : Bool) (n : Nat) : enc (List.replicate n b) = rep (if b then o5 else z5) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,enc,rep,ih]

theorem rotate_zero (n : Nat) : false::(rep z5 n++z4) = rep z5 (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,z5,List.cons_append,List.nil_append] at *
    rw [← ih]

theorem prepare (n : Nat) (r : Option (List Bool)) :
    run0 p 9 (frame n r) = some ⟨4,rep z5 n++o5,o5++enc (r.getD [])⟩ := by
  cases r <;> rfl

theorem leftscan (n : Nat) (R : List Bool) :
    run0 p (5*n) ⟨4,rep z5 n++o5,R⟩ = some ⟨4,o5,rep z5 n++R⟩ := by
  have h : ∀ L R, run0 p 5 ⟨4,z5++L,R⟩ = some ⟨4,L,z5++R⟩ := by intros; rfl
  exact sweepL p 4 [] [] z5 z5 5 h n o5 R

theorem rightscan (n : Nat) (L R : List Bool) :
    run0 p (5*n) ⟨5,true::L,rep o5 n++R⟩ = some ⟨5,true::(rep z5 n++L),R⟩ := by
  have h : ∀ L R, run0 p 5 ⟨5,[true]++L,o5++R⟩ = some ⟨5,[true]++z5++L,R⟩ := by intros; rfl
  simpa using sweepR p 5 [true] [] o5 z5 5 h n L R

theorem split_ones (bs : List Bool) : ∃ k, bs = List.replicate k true ∨
    ∃ rest, bs = List.replicate k true ++ false::rest := by
  induction bs with
  | nil => exact ⟨0,Or.inl rfl⟩
  | cons b bs ih =>
    cases b with
    | false => exact ⟨0,Or.inr ⟨bs,rfl⟩⟩
    | true =>
      obtain ⟨k,h⟩ := ih
      refine ⟨k+1,?_⟩
      rcases h with h|⟨rest,h⟩
      · exact Or.inl (by simp [List.replicate_succ,h])
      · exact Or.inr ⟨rest,by simp [List.replicate_succ,h]⟩

theorem finish_nil (k : Nat) :
    run0 p 1 ⟨5,true::(rep z5 k++z4++o5),[]⟩ = some (frame (k+1) none) := by
  change some (Z0.mk 5 (false::(false::(rep z5 k++z4++o5))) []) = _
  rw [show false::(rep z5 k++z4++o5) = rep z5 (k+1)++o5 by
    rw [← List.cons_append, rotate_zero]]
  rfl

theorem finish_zero (k : Nat) (bs : List Bool) :
    run0 p 1 ⟨5,true::(rep z5 k++z4++o5),z5++enc bs⟩ = some (frame (k+1) (some bs)) := by
  change some (Z0.mk 5 (false::(false::(rep z5 k++z4++o5))) (z4++enc bs)) = _
  rw [show false::(rep z5 k++z4++o5) = rep z5 (k+1)++o5 by
    rw [← List.cons_append, rotate_zero]]
  rfl

theorem live (n : Nat) (r : Option (List Bool)) :
    ∃ t n' r', 0<t ∧ run0 p t (frame n r) = some (frame n' r') := by
  have h := join0 (prepare n r) (leftscan n (o5++enc (r.getD [])))
  cases n with
  | succ n =>
    have h2 : run0 p 1 ⟨4,o5,rep z5 (n+1)++(o5++enc (r.getD []))⟩ =
      some (frame 0 (some (List.replicate n false ++ true::r.getD []))) := by
      simp only [frame,rword,enc_append,enc_repeat,enc,rep,List.append_assoc]
      rfl
    exact ⟨_,0,_,by omega,join0 h h2⟩
  | zero =>
    have h2 : run0 p 5 ⟨4,o5,rep z5 0++(o5++enc (r.getD []))⟩ =
      some ⟨5,true::(z4++o5),enc (r.getD [])⟩ := by rfl
    have h3 := join0 h h2
    obtain ⟨k,hk⟩ := split_ones (r.getD [])
    rcases hk with hk|⟨bs,hk⟩
    · have h4 : run0 p (5*k) ⟨5,true::(z4++o5),enc (r.getD [])⟩ =
          some ⟨5,true::(rep z5 k++z4++o5),[]⟩ := by
        rw [hk,enc_repeat]
        simpa [List.append_assoc] using rightscan k (z4++o5) []
      exact ⟨_,k+1,none,by omega,join0 (join0 h3 h4) (finish_nil k)⟩
    · have h4 : run0 p (5*k) ⟨5,true::(z4++o5),enc (r.getD [])⟩ =
          some ⟨5,true::(rep z5 k++z4++o5),z5++enc bs⟩ := by
        rw [hk,enc_append,enc_repeat]
        simpa [enc,List.append_assoc] using rightscan k (z4++o5) (z5++enc bs)
      exact ⟨_,k+1,some bs,by omega,join0 (join0 h3 h4) (finish_zero k bs)⟩

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have first : run0 p 43 ⟨0,[],[]⟩ = some (frame 1 none) := by decide +kernel
  have arbitrary : ∀ k : Nat, ∃ t n r, k ≤ t ∧ run0 p t ⟨0,[],[]⟩ = some (frame n r) := by
    intro k
    induction k with
    | zero => exact ⟨43,1,none,by omega,first⟩
    | succ k ih =>
      obtain ⟨t,n,r,ht,hr⟩ := ih
      obtain ⟨d,n',r',hd,hstep⟩ := live n r
      exact ⟨t+d,n',r',by omega,join0 hr hstep⟩
  intro k
  obtain ⟨t,n,r,ht,hr⟩ := arbitrary k
  have hz : (zrun p t start).map project = some (frame n r) :=
    (run_project p t start).trans hr
  cases h : zrun p t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound p m hm t start z h
    rw [start_embed] at H
    rw [show t=k+(t-k) by omega,run_append] at H
    cases he : run m k blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms never
end BB6.Agent16Raw44B1LC96
