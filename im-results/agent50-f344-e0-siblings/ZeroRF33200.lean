import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50ZeroRF33200
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨true,true,5⟩)
  | _,_ => none

abbrev E (l r : List Bool) : Z0 := ⟨4,l,r⟩
abbrev F (l r : List Bool) : Z0 := ⟨5,l,r⟩
abbrev P : List Bool := [false,false,true,true,false,false,false]
abbrev Q : List Bool := [false,false,true,true,false,true,true]
abbrev L : List Bool := [false,false,false]
abbrev K : List Bool := [false,true,false,false]
abbrev X : List Bool := [true]
abbrev Y : List Bool := [false]

theorem prep (R : List Bool) :
    run0 table 46 (E L (P++R)) = some (E [false,true,false] (Q++R)) := by rfl

theorem enter (R : List Bool) :
    run0 table 23 (E [false,true,false] (Q++R)) =
      some (F ([true,true,true,true,true,true]++K) R) := by rfl

theorem right_one (l r : List Bool) :
    run0 table 1 (F ([true]++l) ([true]++r)) =
      some (F ([true]++[true]++l) r) := by rfl

theorem turn (l r : List Bool) :
    run0 table 6 (F ([true,true]++l) ([false,false]++r)) =
      some (E ([true,true]++l) ([true,true]++r)) := by rfl

theorem turnEnd (l : List Bool) :
    run0 table 6 (F ([true,true]++l) []) =
      some (E ([true,true]++l) [true,true]) := by rfl

theorem left_one (l r : List Bool) :
    run0 table 1 (E ([true]++l) r) = some (E l ([false]++r)) := by rfl

theorem finish (R : List Bool) :
    run0 table 13 (E K ([false,false,false,false,false,false]++R)) =
      some (E L (P++R)) := by rfl

theorem rep_add (b : List Bool) (n k : Nat) :
    rep b n ++ rep b k = rep b (n+k) := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+k=(n+k)+1 by omega]
    simp only [rep,List.append_assoc,ih]

theorem advance (n : Nat) (R S : List Bool)
    (ht : ∀ l, run0 table 6 (F ([true,true]++l) R) =
      some (E ([true,true]++l) ([true,true]++S))) :
    run0 table (94+2*n) (E L (P++rep X n++R)) =
      some (E L (P++rep Y n++[true,true]++S)) := by
  have h0 := prep (rep X n++R)
  have h1 := enter (rep X n++R)
  have h2 := sweepR table 5 [true] [] X X 1 right_one n ([true,true,true,true,true]++K) R
  simp only [Nat.one_mul,List.nil_append] at h2
  have h2' : run0 table n (F ([true,true,true,true,true,true]++K) (rep X n++R)) =
      some (F (rep X (n+6)++K) R) := by
    have hh : [true]++rep X n++([true,true,true,true,true]++K) = rep X (n+6)++K := by
      change rep X 1 ++ rep X n ++ (rep X 5 ++ K) = rep X (n+6)++K
      rw [rep_add, ← List.append_assoc, rep_add]
      congr 2
      omega
    rw [← hh]
    exact h2
  have h3 := ht (rep X (n+4)++K)
  have hh : [true,true]++(rep X (n+4)++K) = rep X (n+6)++K := by
    change rep X 2 ++ (rep X (n+4)++K) = rep X (n+6)++K
    rw [← List.append_assoc,rep_add]
    congr 2
    omega
  rw [hh] at h3
  have h4 := sweepL table 4 [] [] X Y 1 left_one (n+6) K ([true,true]++S)
  simp only [Nat.one_mul,List.nil_append] at h4
  have hh' : rep Y (n+6)++([true,true]++S) =
      [false,false,false,false,false,false]++(rep Y n++[true,true]++S) := by
    change rep Y (n+6)++([true,true]++S) = rep Y 6++(rep Y n++[true,true]++S)
    simp only [List.append_assoc]
    rw [← List.append_assoc (rep Y 6) (rep Y n),rep_add]
    congr 2
    omega
  rw [hh'] at h4
  have h5 := finish (rep Y n++[true,true]++S)
  have H := join0 (join0 (join0 (join0 (join0 h0 h1) h2') h3) h4) h5
  rw [show 94+2*n=46+23+n+6+(n+6)+13 by omega]
  simpa only [List.append_assoc] using H

def enc : List Bool → List Bool
  | [] => []
  | b::r => b::b::enc r

def home (d : List Bool) : Z0 := E L (P++enc d)

theorem encRep (b : Bool) (n : Nat) :
    enc (rep [b] n) = rep [b] (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    simp only [rep,enc,List.cons_append,List.nil_append,ih]

theorem encAppend (a b : List Bool) : enc (a++b)=enc a++enc b := by
  induction a with
  | nil => rfl
  | cons a r ih => simp only [List.cons_append,enc,ih]

theorem splitDigits (d : List Bool) :
    (∃ n, d=rep X n) ∨ ∃ n r, d=rep X n++false::r := by
  induction d with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b r ih =>
    cases b with
    | false => exact Or.inr ⟨0,r,rfl⟩
    | true =>
      rcases ih with ⟨n,h⟩ | ⟨n,t,h⟩
      · exact Or.inl ⟨n+1,by rw [h]; rfl⟩
      · exact Or.inr ⟨n+1,t,by rw [h]; rfl⟩

theorem next (d : List Bool) : ∃ t e, 0<t ∧ run0 table t (home d)=some (home e) := by
  rcases splitDigits d with ⟨n,h⟩ | ⟨n,r,h⟩
  · refine ⟨94+4*n,rep Y n++[true],by omega,?_⟩
    subst d
    unfold home
    rw [encAppend,encRep,encRep]
    have H := advance (2*n) [] [] turnEnd
    simpa [enc,List.append_assoc,Nat.mul_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,show 2*(2*n)=4*n by omega] using H
  · refine ⟨94+4*n,rep Y n++true::r,by omega,?_⟩
    subst d
    unfold home
    rw [encAppend,encAppend,encRep,encRep]
    have H := advance (2*n) ([false,false]++enc r) (enc r) (fun l => turn l (enc r))
    simpa only [enc,List.append_assoc,List.cons_append,List.nil_append,show 2*(2*n)=4*n by omega] using H

theorem first : run0 table 109 ⟨0,[],[]⟩=some (home [true]) := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k : Nat, ∃ t d, k ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (home d) := by
    intro k
    induction k with
    | zero => exact ⟨109,[true],by omega,first⟩
    | succ k ih =>
      obtain ⟨t,d,ht,hr⟩ := ih
      obtain ⟨c,e,hc,he⟩ := next d
      exact ⟨t+c,e,by omega,join0 hr he⟩
  intro n
  obtain ⟨t,d,ht,hr⟩ := arbitrary n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (home d) :=
    (run_project table t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms next
#print axioms never
end BB6.Agent50ZeroRF33200
