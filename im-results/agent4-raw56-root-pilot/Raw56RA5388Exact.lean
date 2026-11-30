import SweepPumping
import Raw56RA5388DFA

namespace BB6.Agent4Raw56.RA5388Exact
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open RA5388DFA

def p : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => none
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

abbrev O (n : Nat) := List.replicate n true
abbrev Zs (n : Nat) := List.replicate n false
abbrev P : List Bool := [false,true]
abbrev Q : List Bool := [true,false]
def E (L : List Bool) (n : Nat) : Z0 := ⟨4,L,O n⟩

theorem repl_add (b : Bool) (a c : Nat) : List.replicate a b ++ List.replicate c b = List.replicate (a+c) b := by
  induction a with
  | zero => simp
  | succ a ih => rw [show a+1+c=(a+c)+1 by omega]; simp only [List.replicate_succ,List.cons_append,ih]

theorem rep_ones (k : Nat) : rep [true,true] k = O (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,ih,show 2*(k+1)=(2*k+1)+1 by omega]; rfl

theorem pair_step (L R : List Bool) :
  run0 p 2 ⟨0,[true]++L,[true,true]++R⟩ = some ⟨0,[true]++Q++L,R⟩ := by rfl

theorem pair_sweep (k : Nat) (L R : List Bool) :
  run0 p (2*k) ⟨0,true::L,O (2*k)++R⟩ = some ⟨0,true::rep Q k++L,R⟩ := by
  have h := sweepR p 0 [true] [] [true,true] Q 2 pair_step k L R
  simpa only [rep_ones,List.nil_append,List.cons_append] using h

theorem odd_tail (W : List Bool) : run0 p 8 ⟨0,true::W,[true,true]⟩ = some (E (false::W) 4) := by rfl

theorem even_tail (W : List Bool) : run0 p 17 ⟨0,true::W,[true]⟩ = some (E (false::false::true::false::W) 4) := by rfl

theorem rotate_pair (k : Nat) (W : List Bool) : false::(rep Q k++W) = rep P k++false::W := by
  have h := rotate false [true] k
  have h' := congrArg (fun x => x++W) h
  simpa only [List.cons_append,List.nil_append,List.append_assoc] using h'

theorem sweep_odd (k : Nat) (W : List Bool) :
  run0 p (2*k+8) ⟨0,true::W,O (2*k+2)⟩ = some (E (rep P k++false::W) 4) := by
  have h := pair_sweep k W [true,true]
  have he : O (2*k)++[true,true] = O (2*k+2) := by
    exact repl_add true (2*k) 2
  rw [he] at h
  have hh := join0 h (odd_tail (rep Q k++W))
  rw [rotate_pair] at hh
  exact hh

theorem sweep_even (k : Nat) (W : List Bool) :
  run0 p (2*k+17) ⟨0,true::W,O (2*k+1)⟩ = some (E ([false,false,true]++rep P k++false::W) 4) := by
  have h := pair_sweep k W [true]
  have he : O (2*k)++[true] = O (2*k+1) := by
    exact repl_add true (2*k) 1
  rw [he] at h
  have hh := join0 h (even_tail (rep Q k++W))
  rw [rotate_pair] at hh
  exact hh

theorem setup0 (V R : List Bool) : run0 p 5 ⟨4,false::false::false::V,true::R⟩ = some ⟨0,true::true::true::true::V,R⟩ := by rfl
theorem setup0_nil (R : List Bool) : run0 p 5 ⟨4,[],true::R⟩ = some ⟨0,[true,true,true,true],R⟩ := by rfl
theorem setup0_z1 (R : List Bool) : run0 p 5 ⟨4,[false],true::R⟩ = some ⟨0,[true,true,true,true],R⟩ := by rfl
theorem setup0_z2 (R : List Bool) : run0 p 5 ⟨4,[false,false],true::R⟩ = some ⟨0,[true,true,true,true],R⟩ := by rfl
theorem setup1 (V R : List Bool) : run0 p 1 ⟨4,true::V,true::R⟩ = some ⟨0,true::false::V,R⟩ := by rfl

theorem inc_run (V : List Bool) (n : Nat) : run0 p 5 (E (false::false::true::V) n) = some (E (false::false::V) (n+1)) := by rfl

theorem scan_setup (V : List Bool) (n : Nat) : run0 p 5 (E (false::true::false::true::V) (n+1)) = some ⟨3,false::false::false::V,O (n+2)⟩ := by rfl

theorem d_one (L R : List Bool) : run0 p 1 ⟨3,[]++[false]++L,[]++R⟩ = some ⟨3,[]++L,[]++[true]++R⟩ := by rfl

theorem rep_single (b : Bool) (k : Nat) : rep [b] k = List.replicate k b := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep,ih,List.replicate_succ]

theorem d_scan (k : Nat) (L R : List Bool) : run0 p k ⟨3,Zs k++L,R⟩ = some ⟨3,L,O k++R⟩ := by
  simpa only [rep_single,List.nil_append,Nat.one_mul] using sweepL p 3 [] [] [false] [true] 1 d_one k L R

theorem d_finish (L R : List Bool) : run0 p 1 ⟨3,true::L,R⟩ = some ⟨4,L,true::R⟩ := by rfl

theorem scan_run (V : List Bool) (n j : Nat) :
  run0 p (9+j) (E (false::true::false::true::(Zs j++true::V)) (n+1)) = some (E V (n+1+5+j)) := by
  have h := scan_setup (Zs j++true::V) n
  have hd := d_scan (j+3) (true::V) (O (n+2))
  have hz : Zs (j+3) = false::false::false::Zs j := by rfl
  rw [hz] at hd
  have hh := join0 (join0 h hd) (d_finish V (O (j+3)++O (n+2)))
  rw [repl_add] at hh
  rw [show 5+(j+3)+1=9+j by omega] at hh
  simpa only [E,List.replicate_succ,show j+3+(n+2)=n+5+j by omega,show n+1+5+j=(n+5+j)+1 by omega] using hh

theorem d_escape (t k : Nat) (R : List Bool) : ∃ c, run0 p t ⟨3,Zs k,R⟩ = some c := by
  induction t generalizing k R with
  | zero => exact ⟨_,rfl⟩
  | succ t ih =>
    cases k with
    | zero => obtain ⟨c,h⟩ := ih 0 (true::R); exact ⟨c,h⟩
    | succ k => obtain ⟨c,h⟩ := ih k (true::R); exact ⟨c,h⟩

theorem read_rep_pair (k : Nat) (L : List Bool) : read (rep P k++L) = it pair k (read L) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rep,List.cons_append,List.nil_append,RA5388DFA.read,it,pair,ih]

theorem read_rep_zero (k : Nat) (L : List Bool) : read (Zs k++L) = it z k (read L) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,List.cons_append,RA5388DFA.read,it,ih]

theorem grow0_good (k : Nat) (b : Bool) (V : List Bool) (h : good (growR k b) (false::false::false::V)) :
  good 4 ((if b then [] else [false,false,true])++rep P k++false::true::true::true::V) := by
  have hh := grow0_all k b (read V) h
  cases b <;> simpa only [good,grow0,finish,Bool.false_eq_true,ite_false,ite_true,List.nil_append,List.cons_append,RA5388DFA.read,read_rep_pair] using hh

theorem grow1_good (k : Nat) (b : Bool) (V : List Bool) (h : good (growR k b) (true::V)) :
  good 4 ((if b then [] else [false,false,true])++rep P k++false::false::V) := by
  have hh := grow1_all k b (read V) h
  cases b <;> simpa only [good,grow1,finish,Bool.false_eq_true,ite_false,ite_true,List.nil_append,List.cons_append,RA5388DFA.read,read_rep_pair] using hh

theorem scan_good (r : R) (k : Nat) (V : List Bool) (h : good r (false::true::false::true::(Zs k++true::V))) :
  good (residue (r.val+5+k)) V := by
  apply scan_all r k (read V)
  simpa only [good,pair,RA5388DFA.read,List.cons_append,read_rep_zero] using h

inductive Inv : Z0 → Prop where
  | hub (L : List Bool) (n : Nat) : 4 ≤ n → good (residue n) L → Inv (E L n)
  | escape (k : Nat) (R : List Bool) : Inv ⟨3,Zs k,R⟩

def Next (c : Z0) : Prop := ∃ t d, 0 < t ∧ Inv d ∧ run0 p t c = some d

theorem n_cases (n : Nat) (h : 4 ≤ n) : ∃ k, n=2*k+2 ∨ n=2*k+3 := by
  refine ⟨(n-2)/2,?_⟩
  omega

theorem grow0_next (L V : List Bool) (n : Nat) (hn : 4 ≤ n)
    (hg : good (residue n) (false::false::false::V))
    (hs : ∀ R, run0 p 5 ⟨4,L,true::R⟩ = some ⟨0,true::true::true::true::V,R⟩) : Next (E L n) := by
  obtain ⟨k,hk|hk⟩ := n_cases n hn
  · subst n
    have g := grow0_good k false V hg
    refine ⟨5+(2*k+17),_,by omega,Inv.hub _ 4 (by omega) g,?_⟩
    exact join0 (hs (O (2*k+1))) (sweep_even k (true::true::true::V))
  · subst n
    have g := grow0_good k true V hg
    refine ⟨5+(2*k+8),_,by omega,Inv.hub _ 4 (by omega) g,?_⟩
    exact join0 (hs (O (2*k+2))) (sweep_odd k (true::true::true::V))

theorem grow1_next (V : List Bool) (n : Nat) (hn : 4 ≤ n)
    (hg : good (residue n) (true::V)) : Next (E (true::V) n) := by
  obtain ⟨k,hk|hk⟩ := n_cases n hn
  · subst n
    have g := grow1_good k false V hg
    refine ⟨1+(2*k+17),_,by omega,Inv.hub _ 4 (by omega) g,?_⟩
    exact join0 (setup1 V (O (2*k+1))) (sweep_even k (false::V))
  · subst n
    have g := grow1_good k true V hg
    refine ⟨1+(2*k+8),_,by omega,Inv.hub _ 4 (by omega) g,?_⟩
    exact join0 (setup1 V (O (2*k+2))) (sweep_odd k (false::V))

theorem inc_residue (n : Nat) : residue n + 1 = residue (n+1) := by
  apply Fin.ext
  simp [residue,Fin.val_add]

theorem scan_residue (n k : Nat) : residue ((residue n).val+5+k) = residue (n+5+k) := by
  apply Fin.ext
  simp [residue]
  omega

theorem inc_next (V : List Bool) (n : Nat) (hn : 4 ≤ n)
    (hg : good (residue n) (false::false::true::V)) : Next (E (false::false::true::V) n) := by
  have h := inc (residue n) (RA5388DFA.read V) hg
  rw [inc_residue] at h
  exact ⟨5,_,by omega,Inv.hub (false::false::V) (n+1) (by omega) h,inc_run V n⟩

theorem first_one (V : List Bool) : (∃ j, V=Zs j) ∨ ∃ j W, V=Zs j++true::W := by
  induction V with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons a V ih =>
    cases a with
    | true => exact Or.inr ⟨0,V,rfl⟩
    | false =>
      rcases ih with ⟨j,h⟩|⟨j,W,h⟩
      · exact Or.inl ⟨j+1,by rw [h]; rfl⟩
      · exact Or.inr ⟨j+1,W,by rw [h]; rfl⟩

theorem scan_next (V : List Bool) (n : Nat) (hn : 4 ≤ n)
    (hg : good (residue n) (false::true::false::true::V)) : Next (E (false::true::false::true::V) n) := by
  cases n with
  | zero => omega
  | succ n =>
    rcases first_one V with ⟨j,hj⟩|⟨j,W,hj⟩
    · subst V
      exact ⟨5,_,by omega,Inv.escape (j+3) (O (n+2)),scan_setup (Zs j) n⟩
    · subst V
      have g := scan_good (residue (n+1)) j W hg
      rw [scan_residue] at g
      exact ⟨9+j,_,by omega,Inv.hub W (n+1+5+j) (by omega) g,scan_run W n j⟩

theorem section_next (L : List Bool) (n : Nat) (hn : 4 ≤ n)
    (hg : good (residue n) L) : Next (E L n) := by
  cases L with
  | nil => exact grow0_next [] [] n hn hg setup0_nil
  | cons a T =>
    cases a with
    | true => exact grow1_next T n hn hg
    | false =>
      cases T with
      | nil => exact grow0_next [false] [] n hn hg setup0_z1
      | cons b T =>
        cases b with
        | false =>
          cases T with
          | nil => exact grow0_next [false,false] [] n hn hg setup0_z2
          | cons c T =>
            cases c with
            | false => exact grow0_next _ T n hn hg (setup0 T)
            | true => exact inc_next T n hn hg
        | true =>
          cases T with
          | nil =>
            have h := bad0100 (residue n) 0
            have g : acc (residue n) (z (o (z (z 0)))) = true := hg
            rw [h] at g
            contradiction
          | cons c T =>
            cases c with
            | true =>
              have h := bad011 (residue n) (RA5388DFA.read T)
              have g : acc (residue n) (z (o (o (RA5388DFA.read T)))) = true := hg
              rw [h] at g
              contradiction
            | false =>
              cases T with
              | nil =>
                have h := bad0100 (residue n) 0
                have g : acc (residue n) (z (o (z (z 0)))) = true := hg
                rw [h] at g
                contradiction
              | cons d T =>
                cases d with
                | true => exact scan_next T n hn hg
                | false =>
                  have h := bad0100 (residue n) (RA5388DFA.read T)
                  have g : acc (residue n) (z (o (z (z (RA5388DFA.read T))))) = true := hg
                  rw [h] at g
                  contradiction

theorem advance {c : Z0} (h : Inv c) : Next c := by
  cases h with
  | hub L n hn hg => exact section_next L n hn hg
  | escape k R =>
    cases k with
    | zero => exact ⟨1,_,by omega,Inv.escape 0 (true::R),rfl⟩
    | succ k => exact ⟨1,_,by omega,Inv.escape k (true::R),rfl⟩

theorem entry : run0 p 15 ⟨0,[],[]⟩ = some (E [false,false] 4) := by rfl

theorem arbitrary : ∀ n : Nat, ∃ t c, n ≤ t ∧ Inv c ∧ run0 p t ⟨0,[],[]⟩ = some c := by
  intro n
  induction n with
  | zero => exact ⟨15,_,by omega,Inv.hub _ 4 (by omega) RA5388DFA.entry,entry⟩
  | succ n ih =>
    obtain ⟨t,c,ht,hc,hr⟩ := ih
    obtain ⟨s,d,hs,hd,hcd⟩ := advance hc
    exact ⟨t+s,d,by omega,hd,join0 hr hcd⟩

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,c,ht,_,hr⟩ := arbitrary n
  have hz : (zrun p t Agent31Pump.start).map project = some c :=
    (run_project p t Agent31Pump.start).trans hr
  cases h : zrun p t Agent31Pump.start with
  | none => simp [h] at hz
  | some a =>
    have H := zrun_sound p m hm t Agent31Pump.start a h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem cover_never : Cover NeverHalts p := Cover.leaf p never

#print axioms advance
#print axioms arbitrary
#print axioms never
#print axioms cover_never
#print axioms sweep_odd
#print axioms sweep_even
#print axioms scan_run
#print axioms grow0_good
#print axioms grow1_good
#print axioms scan_good
end BB6.Agent4Raw56.RA5388Exact
