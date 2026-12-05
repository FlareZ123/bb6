import SweepPumping
namespace BB6.Agent32Raw30OneREOneLDSplit
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def machine (v : Bool) (f : Option (Option Move)) : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,false,3⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨v,true,5⟩)
  | 5,false => f
  | 5,true => some (some ⟨!v,true,2⟩)
  | _,_ => none

def table (v : Bool) (f : Move) : PartialMachine := machine v (some (some f))

def o (n : Nat) : List Bool := rep [true] n
def Q : List Bool := [false,true,true]
def triple : List Bool := [true,true,true]
def B (n : Nat) : Z0 := ⟨1,[],o n⟩
def E (a : Nat) (X : List Bool) : Z0 := ⟨4,false::(o a++X),[]⟩

theorem reps_add (P : List Bool) (a b : Nat) : rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by omega, rep, ih]
    simp only [rep,List.append_assoc]

theorem o_add (a b : Nat) : o (a+b) = o a ++ o b := reps_add _ _ _
theorem o_snoc (a : Nat) : o a ++ [true] = o (a+1) := by
  unfold o
  rw [rep_snoc]
  rfl

theorem triple_rep (n : Nat) : rep triple n = o (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih,show 3*(n+1)=3+3*n by omega,o_add]
    rfl

theorem Dscan (v : Bool) (f : Option (Option Move)) (n : Nat) (L R : List Bool) :
    run0 (machine v f) n ⟨3,o n++L,R⟩ =
      some ⟨3,L,o n++R⟩ := by
  have h := sweepL (machine v f) 3 [] [] [true] [true] 1 (by intro L R; rfl) n L R
  simpa [o] using h

theorem Bscan (v : Bool) (f : Option (Option Move)) (n : Nat) (L R : List Bool) :
    run0 (machine v f) n ⟨1,true::L,o n++R⟩ =
      some ⟨1,true::(o n++L),R⟩ := by
  have h := sweepR (machine v f) 1 [true] [] [true] [true] 1 (by intro L R; rfl) n L R
  simpa [o,List.append_assoc] using h

theorem packetStep (v : Bool) (f : Option (Option Move)) (a : Nat) (X : List Bool) :
    run0 (machine v f) (2*a+10) (E a (Q++X)) = some (E (a+7) X) := by
  have h1 : run0 (machine v f) 1 (E a (Q++X)) =
      some ⟨3,o a++(Q++X),[true]⟩ := by rfl
  have h2 := Dscan v f a (Q++X) [true]
  rw [o_snoc] at h2
  have h3 : run0 (machine v f) 1 ⟨3,Q++X,o (a+1)⟩ =
      some ⟨1,true::true::X,o (a+2)⟩ := by rfl
  have h4 := Bscan v f (a+2) (true::X) []
  simp only [List.append_nil] at h4
  have hh : o (a+2) ++ true::X = o (a+3) ++ X := by
    change o (a+2) ++ ([true]++X) = _
    rw [← List.append_assoc,o_snoc]
  rw [hh] at h4
  have h5 : run0 (machine v f) 6 ⟨1,true::(o (a+3)++X),[]⟩ =
      some (E (a+7) X) := by
    rw [show a+7=(a+3)+4 by omega]
    rfl
  have h := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show 2*a+10=1+a+1+(a+2)+6 by omega]
  exact h

theorem finish (v : Bool) (f : Option (Option Move)) (a : Nat) :
    run0 (machine v f) (a+2) (E a []) = some (B (a+2)) := by
  have h1 : run0 (machine v f) 1 (E a []) = some ⟨3,o a++[],[true]⟩ := by rfl
  have h2 := Dscan v f a [] [true]
  rw [o_snoc] at h2
  have h3 : run0 (machine v f) 1 ⟨3,[],o (a+1)⟩ = some (B (a+2)) := by rfl
  have h := join0 (join0 h1 h2) h3
  rw [show 1+a+1=a+2 by omega] at h
  exact h

theorem packetReturn (v : Bool) (f : Option (Option Move)) (k a z : Nat) :
    ∃ t, 0<t ∧ run0 (machine v f) t (E a (rep Q k++o z)) =
      some (B (a+7*k+z+2)) := by
  induction k generalizing a with
  | zero =>
    refine ⟨a+z+2,by omega,?_⟩
    have h := finish v f (a+z)
    unfold E at h ⊢
    simp only [rep,List.nil_append,Nat.mul_zero,Nat.add_zero]
    rw [o_add] at h
    simpa only [List.append_nil] using h
  | succ k ih =>
    have h1 := packetStep v f a (rep Q k++o z)
    obtain ⟨t,ht,h2⟩ := ih (a+7)
    have h := join0 h1 h2
    refine ⟨2*a+10+t,by omega,?_⟩
    rw [show a+7*(k+1)+z+2=(a+7)+7*k+z+2 by omega]
    simpa only [rep,List.append_assoc] using h

def frame (v : Bool) : List Bool := if v then [true] else [true,true]
def zcount (v : Bool) : Nat := if v then 1 else 0

theorem forwardOne (v : Bool) (f : Option (Option Move)) (L R : List Bool) :
    run0 (machine v f) 3 ⟨2,frame v++L,triple++R⟩ =
      some ⟨2,frame v++Q++L,R⟩ := by cases v <;> rfl

theorem enter (v : Bool) (f : Option (Option Move)) (n r : Nat) :
    run0 (machine v f) (1+3*(n+2)) (B (3*(n+2)+r+1)) =
      some ⟨2,frame v++Q++Q++(rep Q n++o (zcount v)),o r⟩ := by
  have h1 : run0 (machine v f) 1 (B (3*(n+2)+r+1)) =
      some ⟨2,frame v++o (zcount v),rep triple (n+2)++o r⟩ := by
    rw [triple_rep,← o_add]
    cases v <;> rfl
  have h2 := sweepR (machine v f) 2 (frame v) [] triple Q 3 (forwardOne v f) (n+2) (o (zcount v)) (o r)
  have h := join0 h1 (by simpa only [List.nil_append] using h2)
  simpa only [rep,List.append_assoc] using h

def Setup (v : Bool) (f : Option (Option Move)) (r m a c : Nat) : Prop :=
  ∀ X : List Bool, run0 (machine v f) m ⟨2,frame v++Q++Q++X,o r⟩ =
    some (E a (rep Q c++X))

theorem section_return (v : Bool) (f : Option (Option Move)) (r m a c n : Nat)
    (h : Setup v f r m a c) :
    ∃ t, 0<t ∧ run0 (machine v f) t (B (3*(n+2)+r+1)) =
      some (B (a+7*(c+n)+zcount v+2)) := by
  have h1 := enter v f n r
  have h2 := h (rep Q n++o (zcount v))
  have h' := join0 h1 h2
  have he : rep Q c ++ (rep Q n++o (zcount v)) =
      rep Q (c+n)++o (zcount v) := by rw [reps_add,List.append_assoc]
  rw [he] at h'
  obtain ⟨t,ht,h3⟩ := packetReturn v f (c+n) a (zcount v)
  exact ⟨1+3*(n+2)+m+t,by omega,join0 h' h3⟩

def a0 (v : Bool) : Nat := if v then 1 else 2
def a2 (v : Bool) : Nat := if v then 2 else 3

theorem setup0 (v : Bool) (f : Option (Option Move)) : Setup v f 0 1 (a0 v) 2 := by
  intro X
  cases v <;> rfl

theorem setup2 (v : Bool) (f : Option (Option Move)) : Setup v f 2 7 (a2 v) 3 := by
  intro X
  cases v <;> rfl

theorem return0 (v : Bool) (f : Option (Option Move)) (n : Nat) :
    ∃ t, 0<t ∧ run0 (machine v f) t (B (3*(n+2)+1)) =
      some (B (7*(n+2)+4)) := by
  obtain ⟨t,ht,h⟩ := section_return v f 0 1 (a0 v) 2 n (setup0 v f)
  refine ⟨t,ht,?_⟩
  have he : a0 v+7*(2+n)+zcount v+2=7*(n+2)+4 := by cases v <;> simp [a0,zcount] <;> omega
  rw [he] at h
  simpa only [Nat.add_zero] using h

theorem return2 (v : Bool) (f : Option (Option Move)) (n : Nat) :
    ∃ t, 0<t ∧ run0 (machine v f) t (B (3*(n+2)+3)) =
      some (B (7*(n+2)+12)) := by
  obtain ⟨t,ht,h⟩ := section_return v f 2 7 (a2 v) 3 n (setup2 v f)
  refine ⟨t,ht,?_⟩
  have he : a2 v+7*(3+n)+zcount v+2=7*(n+2)+12 := by cases v <;> simp [a2,zcount] <;> omega
  rw [he] at h
  rw [show 3*(n+2)+2+1=3*(n+2)+3 by omega] at h
  exact h

theorem seed (v : Bool) (f : Option (Option Move)) :
    run0 (machine v f) (if v then 84 else 88) ⟨0,[],[]⟩ = some (B 19) := by
  cases v <;> rfl

theorem all_return (v : Bool) (f : Option (Option Move)) (m a c : Nat)
    (h : Setup v f 1 m a c) (hc : 1≤c) (N : Nat) (hN : 7≤N) :
    ∃ t N', 0<t ∧ 7≤N' ∧ run0 (machine v f) t (B N) = some (B N') := by
  let k := (N-1)/3-2
  let r := (N-1)%3
  have hr : r<3 := Nat.mod_lt _ (by decide)
  have he : N=3*(k+2)+r+1 := by
    dsimp [k,r]
    omega
  have hh : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hh with h0|h1|h2
  · rw [h0] at he
    obtain ⟨t,ht,hs⟩ := return0 v f k
    exact ⟨t,7*(k+2)+4,ht,by omega,by rw [he]; simpa only [Nat.add_zero] using hs⟩
  · rw [h1] at he
    obtain ⟨t,ht,hs⟩ := section_return v f 1 m a c k h
    exact ⟨t,a+7*(c+k)+zcount v+2,ht,by omega,by rw [he]; exact hs⟩
  · rw [h2] at he
    obtain ⟨t,ht,hs⟩ := return2 v f k
    refine ⟨t,7*(k+2)+12,ht,by omega,?_⟩
    rw [he,show 3*(k+2)+2+1=3*(k+2)+3 by omega]
    exact hs

theorem prefixes (v : Bool) (f : Option (Option Move)) (m a c : Nat)
    (h : Setup v f 1 m a c) (hc : 1≤c) (n : Nat) :
    ∃ t N, n≤t ∧ 7≤N ∧ run0 (machine v f) t ⟨0,[],[]⟩ = some (B N) := by
  induction n with
  | zero => exact ⟨_,19,Nat.zero_le _,by decide,seed v f⟩
  | succ n ih =>
    obtain ⟨t,N,ht,hN,hr⟩ := ih
    obtain ⟨s,N',hs,hN',hr'⟩ := all_return v f m a c h hc N hN
    exact ⟨t+s,N',by omega,hN',join0 hr hr'⟩

theorem seed599 (v : Bool) (f : Option (Option Move)) :
    ∃ t, run0 (machine v f) t ⟨0,[],[]⟩ = some (B 599) := by
  obtain ⟨t1,_,h1⟩ := return0 v f 4
  obtain ⟨t2,_,h2⟩ := return0 v f 13
  obtain ⟨t3,_,h3⟩ := return0 v f 34
  obtain ⟨t4,_,h4⟩ := return0 v f 83
  exact ⟨_,join0 (join0 (join0 (join0 (seed v f) h1) h2) h3) h4⟩

def Fbase (v : Bool) : List Bool :=
  if v then [false,true,true,false,true,true,false,true,true]
  else [false,false,true,true,false,true,true,false,true,true]

theorem fentry (v : Bool) (f : Option (Option Move)) (X : List Bool) :
    run0 (machine v f) 2 ⟨2,frame v++Q++Q++X,[true]⟩ =
      some ⟨5,Fbase v++X,[]⟩ := by cases v <;> rfl

theorem fseed (v : Bool) (f : Option (Option Move)) :
    ∃ t, run0 (machine v f) t ⟨0,[],[]⟩ =
      some ⟨5,Fbase v++(rep Q 197++o (zcount v)),[]⟩ := by
  obtain ⟨t,h⟩ := seed599 v f
  have h1 := enter v f 197 1
  have h2 := fentry v f (rep Q 197++o (zcount v))
  exact ⟨_,join0 (join0 h h1) h2⟩

theorem cycle_prefixes (v : Bool) (f : Option (Option Move)) (a b rest : List Bool) (p : Nat)
    (hp : 0<p) (hb : Fbase v=a++rest)
    (h : ∀ X, run0 (machine v f) p ⟨5,a++X,[]⟩ = some ⟨5,a++b++X,[]⟩)
    (n : Nat) :
    ∃ t, n≤t ∧ run0 (machine v f) t ⟨0,[],[]⟩ =
      some ⟨5,a++rep b n++(rest++rep Q 197++o (zcount v)),[]⟩ := by
  induction n with
  | zero =>
    obtain ⟨t,ht⟩ := fseed v f
    rw [hb] at ht
    exact ⟨t,Nat.zero_le _,by simpa only [rep,List.append_nil,List.append_assoc] using ht⟩
  | succ n ih =>
    obtain ⟨t,ht,hr⟩ := ih
    have h' := h (rep b n++(rest++rep Q 197++o (zcount v)))
    have hr' := join0 hr (by simpa only [List.append_assoc] using h')
    refine ⟨t+p,by omega,?_⟩
    simpa only [rep,List.append_assoc] using hr'

theorem never_from_prefixes (p : PartialMachine)
    (h : ∀ n : Nat, ∃ t z, n≤t ∧ run0 p t ⟨0,[],[]⟩=some z)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro a
  obtain ⟨t,z,ha,hr⟩ := h a
  have hz : (zrun p t BB6Coverage.Agent31Pump.start).map project = some z :=
    (run_project p t BB6Coverage.Agent31Pump.start).trans hr
  cases e : zrun p t BB6Coverage.Agent31Pump.start with
  | none => simp [e] at hz
  | some w =>
    have H := zrun_sound p m hm t BB6Coverage.Agent31Pump.start w e
    rw [start_embed] at H
    rw [show t=a+(t-a) by omega,run_append] at H
    cases he : run m a blank with
    | none => simp [he] at H
    | some c => rfl

theorem never_setup (v : Bool) (f : Option (Option Move)) (m a c : Nat)
    (hs : Setup v f 1 m a c) (hc : 1≤c)
    (M : Machine) (hm : compatible (machine v f) M) : NeverHalts M := by
  apply never_from_prefixes (machine v f) _ M hm
  intro n
  obtain ⟨t,N,ht,_,hr⟩ := prefixes v f m a c hs hc n
  exact ⟨t,B N,ht,hr⟩

theorem never_cycle (v : Bool) (f : Option (Option Move)) (a b rest : List Bool) (p : Nat)
    (hp : 0<p) (hb : Fbase v=a++rest)
    (h : ∀ X, run0 (machine v f) p ⟨5,a++X,[]⟩ = some ⟨5,a++b++X,[]⟩)
    (M : Machine) (hm : compatible (machine v f) M) : NeverHalts M := by
  apply never_from_prefixes (machine v f) _ M hm
  intro n
  obtain ⟨t,ht,hr⟩ := cycle_prefixes v f a b rest p hp hb h n
  exact ⟨t,_,ht,hr⟩

theorem never36_0LA (M : Machine) (hm : compatible (table false ⟨false,false,0⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨false,false,0⟩)) 9 6 2 (by intro X; rfl) (by decide) M hm
#print axioms never36_0LA

theorem never36_0LB (M : Machine) (hm : compatible (table false ⟨false,false,1⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨false,false,1⟩)) 8 5 2 (by intro X; rfl) (by decide) M hm
#print axioms never36_0LB

theorem never36_0LC (M : Machine) (hm : compatible (table false ⟨false,false,2⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨false,false,2⟩)) 7 4 2 (by intro X; rfl) (by decide) M hm
#print axioms never36_0LC

theorem never36_0LD (M : Machine) (hm : compatible (table false ⟨false,false,3⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨false,false,3⟩)) 11 6 2 (by intro X; rfl) (by decide) M hm
#print axioms never36_0LD

theorem never36_0LE (M : Machine) (hm : compatible (table false ⟨false,false,4⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨false,false,4⟩)) 17 9 1 (by intro X; rfl) (by decide) M hm
#print axioms never36_0LE

theorem never36_0LF (M : Machine) (hm : compatible (table false ⟨false,false,5⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨false,false,5⟩)) 9 4 2 (by intro X; rfl) (by decide) M hm
#print axioms never36_0LF

theorem never36_0RA (M : Machine) (hm : compatible (table false ⟨false,true,0⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨false,true,0⟩)) 72 19 2 (by intro X; rfl) (by decide) M hm
#print axioms never36_0RA

theorem never36_0RC (M : Machine) (hm : compatible (table false ⟨false,true,2⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨false,true,2⟩)) 30 11 2 (by intro X; rfl) (by decide) M hm
#print axioms never36_0RC

theorem never36_0RD (M : Machine) (hm : compatible (table false ⟨false,true,3⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨false,true,3⟩)) 6 2 3 (by intro X; rfl) (by decide) M hm
#print axioms never36_0RD

theorem never36_1LA (M : Machine) (hm : compatible (table false ⟨true,false,0⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨true,false,0⟩)) 10 7 2 (by intro X; rfl) (by decide) M hm
#print axioms never36_1LA

theorem never36_1LB (M : Machine) (hm : compatible (table false ⟨true,false,1⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨true,false,1⟩)) 5 4 2 (by intro X; rfl) (by decide) M hm
#print axioms never36_1LB

theorem never36_1LC (M : Machine) (hm : compatible (table false ⟨true,false,2⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨true,false,2⟩)) 14 7 2 (by intro X; rfl) (by decide) M hm
#print axioms never36_1LC

theorem never36_1LD (M : Machine) (hm : compatible (table false ⟨true,false,3⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨true,false,3⟩)) 12 7 2 (by intro X; rfl) (by decide) M hm
#print axioms never36_1LD

theorem never36_1LE (M : Machine) (hm : compatible (table false ⟨true,false,4⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨true,false,4⟩)) 18 10 1 (by intro X; rfl) (by decide) M hm
#print axioms never36_1LE

theorem never36_1RA (M : Machine) (hm : compatible (table false ⟨true,true,0⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨true,true,0⟩)) 9 5 3 (by intro X; rfl) (by decide) M hm
#print axioms never36_1RA

theorem never36_1RB (M : Machine) (hm : compatible (table false ⟨true,true,1⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨true,true,1⟩)) 8 4 3 (by intro X; rfl) (by decide) M hm
#print axioms never36_1RB

theorem never36_1RC (M : Machine) (hm : compatible (table false ⟨true,true,2⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨true,true,2⟩)) 7 3 3 (by intro X; rfl) (by decide) M hm
#print axioms never36_1RC

theorem never36_1RD (M : Machine) (hm : compatible (table false ⟨true,true,3⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨true,true,3⟩)) 11 5 3 (by intro X; rfl) (by decide) M hm
#print axioms never36_1RD

theorem never36_1RE (M : Machine) (hm : compatible (table false ⟨true,true,4⟩) M) : NeverHalts M :=
  never_setup false (some (some ⟨true,true,4⟩)) 3 1 3 (by intro X; rfl) (by decide) M hm
#print axioms never36_1RE

theorem never48_0LB (M : Machine) (hm : compatible (table true ⟨false,false,1⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨false,false,1⟩)) 9 5 2 (by intro X; rfl) (by decide) M hm
#print axioms never48_0LB

theorem never48_0LC (M : Machine) (hm : compatible (table true ⟨false,false,2⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨false,false,2⟩)) 4 2 2 (by intro X; rfl) (by decide) M hm
#print axioms never48_0LC

theorem never48_0LD (M : Machine) (hm : compatible (table true ⟨false,false,3⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨false,false,3⟩)) 15 8 1 (by intro X; rfl) (by decide) M hm
#print axioms never48_0LD

theorem never48_0LF (M : Machine) (hm : compatible (table true ⟨false,false,5⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨false,false,5⟩)) 22 8 2 (by intro X; rfl) (by decide) M hm
#print axioms never48_0LF

theorem never48_0RA (M : Machine) (hm : compatible (table true ⟨false,true,0⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨false,true,0⟩)) 9 4 3 (by intro X; rfl) (by decide) M hm
#print axioms never48_0RA

theorem never48_0RB (M : Machine) (hm : compatible (table true ⟨false,true,1⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨false,true,1⟩)) 8 3 3 (by intro X; rfl) (by decide) M hm
#print axioms never48_0RB

theorem never48_0RC (M : Machine) (hm : compatible (table true ⟨false,true,2⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨false,true,2⟩)) 7 2 3 (by intro X; rfl) (by decide) M hm
#print axioms never48_0RC

theorem never48_0RD (M : Machine) (hm : compatible (table true ⟨false,true,3⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨false,true,3⟩)) 6 4 2 (by intro X; rfl) (by decide) M hm
#print axioms never48_0RD

theorem never48_0RE (M : Machine) (hm : compatible (table true ⟨false,true,4⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨false,true,4⟩)) 3 0 3 (by intro X; rfl) (by decide) M hm
#print axioms never48_0RE

theorem never48_1LB (M : Machine) (hm : compatible (table true ⟨true,false,1⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨true,false,1⟩)) 10 6 2 (by intro X; rfl) (by decide) M hm
#print axioms never48_1LB

theorem never48_1LD (M : Machine) (hm : compatible (table true ⟨true,false,3⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨true,false,3⟩)) 16 9 1 (by intro X; rfl) (by decide) M hm
#print axioms never48_1LD

theorem never48_1LE (M : Machine) (hm : compatible (table true ⟨true,false,4⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨true,false,4⟩)) 9 2 3 (by intro X; rfl) (by decide) M hm
#print axioms never48_1LE

theorem never48_1LF (M : Machine) (hm : compatible (table true ⟨true,false,5⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨true,false,5⟩)) 17 7 2 (by intro X; rfl) (by decide) M hm
#print axioms never48_1LF

theorem never48_1RA (M : Machine) (hm : compatible (table true ⟨true,true,0⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨true,true,0⟩)) 9 7 2 (by intro X; rfl) (by decide) M hm
#print axioms never48_1RA

theorem never48_1RB (M : Machine) (hm : compatible (table true ⟨true,true,1⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨true,true,1⟩)) 8 6 2 (by intro X; rfl) (by decide) M hm
#print axioms never48_1RB

theorem never48_1RC (M : Machine) (hm : compatible (table true ⟨true,true,2⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨true,true,2⟩)) 7 5 2 (by intro X; rfl) (by decide) M hm
#print axioms never48_1RC

theorem never48_1RD (M : Machine) (hm : compatible (table true ⟨true,true,3⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨true,true,3⟩)) 11 7 2 (by intro X; rfl) (by decide) M hm
#print axioms never48_1RD

theorem never48_1RE (M : Machine) (hm : compatible (table true ⟨true,true,4⟩) M) : NeverHalts M :=
  never_setup true (some (some ⟨true,true,4⟩)) 3 3 2 (by intro X; rfl) (by decide) M hm
#print axioms never48_1RE

theorem never36_0RB (M : Machine) (hm : compatible (table false ⟨false,true,1⟩) M) : NeverHalts M :=
  never_cycle false (some (some ⟨false,true,1⟩)) [false,false] [true,true,false,true,true] [true,true,false,true,true,false,true,true] 17
    (by decide) (by rfl) (by intro X; rfl) M hm
#print axioms never36_0RB

theorem never36_0RE (M : Machine) (hm : compatible (table false ⟨false,true,4⟩) M) : NeverHalts M :=
  never_cycle false (some (some ⟨false,true,4⟩)) [false,false] [true,true] [true,true,false,true,true,false,true,true] 6
    (by decide) (by rfl) (by intro X; rfl) M hm
#print axioms never36_0RE

theorem never36_0RF (M : Machine) (hm : compatible (table false ⟨false,true,5⟩) M) : NeverHalts M :=
  never_cycle false (some (some ⟨false,true,5⟩)) [false] [false] [false,true,true,false,true,true,false,true,true] 1
    (by decide) (by rfl) (by intro X; rfl) M hm
#print axioms never36_0RF

theorem never36_1LF (M : Machine) (hm : compatible (table false ⟨true,false,5⟩) M) : NeverHalts M :=
  never_cycle false (some (some ⟨true,false,5⟩)) [false,false,true] [true] [true,false,true,true,false,true,true] 5
    (by decide) (by rfl) (by intro X; rfl) M hm
#print axioms never36_1LF

theorem never36_1RF (M : Machine) (hm : compatible (table false ⟨true,true,5⟩) M) : NeverHalts M :=
  never_cycle false (some (some ⟨true,true,5⟩)) [false] [true] [false,true,true,false,true,true,false,true,true] 1
    (by decide) (by rfl) (by intro X; rfl) M hm
#print axioms never36_1RF

theorem never48_0LE (M : Machine) (hm : compatible (table true ⟨false,false,4⟩) M) : NeverHalts M :=
  never_cycle true (some (some ⟨false,false,4⟩)) [false,true] [] [true,false,true,true,false,true,true] 2
    (by decide) (by rfl) (by intro X; rfl) M hm
#print axioms never48_0LE

theorem never48_0RF (M : Machine) (hm : compatible (table true ⟨false,true,5⟩) M) : NeverHalts M :=
  never_cycle true (some (some ⟨false,true,5⟩)) [false] [false] [true,true,false,true,true,false,true,true] 1
    (by decide) (by rfl) (by intro X; rfl) M hm
#print axioms never48_0RF

theorem never48_1LC (M : Machine) (hm : compatible (table true ⟨true,false,2⟩) M) : NeverHalts M :=
  never_cycle true (some (some ⟨true,false,2⟩)) [false,true] [true] [true,false,true,true,false,true,true] 3
    (by decide) (by rfl) (by intro X; rfl) M hm
#print axioms never48_1LC

theorem never48_1RF (M : Machine) (hm : compatible (table true ⟨true,true,5⟩) M) : NeverHalts M :=
  never_cycle true (some (some ⟨true,true,5⟩)) [false,true] [true] [true,false,true,true,false,true,true] 1
    (by decide) (by rfl) (by intro X; rfl) M hm
#print axioms never48_1RF

end BB6.Agent32Raw30OneREOneLDSplit
