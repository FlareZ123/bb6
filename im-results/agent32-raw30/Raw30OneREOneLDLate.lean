import Raw30OneREOneLDSplitCover
namespace BB6.Agent32Raw30OneREOneLDLate
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay
open BB6.Agent32Raw30OneREOneLDSplit (o Q triple o_add o_snoc triple_rep reps_add query_of_run haltAt totalNever)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def table (v : Bool) : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨v,v,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,false,3⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none

def D (n : Nat) : Z0 := ⟨3,[],o n⟩
def E (a : Nat) (X : List Bool) : Z0 := ⟨4,false::(o a++X),[]⟩
def pair : List Bool := [true,true]
def pairTime (v : Bool) : Nat := if v then 2 else 4

theorem pair_rep (n : Nat) : rep pair n = o (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih,show 2*(n+1)=2+2*n by omega,o_add]
    rfl

theorem Dscan (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) n ⟨3,o n++L,R⟩ =
      some ⟨3,L,o n++R⟩ := by
  have h := sweepL (table v) 3 [] [] [true] [true] 1 (by intro L R; rfl) n L R
  simpa [o] using h

theorem pairOne (v : Bool) (L R : List Bool) :
    run0 (table v) (pairTime v) ⟨1,true::L,pair++R⟩ =
      some ⟨1,true::(pair++L),R⟩ := by cases v <;> rfl

theorem pairSweep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (pairTime v*n) ⟨1,true::L,o (2*n)++R⟩ =
      some ⟨1,true::(o (2*n)++L),R⟩ := by
  have h := sweepR (table v) 1 [true] [] pair pair (pairTime v) (pairOne v) n L R
  simpa only [pair_rep,List.nil_append,List.cons_append] using h

def finTime (v : Bool) (r : Nat) : Nat := if r=0 ∨ v then 7 else 9

theorem pairFinish (v : Bool) (r : Nat) (hr : r≤1) (a : Nat) (X : List Bool) :
    run0 (table v) (finTime v r) ⟨1,true::(o a++X),o r⟩ =
      some (E (a+5) X) := by
  have h : r=0 ∨ r=1 := by omega
  rcases h with rfl|rfl <;> cases v <;> rfl

def half (a : Nat) : Nat := (a+2)/2
def rem (a : Nat) : Nat := (a+2)%2
def inc (a : Nat) : Nat := 2*half a+6
def packetTime (v : Bool) (a : Nat) : Nat := 1+a+1+pairTime v*half a+finTime v (rem a)

theorem packet (v : Bool) (a : Nat) (X : List Bool) :
    run0 (table v) (packetTime v a) (E a (Q++X)) = some (E (inc a) X) := by
  have h1 : run0 (table v) 1 (E a (Q++X)) =
      some ⟨3,o a++(Q++X),[true]⟩ := by rfl
  have h2 := Dscan v a (Q++X) [true]
  rw [o_snoc] at h2
  have h3 : run0 (table v) 1 ⟨3,Q++X,o (a+1)⟩ =
      some ⟨1,true::true::X,o (a+2)⟩ := by rfl
  have he : a+2=2*half a+rem a := by
    unfold half rem
    omega
  have h4 := pairSweep v (half a) (true::X) (o (rem a))
  rw [← o_add,← he] at h4
  have hx : o (2*half a)++true::X=o (2*half a+1)++X := by
    change o (2*half a)++([true]++X)=_
    rw [← List.append_assoc,o_snoc]
  rw [hx] at h4
  have hr : rem a≤1 := by unfold rem; omega
  have h5 := pairFinish v (rem a) hr (2*half a+1) X
  have h := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  exact h

theorem finish (v : Bool) (a z : Nat) :
    run0 (table v) (1+a+z) (E a (o z)) = some (D (a+z+1)) := by
  have h1 : run0 (table v) 1 (E a (o z)) =
      some ⟨3,o (a+z),[true]⟩ := by unfold E; rw [o_add]; rfl
  have h2 := Dscan v (a+z) [] [true]
  rw [o_snoc] at h2
  have h := join0 h1 (by simpa only [List.append_nil,D] using h2)
  rw [show 1+a+z=1+(a+z) by omega]
  exact h

def packetCost (v : Bool) (a : Nat) : Nat → Nat
  | 0 => 1+a+1
  | k+1 => packetTime v a+packetCost v (inc a) k

def packetOut (a : Nat) : Nat → Nat
  | 0 => a+2
  | k+1 => packetOut (inc a) k

theorem erase (v : Bool) (a k : Nat) :
    run0 (table v) (packetCost v a k) (E a (rep Q k++[true])) =
      some (D (packetOut a k)) := by
  induction k generalizing a with
  | zero =>
    have h := finish v a 1
    rw [show a+1+1=a+2 by omega] at h
    exact h
  | succ k ih =>
    have h := join0 (packet v a (rep Q k++[true])) (ih (inc a))
    simpa only [packetCost,packetOut,rep,List.append_assoc] using h

theorem forwardOne (v : Bool) (L R : List Bool) :
    run0 (table v) 3 ⟨2,true::L,triple++R⟩ =
      some ⟨2,true::(Q++L),R⟩ := by rfl

theorem enter (v : Bool) (k r : Nat) :
    run0 (table v) (2+3*k) (D (3*k+r)) =
      some ⟨2,true::(rep Q k++[true]),o r⟩ := by
  have h1 : run0 (table v) 2 (D (3*k+r)) =
      some ⟨2,[true,true],rep triple k++o r⟩ := by
    rw [triple_rep,← o_add]
    rfl
  have h2 := sweepR (table v) 2 [true] [] triple Q 3 (forwardOne v) k [true] (o r)
  exact join0 h1 (by simpa only [List.nil_append,List.cons_append] using h2)

def epochTime (v : Bool) (k r : Nat) : Nat :=
  if r=0 then 2+3*k+1+packetCost v 1 k
  else 2+3*k+7+packetCost v 2 (k+1)

def epochOut (k r : Nat) : Nat :=
  if r=0 then packetOut 1 k else packetOut 2 (k+1)

theorem epoch0 (v : Bool) (k : Nat) :
    run0 (table v) (epochTime v k 0) (D (3*k)) = some (D (epochOut k 0)) := by
  have h1 := enter v k 0
  have h2 : run0 (table v) 1 ⟨2,true::(rep Q k++[true]),[]⟩ =
      some (E 1 (rep Q k++[true])) := by rfl
  have h := join0 (join0 h1 h2) (erase v 1 k)
  exact h

theorem epoch2 (v : Bool) (k : Nat) :
    run0 (table v) (epochTime v k 2) (D (3*k+2)) = some (D (epochOut k 2)) := by
  have h1 := enter v k 2
  have h2 : run0 (table v) 7 ⟨2,true::(rep Q k++[true]),[true,true]⟩ =
      some (E 2 (rep Q (k+1)++[true])) := by
    simp only [rep,List.append_assoc]; rfl
  exact join0 (join0 h1 h2) (erase v 2 (k+1))

def final (k : Nat) : Z0 := ⟨5,false::true::true::(rep Q k++[true]),[]⟩
theorem hit (v : Bool) (k : Nat) :
    run0 (table v) (2+3*k+2) (D (3*k+1)) = some (final k) := by
  have h1 := enter v k 1
  have h2 : run0 (table v) 2 ⟨2,true::(rep Q k++[true]),[true]⟩ =
      some (final k) := by rfl
  exact join0 h1 h2

theorem seed (v : Bool) : run0 (table v) 11 ⟨0,[],[]⟩ = some (D 5) := by
  cases v <;> rfl

theorem R45E1 : run0 (table false) 105 ⟨0,[],[]⟩ = some (D 20) := by
  have h := epoch2 false 1
  rw [show 3*1+2=5 by decide,show epochTime false 1 2=94 by decide,
    show epochOut 1 2=20 by decide] at h
  have g := join0 (seed false) h
  rw [show 11+94=105 by decide] at g
  exact g

theorem R45E2 : run0 (table false) 829 ⟨0,[],[]⟩ = some (D 60) := by
  have h := epoch2 false 6
  rw [show 3*6+2=20 by decide,show epochTime false 6 2=724 by decide,
    show epochOut 6 2=60 by decide] at h
  have g := join0 (R45E1) h
  rw [show 105+724=829 by decide] at g
  exact g

theorem R45E3 : run0 (table false) 5877 ⟨0,[],[]⟩ = some (D 162) := by
  have h := epoch0 false 20
  rw [show 3*20=60 by decide,show epochTime false 20 0=5048 by decide,
    show epochOut 20 0=162 by decide] at h
  have g := join0 (R45E2) h
  rw [show 829+5048=5877 by decide] at g
  exact g

theorem R45E4 : run0 (table false) 41525 ⟨0,[],[]⟩ = some (D 434) := by
  have h := epoch0 false 54
  rw [show 3*54=162 by decide,show epochTime false 54 0=35648 by decide,
    show epochOut 54 0=434 by decide] at h
  have g := join0 (R45E3) h
  rw [show 5877+35648=41525 by decide] at g
  exact g

theorem R45E5 : run0 (table false) 296445 ⟨0,[],[]⟩ = some (D 1164) := by
  have h := epoch2 false 144
  rw [show 3*144+2=434 by decide,show epochTime false 144 2=254920 by decide,
    show epochOut 144 2=1164 by decide] at h
  have g := join0 (R45E4) h
  rw [show 41525+254920=296445 by decide] at g
  exact g

theorem R45E6 : run0 (table false) 2107637 ⟨0,[],[]⟩ = some (D 3106) := by
  have h := epoch0 false 388
  rw [show 3*388=1164 by decide,show epochTime false 388 0=1811192 by decide,
    show epochOut 388 0=3106 by decide] at h
  have g := join0 (R45E5) h
  rw [show 296445+1811192=2107637 by decide] at g
  exact g

theorem R45E7 : run0 (table false) 2110746 ⟨0,[],[]⟩ = some (final 1035) := by
  have h := hit false 1035
  rw [show 3*1035+1=3106 by decide,show 2+3*1035+2=3109 by decide] at h
  have g := join0 (R45E6) h
  rw [show 2107637+3109=2110746 by decide] at g
  exact g

theorem R46E1 : run0 (table true) 89 ⟨0,[],[]⟩ = some (D 20) := by
  have h := epoch2 true 1
  rw [show 3*1+2=5 by decide,show epochTime true 1 2=78 by decide,
    show epochOut 1 2=20 by decide] at h
  have g := join0 (seed true) h
  rw [show 11+78=89 by decide] at g
  exact g

theorem R46E2 : run0 (table true) 617 ⟨0,[],[]⟩ = some (D 60) := by
  have h := epoch2 true 6
  rw [show 3*6+2=20 by decide,show epochTime true 6 2=528 by decide,
    show epochOut 6 2=60 by decide] at h
  have g := join0 (R46E1) h
  rw [show 89+528=617 by decide] at g
  exact g

theorem R46E3 : run0 (table true) 4103 ⟨0,[],[]⟩ = some (D 162) := by
  have h := epoch0 true 20
  rw [show 3*20=60 by decide,show epochTime true 20 0=3486 by decide,
    show epochOut 20 0=162 by decide] at h
  have g := join0 (R46E2) h
  rw [show 617+3486=4103 by decide] at g
  exact g

theorem R46E4 : run0 (table true) 28193 ⟨0,[],[]⟩ = some (D 434) := by
  have h := epoch0 true 54
  rw [show 3*54=162 by decide,show epochTime true 54 0=24090 by decide,
    show epochOut 54 0=434 by decide] at h
  have g := join0 (R46E3) h
  rw [show 4103+24090=28193 by decide] at g
  exact g

theorem R46E5 : run0 (table true) 199013 ⟨0,[],[]⟩ = some (D 1164) := by
  have h := epoch2 true 144
  rw [show 3*144+2=434 by decide,show epochTime true 144 2=170820 by decide,
    show epochOut 144 2=1164 by decide] at h
  have g := join0 (R46E4) h
  rw [show 28193+170820=199013 by decide] at g
  exact g

theorem R46E6 : run0 (table true) 1408803 ⟨0,[],[]⟩ = some (D 3106) := by
  have h := epoch0 true 388
  rw [show 3*388=1164 by decide,show epochTime true 388 0=1209790 by decide,
    show epochOut 388 0=3106 by decide] at h
  have g := join0 (R46E5) h
  rw [show 199013+1209790=1408803 by decide] at g
  exact g

theorem R46E7 : run0 (table true) 1411912 ⟨0,[],[]⟩ = some (final 1035) := by
  have h := hit true 1035
  rw [show 3*1035+1=3106 by decide,show 2+3*1035+2=3109 by decide] at h
  have g := join0 (R46E6) h
  rw [show 1408803+3109=1411912 by decide] at g
  exact g

def time (v : Bool) : Nat := if v then 1411912 else 2110746

theorem firstHole (v : Bool) :
    run0 (table v) (time v) ⟨0,[],[]⟩ = some (final 1035) := by
  cases v
  · exact R45E7
  · exact R46E7

theorem rest (v : Bool) : ∀ s : Slot,
    s ≠ ((5 : Fin 6),false) → ∃ mv, table v s = some (some mv) := by
  intro s hs
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b
  all_goals first | (exact False.elim (hs rfl)) | (exact ⟨_,rfl⟩)

theorem halterExact (v : Bool) (M : Machine) (hm : compatible (table v) M)
    (k : Nat) (hk : HaltsAfter M k) : k = time v := by
  obtain ⟨c,hc,hs⟩ := query_of_run _ _ _ (firstHole v) M hm
  have hs' : readSlot c = ((5 : Fin 6),false) := by exact hs
  cases ht : M (5,false) with
  | none =>
    have hn := haltAt M (time v) c hc (by rw [hs',ht])
    exact halting_time_unique M k (time v) hk hn
  | some mv =>
    have hn := totalNever M (by
      intro s
      by_cases he : s = ((5 : Fin 6),false)
      · subst s; exact ⟨mv,ht⟩
      · obtain ⟨u,hu⟩ := rest v s he
        exact ⟨u,hm s _ hu⟩)
    have h := hn (k+1)
    rw [hk.2] at h
    exact False.elim (Bool.noConfusion h)

theorem safe (v : Bool) (M : Machine) (hm : compatible (table v) M) :
    WeightedBound 24000000 M := by
  intro k d hk hd
  have he := halterExact v M hm k hk
  obtain ⟨s,hp⟩ := (mem_delays_iff (firstOne_terminal (table v) (by rfl) M hm)).mp hd
  have h5 := terminal_delay_le_five hp
  cases v <;> simp [time] at he <;> omega

namespace R45
def table : PartialMachine := BB6.Agent32Raw30OneREOneLDLate.table false
theorem safe (M : Machine) (hm : compatible table M) : WeightedBound 24000000 M :=
  BB6.Agent32Raw30OneREOneLDLate.safe false M hm
theorem cover : Cover (WeightedBound 24000000) table := Cover.leaf table safe
#print axioms cover
end R45

namespace R46
def table : PartialMachine := BB6.Agent32Raw30OneREOneLDLate.table true
theorem safe (M : Machine) (hm : compatible table M) : WeightedBound 24000000 M :=
  BB6.Agent32Raw30OneREOneLDLate.safe true M hm
theorem cover : Cover (WeightedBound 24000000) table := Cover.leaf table safe
#print axioms cover
end R46

#print axioms packet
#print axioms firstHole
#print axioms halterExact
end BB6.Agent32Raw30OneREOneLDLate
