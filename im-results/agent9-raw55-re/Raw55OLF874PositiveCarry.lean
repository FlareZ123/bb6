
import Raw55OLF874ZeroCarry

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55OLF874PositiveCarry
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55OLF874Macro
open BB6.Agent9Raw55OLF874Packets BB6.Agent9Raw55OLF874Alternating
open BB6.Agent9Raw55OLF874Heterogeneous BB6.Agent9Raw55OLF874FlagTurn
open BB6.Agent9Raw55OLF874ZeroCarry

def F (l r : List Bool) : Z0 := ⟨5,l,r⟩

/-- Two arbitrary-tail caps plus the existing 60-step pump extend a
    finite boundary computation to every alternating length in its class. -/
theorem expand (d : Nat) (u p : List Bool) (c : Nat) (hc : 5 ≤ c)
    (base : ∀ L R, run0 table c
      (B ([true] ++ rep alt (2+d) ++ u ++ L) (alt++R)) =
      some (F L (p++R)))
    (finish : ∀ L R, run0 table (c-5)
      (B (pair ++ rep alt d ++ u ++ L) (U++R)) =
      some (F L (p++alt++R)))
    (t : Nat) (L R : List Bool) :
    run0 table (c+60*t)
      (B ([true] ++ rep alt (2+3*t+d) ++ u ++ L) (alt++R)) =
      some (F L (p++rep S t++R)) := by
  cases t with
  | zero =>
    simpa only [Nat.mul_zero,Nat.add_zero,rep,List.nil_append,List.append_assoc] using base L R
  | succ t =>
    have h1 := start65 (rep triple t ++ rep alt d ++ u ++ L) R
    have h2 := pump t (rep alt d ++ u ++ L) (X++R)
    have h3 := finish L (rep W t ++ X ++ R)
    have h := join0 (join0 h1 (by simpa only [List.append_assoc] using h2))
      (by simpa only [List.append_assoc] using h3)
    have he : rep alt 5 ++ rep triple t ++ rep alt d = rep alt (2+3*(t+1)+d) := by
      rw [rep_triple,← rep_add,← rep_add]
      congr 1
      omega
    have hleft : [true] ++ rep alt 5 ++ (rep triple t ++ rep alt d ++ u ++ L) =
        [true] ++ rep alt (2+3*(t+1)+d) ++ u ++ L := by
      rw [← he]
      simp only [List.append_assoc]
    have hright : p ++ alt ++ (rep W t ++ X ++ R) = p ++ rep S (t+1) ++ R := by
      rw [← rotateWX]
      simp only [List.append_assoc]
    have hcost : 65+60*t+(c-5)=c+60*(t+1) := by omega
    simp only [List.append_assoc] at hright
    rw [hcost,hleft,hright] at h
    simpa only [List.append_assoc] using h

def evenCost : Phase → Nat
  | .p0 => 61
  | .p1 => 69
  | .p2 => 69
def evenPrefix : Phase → List Bool
  | .p0 => [true,false,true,false,false,true,false,false,true]
  | .p1 => [true,false,true,false,true,false,false,true,false,false,true]
  | .p2 => [false,false,false,true,false,false,false,false,false,true,false,false,true]

def oddSuffix : List Bool := [false,false,true,true]
def oddCost : Phase → Nat
  | .p0 => 63
  | .p1 => 71
  | .p2 => 71
def oddPrefix : Phase → List Bool
  | .p0 => [true,false,true,false,true,false,false,true,false,false,true]
  | .p1 => [true,false,true,false,true,false,true,false,false,true,false,false,true]
  | .p2 => [true,false,false,false,false,true,false,false,false,false,false,true,false,false,true]

theorem evenBase (d : Phase) (L R : List Bool) :
    run0 table (evenCost d) (B ([true] ++ rep alt (2+d.idx) ++ zz ++ L) (alt++R)) =
      some (F L (evenPrefix d++R)) := by
  cases d <;> rfl
theorem evenFinish (d : Phase) (L R : List Bool) :
    run0 table (evenCost d-5) (B (pair ++ rep alt d.idx ++ zz ++ L) (U++R)) =
      some (F L (evenPrefix d++alt++R)) := by
  cases d <;> rfl
theorem evenExpand (d : Phase) (t : Nat) (L R : List Bool) :
    run0 table (evenCost d+60*t)
      (B ([true] ++ rep alt (2+3*t+d.idx) ++ zz ++ L) (alt++R)) =
      some (F L (evenPrefix d++rep S t++R)) :=
  expand d.idx zz (evenPrefix d) (evenCost d) (by cases d <;> decide)
    (evenBase d) (evenFinish d) t L R

theorem singleAlt (L R : List Bool) :
    run0 table 19 (B ([true]++alt++zz++L) (alt++R)) =
      some (F L ([false,false,false,true,false,false,true]++R)) := by rfl

/-- All positive even-length run followers, with a single alternating pair. -/
theorem evenOne (h : Nat) (L R : List Bool) :
    run0 table (2*(h+1)+19)
      (B (rep pair (h+1) ++ [true] ++ alt ++ zz ++ L) (Y++R)) =
      some (F L ([false,false,false,true,false,false,true]++rep alt h++Y++R)) := by
  have h1 := left_pairs (h+1) ([true]++alt++zz++L) (Y++R)
  have h2 := singleAlt L (rep alt h++Y++R)
  have h := join0 h1 (by simpa only [rep,List.append_assoc] using h2)
  simpa only [List.append_assoc] using h

/-- All positive even-length run followers, with at least two alternating pairs. -/
theorem evenMany (h t : Nat) (d : Phase) (L R : List Bool) :
    run0 table (2*(h+1)+evenCost d+60*t)
      (B (rep pair (h+1) ++ [true] ++ rep alt (2+3*t+d.idx) ++ zz ++ L) (Y++R)) =
      some (F L (evenPrefix d++rep S t++rep alt h++Y++R)) := by
  have h1 := left_pairs (h+1) ([true]++rep alt (2+3*t+d.idx)++zz++L) (Y++R)
  have h2 := evenExpand d t L (rep alt h++Y++R)
  have hh := join0 h1 (by simpa only [rep,List.append_assoc] using h2)
  rw [show 2*(h+1)+(evenCost d+60*t)=2*(h+1)+evenCost d+60*t by omega] at hh
  simpa only [List.append_assoc] using hh

theorem oddBase (d : Phase) (L R : List Bool) :
    run0 table (oddCost d) (B ([true] ++ rep alt (2+d.idx) ++ oddSuffix ++ L) (alt++R)) =
      some (F L (oddPrefix d++R)) := by
  cases d <;> rfl
theorem oddFinish (d : Phase) (L R : List Bool) :
    run0 table (oddCost d-5) (B (pair ++ rep alt d.idx ++ oddSuffix ++ L) (U++R)) =
      some (F L (oddPrefix d++alt++R)) := by
  cases d <;> rfl
theorem oddExpand (d : Phase) (t : Nat) (L R : List Bool) :
    run0 table (oddCost d+60*t)
      (B ([true] ++ rep alt (2+3*t+d.idx) ++ oddSuffix ++ L) (alt++R)) =
      some (F L (oddPrefix d++rep S t++R)) :=
  expand d.idx oddSuffix (oddPrefix d) (oddCost d) (by cases d <;> decide)
    (oddBase d) (oddFinish d) t L R

/-- A positive alternating follower after an odd run: consume its first
    alternating pair, retaining the rest of the left suffix. -/
theorem oddFeed (n : Nat) (L R : List Bool) :
    run0 table (4*n+17) (B (rep pair (n+1) ++ alt ++ L) (Y++R)) =
      some (B ([true]++rep alt (n+2)++oddSuffix++L) (alt++K0++R)) := by
  have h1 := left_pairs (n+1) (alt++L) (Y++R)
  have h2 := bounce (n+2) (true::L) (K0++R)
  have h2' : run0 table (9+2*(n+2)) (B (alt++L) (rep alt (n+1)++Y++R)) =
      some (B ([true,true,true,false]++rep revAlt (n+2)++[false,true,true]++L) (K0++R)) := by
    rw [splitY]
    simpa only [alt,List.append_assoc,List.cons_append,List.nil_append] using h2
  have h3 : run0 table 2 (B ([true,true,true,false]++rep revAlt (n+2)++[false,true,true]++L) (K0++R)) =
      some (B ([true,false]++rep revAlt (n+2)++[false,true,true]++L) (alt++K0++R)) := by
    simp only [List.append_assoc]
    rfl
  have h := join0 (join0 h1 (by simpa only [List.append_assoc] using h2')) h3
  have he : [true,false]++rep revAlt (n+2)++[false,true,true]++L =
      [true]++rep alt (n+2)++oddSuffix++L := by
    calc
      _ = [true]++([false]++rep revAlt (n+2))++[false,true,true]++L := by
        simp only [List.append_assoc]; rfl
      _ = _ := by rw [rotate_alt]; simp only [oddSuffix,List.append_assoc]; rfl
  rw [he,show 2*(n+1)+(9+2*(n+2))+2=4*n+17 by omega] at h
  simpa only [List.append_assoc] using h

/-- The odd run is consumed for every residue and every number of
    alternating pairs in the remaining suffix. -/
theorem oddEntry (t : Nat) (d : Phase) (L R : List Bool) :
    run0 table (4*d.idx+17+oddCost d+72*t)
      (B (rep pair (3*t+d.idx+1)++alt++L) (Y++R)) =
      some (F L (oddPrefix d++rep S t++K0++R)) := by
  have h1 := oddFeed (3*t+d.idx) L R
  have h2 := oddExpand d t L (K0++R)
  have h := join0 h1 (by simpa only [Nat.add_comm (3*t+d.idx) 2,Nat.add_assoc,List.append_assoc] using h2)
  rw [show 4*(3*t+d.idx)+17+(oddCost d+60*t)=4*d.idx+17+oddCost d+72*t by omega] at h
  simpa only [List.append_assoc] using h


inductive Small where
  | s0 | s1 | s2 | s3 | s4
  deriving DecidableEq

def Small.idx : Small → Nat
  | .s0 => 0
  | .s1 => 1
  | .s2 => 2
  | .s3 => 3
  | .s4 => 4

def smallFCost : Phase → Small → Nat
  | .p0,.s0 => 40
  | .p0,.s1 => 18
  | .p0,.s2 => 60
  | .p0,.s3 => 68
  | .p0,.s4 => 68
  | .p1,.s0 => 84
  | .p1,.s1 => 18
  | .p1,.s2 => 60
  | .p1,.s3 => 68
  | .p1,.s4 => 68
  | .p2,.s0 => 18
  | .p2,.s1 => 18
  | .p2,.s2 => 70
  | .p2,.s3 => 78
  | .p2,.s4 => 78

def smallFState : Phase → Small → Fin 6
  | .p0,.s0 => 1
  | .p0,.s1 => 5
  | .p0,.s2 => 5
  | .p0,.s3 => 5
  | .p0,.s4 => 5
  | .p1,.s0 => 1
  | .p1,.s1 => 5
  | .p1,.s2 => 5
  | .p1,.s3 => 5
  | .p1,.s4 => 5
  | .p2,.s0 => 5
  | .p2,.s1 => 5
  | .p2,.s2 => 5
  | .p2,.s3 => 5
  | .p2,.s4 => 5

def smallFPrefix : Phase → Small → List Bool
  | .p0,.s0 => [false,true,false,false,false,false,true,false,false,true,false,false,true]
  | .p0,.s1 => [false,false,false,true,false,false,true,false,true,false,false,true,false,false,true]
  | .p0,.s2 => [true,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,true]
  | .p0,.s3 => [true,false,true,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,true]
  | .p0,.s4 => [false,false,false,true,false,false,false,false,false,true,false,false,true,false,true,false,false,true,false,false,true]
  | .p1,.s0 => [false,true,false,true,false,true,false,false,true,false,false,true,false,false,true]
  | .p1,.s1 => [false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true]
  | .p1,.s2 => [true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true]
  | .p1,.s3 => [true,false,true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true]
  | .p1,.s4 => [false,false,false,true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true]
  | .p2,.s0 => [true,false,true,false,true,false,false,true,false,false,false,false,false,true,false,false,true]
  | .p2,.s1 => [false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,false,true]
  | .p2,.s2 => [true,false,true,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true,false,false,true]
  | .p2,.s3 => [true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true,false,false,true]
  | .p2,.s4 => [false,false,false,true,false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true,false,false,true]


theorem smallF (d : Phase) (n : Small) (L R : List Bool) :
    run0 table (smallFCost d n) (F (rep alt n.idx++zz++L) (oddPrefix d++R)) =
      some ⟨smallFState d n,L,smallFPrefix d n++R⟩ := by
  cases d <;> cases n <;> rfl

def startFCost : Phase → Nat
  | .p0 => 64
  | .p1 => 64
  | .p2 => 74
def startFTail : Phase → List Bool
  | .p0 => [true,false,false,true,false,true,false,false,true,false,false,true]
  | .p1 => [true,false,false,true,false,true,false,true,false,false,true,false,false,true]
  | .p2 => [true,false,false,true,false,true,true,false,false,false,false,false,true,false,false,true]

theorem startF (d : Phase) (L R : List Bool) :
    run0 table (startFCost d) (F (rep alt 5++L) (oddPrefix d++R)) =
      some (B (pair++L) (U++startFTail d++R)) := by
  cases d <;> rfl

/-- After the five-pair entry, every three alternating pairs are consumed
    by the same 60-step pump. The finite exit is the even-phase cap. -/
theorem longF (d e : Phase) (t : Nat) (L R : List Bool) :
    run0 table (startFCost d+60*t+(evenCost e-5))
      (F (rep alt (5+3*t+e.idx)++zz++L) (oddPrefix d++R)) =
      some (F L (evenPrefix e++alt++rep W t++startFTail d++R)) := by
  have h1 := startF d (rep triple t++rep alt e.idx++zz++L) R
  have h2 := pump t (rep alt e.idx++zz++L) (startFTail d++R)
  have h3 := evenFinish e L (rep W t++startFTail d++R)
  have h := join0 (join0 h1 (by simpa only [List.append_assoc] using h2))
    (by simpa only [List.append_assoc] using h3)
  have he : rep alt 5++rep triple t++rep alt e.idx = rep alt (5+3*t+e.idx) := by
    rw [rep_triple,← rep_add,← rep_add]
  have hl : rep alt 5++(rep triple t++rep alt e.idx++zz++L) =
      rep alt (5+3*t+e.idx)++zz++L := by
    rw [← he]
    simp only [List.append_assoc]
  rw [hl] at h
  simpa only [List.append_assoc] using h

/-- Complete odd-length run follower with one to five alternating pairs. -/
theorem oddSmall (d : Phase) (t : Nat) (n : Small) (L R : List Bool) :
    run0 table (4*d.idx+17+oddCost d+72*t+smallFCost d n)
      (B (rep pair (3*t+d.idx+1)++alt++rep alt n.idx++zz++L) (Y++R)) =
      some ⟨smallFState d n,L,smallFPrefix d n++rep S t++K0++R⟩ := by
  have h1 := oddEntry t d (rep alt n.idx++zz++L) R
  have h2 := smallF d n L (rep S t++K0++R)
  have h := join0 h1 (by simpa only [List.append_assoc] using h2)
  simpa only [List.append_assoc] using h

/-- Complete odd-length run follower with at least six alternating pairs. -/
theorem oddLong (d e : Phase) (t u : Nat) (L R : List Bool) :
    run0 table (4*d.idx+17+oddCost d+72*t+startFCost d+60*u+(evenCost e-5))
      (B (rep pair (3*t+d.idx+1)++alt++rep alt (5+3*u+e.idx)++zz++L) (Y++R)) =
      some (F L (evenPrefix e++alt++rep W u++startFTail d++rep S t++K0++R)) := by
  have h1 := oddEntry t d (rep alt (5+3*u+e.idx)++zz++L) R
  have h2 := longF d e u L (rep S t++K0++R)
  have h := join0 h1 (by simpa only [List.append_assoc] using h2)
  rw [show 4*d.idx+17+oddCost d+72*t+(startFCost d+60*u+(evenCost e-5)) =
      4*d.idx+17+oddCost d+72*t+startFCost d+60*u+(evenCost e-5) by omega] at h
  simpa only [List.append_assoc] using h

#print axioms expand
#print axioms evenOne
#print axioms evenMany
#print axioms oddEntry
#print axioms smallF
#print axioms longF
#print axioms oddSmall
#print axioms oddLong


theorem pair_replicate (n : Nat) :
    rep pair n = List.replicate (2*n) true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih,show 2*(n+1)=2*n+2 by omega,show 2*n+2=2*n+1+1 by omega]
    simp only [pair,List.replicate_succ,List.cons_append,List.nil_append]

theorem replicate_snoc (n : Nat) :
    List.replicate n true ++ [true] = List.replicate (n+1) true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append]
    rw [ih]
    rfl

def phaseOf (n : Nat) : Phase :=
  if n%3=0 then .p0 else if n%3=1 then .p1 else .p2

theorem phaseOf_idx (n : Nat) : (phaseOf n).idx = n%3 := by
  have hn := Nat.mod_lt n (by decide : 0<3)
  by_cases h0 : n%3=0
  · simp [phaseOf,h0,Phase.idx]
  · by_cases h1 : n%3=1
    · simp [phaseOf,h0,h1,Phase.idx]
    · have h2 : n%3=2 := by omega
      simp [phaseOf,h0,h1,Phase.idx,h2]

theorem small_of (n : Nat) (hn : n<5) : ∃ s : Small, s.idx=n := by
  have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨.s0,rfl⟩
  · exact ⟨.s1,rfl⟩
  · exact ⟨.s2,rfl⟩
  · exact ⟨.s3,rfl⟩
  · exact ⟨.s4,rfl⟩

/-- All positive alternating followers, every a,b≥1. The input includes the
    one-bit carry from the previous cluster; the whole next cluster is consumed.
    Arbitrary external tails are retained. The four explicit theorems above
    supply exact costs and endpoints, while this theorem checks exhaustivity. -/
theorem positiveFollower (a b : Nat) (ha : 1≤a) (hb : 1≤b) (L R : List Bool) :
    ∃ c : Nat, ∃ q : Fin 6, ∃ p : List Bool, 0<c ∧
      run0 table c
        (B (List.replicate (a+1) true++rep alt b++zz++L) (Y++R)) =
      some ⟨q,L,p++R⟩ := by
  by_cases he : a%2=0
  · let h := a/2-1
    have hh : a=2*(h+1) := by
      have hm := Nat.mod_add_div a 2
      dsimp [h]
      omega
    have hp : rep pair (h+1)++[true] = List.replicate (a+1) true := by
      rw [pair_replicate,replicate_snoc,hh]
    by_cases h1 : b=1
    · subst b
      refine ⟨2*(h+1)+19,5,[false,false,false,true,false,false,true]++rep alt h++Y,by omega,?_⟩
      have H := evenOne h L R
      rw [← hp]
      simpa only [List.append_assoc,rep,List.append_nil,F] using H
    · let d := phaseOf (b-2)
      let t := (b-2)/3
      have hd : d.idx=(b-2)%3 := phaseOf_idx _
      have hm := Nat.mod_add_div (b-2) 3
      have hb' : b=2+3*t+d.idx := by
        dsimp [t]
        omega
      refine ⟨2*(h+1)+evenCost d+60*t,5,evenPrefix d++rep S t++rep alt h++Y,by omega,?_⟩
      rw [hb',← hp]
      simpa only [F,List.append_assoc] using evenMany h t d L R
  · let n := (a-1)/2
    have hn : a=2*n+1 := by
      have hm := Nat.mod_add_div a 2
      have hl := Nat.mod_lt a (by decide : 0<2)
      dsimp [n]
      omega
    let d := phaseOf n
    let t := n/3
    have hd : d.idx=n%3 := phaseOf_idx _
    have hm := Nat.mod_add_div n 3
    have hp : rep pair (3*t+d.idx+1) = List.replicate (a+1) true := by
      rw [pair_replicate]
      congr 1
      dsimp [t]
      omega
    by_cases hs : b≤5
    · obtain ⟨s,hs'⟩ := small_of (b-1) (by omega)
      have hb' : b=s.idx+1 := by omega
      refine ⟨4*d.idx+17+oddCost d+72*t+smallFCost d s,
        smallFState d s,smallFPrefix d s++rep S t++K0,by omega,?_⟩
      rw [← hp,hb']
      simpa only [rep,List.append_assoc] using oddSmall d t s L R
    · let e := phaseOf (b-6)
      let u := (b-6)/3
      have he' : e.idx=(b-6)%3 := phaseOf_idx _
      have hm' := Nat.mod_add_div (b-6) 3
      have hb' : b=(5+3*u+e.idx)+1 := by
        dsimp [u]
        omega
      refine ⟨4*d.idx+17+oddCost d+72*t+startFCost d+60*u+(evenCost e-5),5,
        evenPrefix e++alt++rep W u++startFTail d++rep S t++K0,by omega,?_⟩
      rw [← hp,hb']
      simpa only [F,rep,List.append_assoc] using oddLong d e t u L R

#print axioms positiveFollower

end BB6.Agent9Raw55OLF874PositiveCarry
