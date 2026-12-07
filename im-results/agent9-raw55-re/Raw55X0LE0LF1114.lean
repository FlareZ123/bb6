import SweepPumping
import OneHoleFirstQuery
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent25Raw55X0LE1114
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => none
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨true,true,3⟩)
  | _,_ => none

def zeros (n : Nat) : List Bool := List.replicate n false

theorem zeros_add (a b : Nat) : zeros (a+b) = zeros a ++ zeros b := by
  induction a with
  | zero => simp [zeros]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [zeros,List.replicate_succ] at *
    rw [ih]
    rfl

def gaps : List Nat → List Bool
  | [] => []
  | k::ks => zeros (3*k+2) ++ true::gaps ks

def bitsL : List Bool → List Bool
  | [] => []
  | b::bs => false::b::bitsL bs

def A0 (L R : List Bool) : Z0 := ⟨0,false::L,R⟩
def A1 (L R : List Bool) : Z0 := ⟨0,true::L,R⟩
def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def P : List Bool := [true,false,true]
def pp : List Bool := [true,true]
def zz : List Bool := [false,false]

theorem gap_succ (n : Nat) (gs : List Nat) :
    gaps ((n+1)::gs) = [false,false,false] ++ gaps (n::gs) := by
  unfold gaps
  rw [show 3*(n+1)+2=3+(3*n+2) by omega,zeros_add]
  rfl

theorem push_right (L R : List Bool) :
    run0 table 7 (A0 L (true::false::false::true::false::R)) =
      some (A0 (P++L) (true::false::R)) := by rfl

theorem push_last (L : List Bool) :
    run0 table 7 (A0 L (true::gaps [0])) =
      some (A0 (P++L) [true,false]) := by rfl

theorem term_pad (L : List Bool) :
    run0 table 10 (A0 L [true,false]) =
      some (A1 L (true::gaps [0])) := by rfl

theorem gap_explicit (n : Nat) (gs : List Nat) :
    gaps (n::gs) = false::false::(zeros (3*n) ++ true::gaps gs) := by
  rw [gaps,show 3*n+2=2+3*n by omega,zeros_add]
  simp only [show zeros 2 = [false,false] by rfl,List.cons_append,List.nil_append]

theorem pop_left (L R : List Bool) :
    run0 table 11 (A1 (P++L) (true::false::false::R)) =
      some (A1 L (true::false::false::false::false::false::R)) := by rfl

theorem pop_gap (L : List Bool) (n : Nat) (gs : List Nat) :
    run0 table 11 (A1 (P++L) (true::gaps (n::gs))) =
      some (A1 L (true::gaps ((n+1)::gs))) := by
  rw [gap_succ,gap_explicit]
  exact pop_left L (zeros (3*n) ++ true::gaps gs)

theorem term_end (L : List Bool) :
    run0 table 10 (A0 L [true]) = some (A1 L (true::gaps [0])) := by rfl

theorem term_gap (L : List Bool) (n : Nat) (gs : List Nat) :
    run0 table 10 (A0 L (true::gaps ((n+1)::gs))) =
      some (A1 L (true::gaps (0::n::gs))) := by
  rw [gap_succ]
  rfl

/-- Sweep over the initial zero-valued gap blocks, reverse their
    physical packets, and return a positive-size first gap if the
    original gap list started with zero. -/
theorem gather (L : List Bool) (g : List Nat) :
    ∃ c n gs, 0<c ∧
      run0 table c (A0 L (true::gaps g)) = some (A1 L (true::gaps (n::gs))) ∧
      (g.head? = some 0 → 0<n) := by
  induction g generalizing L with
  | nil =>
    exact ⟨10,0,[],by omega,term_end L,by simp⟩
  | cons n gs ih =>
    cases n with
    | zero =>
      cases gs with
      | nil =>
        have h := join0 (join0 (push_last L) (term_pad (P++L))) (pop_gap L 0 [])
        exact ⟨28,1,[],by omega,h,by intro; omega⟩
      | cons a rest =>
        obtain ⟨c,k,rest',hc,h,_⟩ := ih (P++L)
        have h1 : run0 table 7 (A0 L (true::gaps (0::a::rest))) =
            some (A0 (P++L) (true::gaps (a::rest))) := by
          rw [gaps,gap_explicit]
          exact push_right L (false::(zeros (3*a) ++ true::gaps rest))
        have h2 := join0 h1 h
        have h3 := join0 h2 (pop_gap L k rest')
        exact ⟨7+c+11,k+1,rest',by omega,h3,by intro; omega⟩
    | succ k =>
      exact ⟨10,0,k::gs,by omega,term_gap L k gs,by simp⟩

theorem b_step (L R : List Bool) :
    run0 table 2 (B (true::L) (pp++R)) =
      some (B (true::zz++L) R) := by rfl

theorem b_tail (L R : List Bool) :
    run0 table 1 (B (true::L) (false::R)) =
      some (B (false::false::L) R) := by rfl

theorem turn_finish (L R : List Bool) :
    run0 table 8 (B (false::false::false::false::L) (false::false::false::false::R)) =
      some (A0 (false::L) (true::false::false::true::false::false::R)) := by rfl

theorem zz_shift (k : Nat) :
    rep zz k ++ [false] = false::rep zz k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep,List.append_assoc,ih]
    rfl

theorem pp_shift (k : Nat) :
    true::rep pp k = rep pp k ++ [true] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep,List.append_assoc,← ih]
    rfl

theorem odd_core (k n : Nat) (L : List Bool) (gs : List Nat) :
    run0 table (2*k+11)
      (B (true::true::L) (rep pp (k+1) ++ gaps ((n+1)::gs))) =
      some (A0 (rep zz k ++ false::true::L) (true::gaps (0::n::gs))) := by
  have h1 := sweepR table 1 [true] [] pp zz 2
    (by intro L R; exact b_step L R) (k+1) (true::L) (gaps ((n+1)::gs))
  have hg : gaps ((n+1)::gs) = false::false::false::false::false::(zeros (3*n) ++ true::gaps gs) := by
    rw [gap_succ,gap_explicit]
    rfl
  have h1' : run0 table (2*(k+1))
      (B (true::true::L) (rep pp (k+1) ++ gaps ((n+1)::gs))) =
      some (B (true::(rep zz (k+1) ++ true::L)) (gaps ((n+1)::gs))) := by
    simpa only [B,List.nil_append,List.cons_append] using h1
  have h2 := b_tail (rep zz (k+1) ++ true::L)
    (false::false::false::false::(zeros (3*n) ++ true::gaps gs))
  have h2' : run0 table 1 (B (true::(rep zz (k+1) ++ true::L)) (gaps ((n+1)::gs))) =
    some (B (false::false::(rep zz (k+1) ++ true::L))
      (false::false::false::false::(zeros (3*n) ++ true::gaps gs))) := by
    rw [hg]; exact h2
  have h3 := turn_finish (rep zz k ++ true::L) (zeros (3*n) ++ true::gaps gs)
  have he : rep zz (k+1) ++ true::L = false::false::(rep zz k ++ true::L) := by rfl
  have h3' : run0 table 8 (B (false::false::(rep zz (k+1) ++ true::L))
      (false::false::false::false::(zeros (3*n) ++ true::gaps gs))) =
    some (A0 (rep zz k ++ false::true::L) (true::gaps (0::n::gs))) := by
    rw [he]
    have hl : false::(rep zz k ++ true::L) = rep zz k ++ false::true::L := by
      have hh := congrArg (· ++ true::L) (zz_shift k)
      simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using hh.symm
    have hr : gaps (0::n::gs) = false::false::true::false::false::(zeros (3*n) ++ true::gaps gs) := by
      rw [gaps,gap_explicit]
      rfl
    rw [hr]
    simpa only [hl] using h3
  have h := join0 (join0 h1' h2') h3'
  rw [show 2*k+11=2*(k+1)+1+8 by omega]
  exact h

theorem odd_start (k n : Nat) (L : List Bool) (gs : List Nat) :
    run0 table (2*k+12)
      (A0 L (true::(rep pp (k+1) ++ gaps ((n+1)::gs)))) =
      some (A0 (rep zz k ++ false::true::L) (true::gaps (0::n::gs))) := by
  have h1 : run0 table 1 (A0 L (true::(rep pp (k+1) ++ gaps ((n+1)::gs)))) =
      some (B (true::true::L) (rep pp (k+1) ++ gaps ((n+1)::gs))) := by rfl
  have h := join0 h1 (odd_core k n L gs)
  rw [show 2*k+12=1+(2*k+11) by omega]
  exact h

theorem odd_start_empty (k n : Nat) (gs : List Nat) :
    run0 table (2*k+12)
      (⟨0,[],true::(rep pp (k+1) ++ gaps ((n+1)::gs))⟩ : Z0) =
      some (A0 (rep zz k ++ [false,true]) (true::gaps (0::n::gs))) := by
  have h1 : run0 table 1 (⟨0,[],true::(rep pp (k+1) ++ gaps ((n+1)::gs))⟩ : Z0) =
      some (B [true,true] (rep pp (k+1) ++ gaps ((n+1)::gs))) := by rfl
  have h := join0 h1 (odd_core k n [] gs)
  rw [show 2*k+12=1+(2*k+11) by omega]
  exact h

theorem bits_append (a b : List Bool) : bitsL (a++b) = bitsL a ++ bitsL b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append,bitsL,ih]

theorem bits_zeros (k : Nat) : bitsL (List.replicate k false) = rep zz k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ,bitsL,ih,rep]
    rfl

theorem bits_new (k : Nat) (bs : List Bool) :
    bitsL (List.replicate k false ++ true::bs) = rep zz k ++ false::true::bitsL bs := by
  rw [bits_append,bits_zeros]
  rfl

/-- Carry through an arbitrary finite binary left stack.  All right
    gap lengths are 2 mod 3 and the first gap is at least 5. -/
theorem carry (bs : List Bool) (k n : Nat) (gs : List Nat) :
    ∃ c bs', 0<c ∧
      run0 table c (A1 (bitsL bs) (true::(rep pp k ++ gaps ((n+1)::gs)))) =
      some (A0 (bitsL bs') (true::gaps (0::n::gs))) := by
  induction bs generalizing k with
  | nil =>
    have h1 : run0 table 2 (A1 (bitsL []) (true::(rep pp k ++ gaps ((n+1)::gs)))) =
      some (⟨0,[],true::(rep pp (k+1) ++ gaps ((n+1)::gs))⟩ : Z0) := by rfl
    have h2 := odd_start_empty k n gs
    have h := join0 h1 h2
    refine ⟨2+(2*k+12),List.replicate k false ++ [true],by omega,?_⟩
    rw [bits_new]
    exact h
  | cons b bs ih =>
    cases b
    · have h1 : run0 table 2 (A1 (bitsL (false::bs)) (true::(rep pp k ++ gaps ((n+1)::gs)))) =
        some (A0 (bitsL bs) (true::(rep pp (k+1) ++ gaps ((n+1)::gs)))) := by rfl
      have h := join0 h1 (odd_start k n (bitsL bs) gs)
      refine ⟨2+(2*k+12),List.replicate k false ++ true::bs,by omega,?_⟩
      rw [bits_new]
      exact h
    · have h1 : run0 table 2 (A1 (bitsL (true::bs)) (true::(rep pp k ++ gaps ((n+1)::gs)))) =
        some (A1 (bitsL bs) (true::(rep pp (k+1) ++ gaps ((n+1)::gs)))) := by rfl
      obtain ⟨c,bs',hc,h2⟩ := ih (k+1)
      exact ⟨2+c,bs',by omega,join0 h1 h2⟩

def frame (bs : List Bool) (g : List Nat) : Z0 := A0 (bitsL bs) (true::gaps (0::g))

theorem seed : run0 table 50 ⟨0,[],[]⟩ = some (frame [true,true] []) := by rfl

theorem return_closed (bs : List Bool) (g : List Nat) :
    ∃ c bs' g', 0<c ∧ run0 table c (frame bs g) = some (frame bs' g') := by
  obtain ⟨c,n,gs,hc,h1,hp⟩ := gather (bitsL bs) (0::g)
  have hn := hp (by rfl)
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨d,bs',hd,h2⟩ := carry bs 0 n gs
    exact ⟨c+d,bs',n::gs,by omega,join0 h1 h2⟩

open BB6Coverage.FAR BB6.Agent13BlankDelay

theorem exists_pick (x : List Bool × List Nat) : ∃ y : Nat × (List Bool × List Nat),
    0 < y.1 ∧ run0 table y.1 (frame x.1 x.2) = some (frame y.2.1 y.2.2) := by
  obtain ⟨c,bs,gs,hc,hr⟩ := return_closed x.1 x.2
  exact ⟨(c,(bs,gs)),hc,hr⟩

noncomputable def pick (x : List Bool × List Nat) : Nat × (List Bool × List Nat) :=
  Classical.choose (exists_pick x)

theorem pick_spec (x : List Bool × List Nat) :
    0 < (pick x).1 ∧ run0 table (pick x).1 (frame x.1 x.2) =
      some (frame (pick x).2.1 (pick x).2.2) := Classical.choose_spec (exists_pick x)

noncomputable def orbit : Nat → List Bool × List Nat
  | 0 => ([true,true],[])
  | k+1 => (pick (orbit k)).2

noncomputable def family (k : Nat) := frame (orbit k).1 (orbit k).2
noncomputable def cost (k : Nat) := (pick (orbit k)).1

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 50 cost seed
    (fun k => (pick_spec (orbit k)).1)
    (fun k => (pick_spec (orbit k)).2) m hm

#print axioms gather
#print axioms carry
#print axioms return_closed
#print axioms never
end BB6.Agent25Raw55X0LE1114
