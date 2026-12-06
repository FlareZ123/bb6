import SweepPumping
import SparseBlankDelay
namespace BB6.Agent32Raw30OneREOneLAR33
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,3⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨false,true,1⟩)
  | _,_ => none
def o : Nat → List Bool
  | 0 => []
  | n+1 => true::o n
def z : Nat → List Bool
  | 0 => []
  | n+1 => false::z n

theorem o_add (a b : Nat) : o (a+b) = o a ++ o b := by
  induction a with
  | zero => simp [o]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,o,o,ih]
    rfl
theorem z_add (a b : Nat) : z (a+b) = z a ++ z b := by
  induction a with
  | zero => simp [z]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,z,z,ih]
    rfl


def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def D (L R : List Bool) : Z0 := ⟨3,L,R⟩
def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def pair : List Bool := [false,true]
def sect (n m : Nat) : Z0 := E ([false,true,true,true,false]++o n++rep pair m++[true]) []
theorem Esweep (k : Nat) (L R : List Bool) :
    run0 table k (E (o k++L) R) = some (E L (o k++R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h1 : run0 table 1 (E (true::(o k++L)) R) = some (E (o k++L) (true::R)) := rfl
    have h := join0 h1 (ih (true::R))
    rw [show 1+k=k+1 by omega] at h
    have he : o k++true::R = o (k+1)++R := by rw [o_add,List.append_assoc]; rfl
    rw [he] at h
    exact h
theorem fill (n : Nat) (L R : List Bool) :
    run0 table (n+5) (E (false::(o (n+2)++L)) R) =
      some (E L (o (n+3)++R)) := by
  have h1 : run0 table 3 (E (false::(o (n+2)++L)) R) =
      some (E (o (n+2)++L) (true::R)) := rfl
  have h := join0 h1 (Esweep (n+2) L (true::R))
  rw [show 3+(n+2)=n+5 by omega] at h
  have he : o (n+2)++true::R = o (n+3)++R := by rw [show n+3=(n+2)+1 by omega,o_add (n+2) 1,List.append_assoc]; rfl
  rw [he] at h
  exact h
theorem Dsweep (k : Nat) (L : List Bool) :
    run0 table (k+1) (D (true::L) (o k)) = some (D (false::(o (k+1)++L)) []) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h1 : run0 table 1 (D (true::L) (o (k+1))) =
      some (D (true::true::L) (o k)) := rfl
    have h := join0 h1 (ih (true::L))
    rw [show 1+(k+1)=k+1+1 by omega] at h
    have he : o (k+1)++true::L = o (k+1+1)++L := by rw [o_add (k+1) 1,List.append_assoc]; rfl
    rw [he] at h
    exact h
theorem bounce (r : Nat) (L : List Bool) :
    run0 table (r+13) (E (false::true::false::L) (o r)) =
      some (E ([false,true,true,true,false]++o (r+2)++false::L) []) := by
  have h1 : run0 table 3 (E (false::true::false::L) (o r)) =
    some (D (true::false::L) (o (r+1))) := by
    have he : o (r+1)=true::o r := rfl
    rw [he]; rfl
  have h2 := Dsweep (r+1) (false::L)
  have h3 : run0 table 8 (D (false::(o (r+2)++false::L)) []) =
    some (E ([false,true,true,true,false]++o (r+2)++false::L) []) := rfl
  have h := join0 (join0 h1 h2) h3
  rw [show 3+(r+1+1)+8=r+13 by omega] at h
  exact h
theorem beginPhase (m : Nat) :
    run0 table 23 (sect 1 (m+1)) = some (sect 6 (m+1)) := by
  have h1 := fill 1 (false::true::(rep pair (m+1)++[true])) []
  have h2 := bounce 4 (true::(rep pair m++[true]))
  have h := join0 h1 h2
  simpa only [sect,rep,pair,o,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h
theorem consume (n m : Nat) :
    run0 table (2*(n+2)+27) (sect (n+2) (m+2)) =
      some (sect (n+2+7) (m+1)) := by
  have h1 := fill 1 (false::(o (n+2)++(rep pair (m+2)++[true]))) []
  have h2 := fill n (rep pair (m+2)++[true]) (o 4)
  have h3 := bounce (n+7) (true::(rep pair m++[true]))
  have hr : o (n+3)++o 4=o (n+7) := by rw [← o_add]
  rw [hr] at h2
  rw [List.append_nil] at h1
  have h := join0 (join0 h1 h2) h3
  rw [show 1+5+(n+5)+(n+7+13)=2*(n+2)+27 by omega] at h
  simpa only [sect,rep,pair,List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show o (1+2)=[true,true,true] by rfl,show n+7+2=n+2+7 by omega] using h
theorem finishSweep (n : Nat) :
    run0 table (n+2+14) (sect (n+2) 1) = some (E [] (o (n+2+8))) := by
  have h1 := fill 1 (false::(o (n+2)++(rep pair 1++[true]))) []
  have h2 := fill n (rep pair 1++[true]) (o 4)
  have h3 := fill 0 [] (o (n+7))
  have hr : o (n+3)++o 4=o (n+7) := by rw [← o_add]
  rw [hr] at h2
  rw [List.append_nil] at h1
  have h := join0 (join0 h1 h2) h3
  rw [show 1+5+(n+5)+(0+5)=n+2+14 by omega] at h
  have hh : o 3++o (n+7)=o (n+2+8) := by rw [← o_add]; congr 1; omega
  rw [hh] at h
  simpa only [sect,rep,pair,o,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h
theorem BFone (L R : List Bool) :
    run0 table 2 (B (true::L) (true::true::R)) =
      some (B (true::(pair++L)) R) := rfl
theorem BFsweep (k : Nat) (L R : List Bool) :
    run0 table (2*k) (B (true::L) (o (2*k)++R)) =
      some (B (true::(rep pair k++L)) R) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h := join0 (BFone L (o (2*k)++R)) (ih (pair++L))
    rw [show 2+2*k=2*(k+1) by omega] at h
    have he : rep pair k++(pair++L)=rep pair (k+1)++L := by
      rw [← List.append_assoc,rep_snoc]; rfl
    rw [he] at h
    have hr : o (2*(k+1))++R=true::true::(o (2*k)++R) := by
      rw [show 2*(k+1)=2+2*k by omega,o_add,List.append_assoc]; rfl
    rw [hr]
    exact h
theorem oddRestart (k : Nat) :
    run0 table (2*k+9) (E [] (o (2*k+1))) = some (sect 1 k) := by
  have h1 : run0 table 2 (E [] (o (2*k+1))) = some (B [true,true] (o (2*k+1))) := rfl
  have h2 := BFsweep k [true] [true]
  have hr : o (2*k)++[true]=o (2*k+1) := by rw [o_add]; rfl
  rw [hr] at h2
  have h3 : run0 table 7 (B (true::(rep pair k++[true])) [true]) =
      some (sect 1 k) := rfl
  have h := join0 (join0 h1 h2) h3
  rw [show 2+2*k+7=2*k+9 by omega] at h
  exact h
def final (k : Nat) : Z0 := ⟨5,false::true::(rep pair k++[true]),[]⟩
theorem evenHit (k : Nat) :
    run0 table (2*k+3) (E [] (o (2*k))) = some (final k) := by
  have h1 : run0 table 2 (E [] (o (2*k))) = some (B [true,true] (o (2*k))) := by
    cases k <;> rfl
  have h2 := BFsweep k [true] []
  rw [List.append_nil] at h2
  have h3 : run0 table 1 (B (true::(rep pair k++[true])) []) = some (final k) := rfl
  have h := join0 (join0 h1 h2) h3
  rw [show 2+2*k+1=2*k+3 by omega] at h
  exact h
def redTime (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2*(n+2)+27+redTime (n+7) k

theorem reduce (n k : Nat) :
    run0 table (redTime n k) (sect (n+2) (k+1)) =
      some (sect (n+2+7*k) 1) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have h1 := consume n k
    have h2 := ih (n+7)
    rw [show n+7+2=n+2+7 by omega] at h2
    have h := join0 h1 h2
    rw [show n+2+7+7*k=n+2+7*(k+1) by omega] at h
    exact h

def phaseTime (k : Nat) : Nat := 23+redTime 4 k+(20+7*k)
theorem phase (k : Nat) :
    run0 table (phaseTime k) (sect 1 (k+1)) = some (E [] (o (14+7*k))) := by
  have h1 := beginPhase k
  have h2 := reduce 4 k
  have h3 := finishSweep (4+7*k)
  rw [show 4+7*k+2=6+7*k by omega,show 6+7*k+14=20+7*k by omega,show 6+7*k+8=14+7*k by omega] at h3
  exact join0 (join0 h1 h2) h3

theorem seed : run0 table 26 ⟨0,[],[]⟩ = some (sect 1 2) := rfl
theorem epoch1 : run0 table 144 ⟨0,[],[]⟩ = some (sect 1 10) := by
  have h1 := phase 1
  have h2 := oddRestart 10
  have h := join0 (join0 seed h1) h2
  exact h
theorem epoch2 : run0 table 1190 ⟨0,[],[]⟩ = some (sect 1 38) := by
  have h1 := phase 9
  have h2 := oddRestart 38
  have h := join0 (join0 epoch1 h1) h2
  exact h
theorem epoch3 : run0 table 12540 ⟨0,[],[]⟩ = some (sect 1 136) := by
  have h1 := phase 37
  have h2 := oddRestart 136
  have h := join0 (join0 epoch2 h1) h2
  exact h
theorem epoch4 : run0 table 146390 ⟨0,[],[]⟩ = some (sect 1 479) := by
  have h1 := phase 135
  have h2 := oddRestart 479
  have h := join0 (join0 epoch3 h1) h2
  exact h
theorem firstHole : run0 table 1767826 ⟨0,[],[]⟩ = some (final 1680) := by
  have h1 := phase 478
  have h2 := evenHit 1680
  have h := join0 (join0 epoch4 h1) h2
  exact h

theorem query_of_run (p : PartialMachine) (t : Nat) (z : Z0)
    (h : run0 p t ⟨0,[],[]⟩ = some z)
    (M : Machine) (hm : compatible p M) :
    ∃ c : Config, run M t blank = some c ∧ readSlot c = (z.q,z.l.headD false) := by
  have hz : (zrun p t BB6Coverage.Agent31Pump.start).map project = some z :=
    (run_project p t BB6Coverage.Agent31Pump.start).trans h
  cases e : zrun p t BB6Coverage.Agent31Pump.start with
  | none => simp [e] at hz
  | some w =>
    have hp : project w = z := by simpa [e] using hz
    have hr := zrun_sound p M hm t BB6Coverage.Agent31Pump.start w e
    rw [start_embed] at hr
    refine ⟨embed w,hr,?_⟩
    rw [read_embed]
    exact congrArg (fun v : Z0 => (v.q,v.l.headD false)) hp

theorem haltAt (M : Machine) (t : Nat) (c : Config)
    (hc : run M t blank = some c) (hs : M (readSlot c) = none) :
    HaltsAfter M t := by
  constructor
  · simp [hc]
  · rw [run,hc]; simp only [Option.bind_some,rawStep,hs,Option.map_none]

theorem totalNever (M : Machine) (htotal : ∀ s, ∃ v, M s = some v) : NeverHalts M := by
  intro a
  induction a with
  | zero => rfl
  | succ a ih =>
    cases h : run M a blank with
    | none => simp [h] at ih
    | some c =>
      obtain ⟨v,hv⟩ := htotal (readSlot c)
      simp [run,h,rawStep,hv]

theorem rest : ∀ s : Slot,
    s ≠ ((5 : Fin 6),false) → ∃ mv, table s = some (some mv) := by
  intro s hs
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b
  all_goals first | (exact False.elim (hs rfl)) | (exact ⟨_,rfl⟩)

theorem halterExact (M : Machine) (hm : compatible (table) M)
    (k : Nat) (hk : HaltsAfter M k) : k = 1767826 := by
  obtain ⟨c,hc,hs⟩ := query_of_run _ _ _ (firstHole) M hm
  have hs' : readSlot c = ((5 : Fin 6),false) := by exact hs
  cases ht : M (5,false) with
  | none =>
    have hn := haltAt M (1767826) c hc (by rw [hs',ht])
    exact halting_time_unique M k (1767826) hk hn
  | some mv =>
    have hn := totalNever M (by
      intro s
      by_cases he : s = ((5 : Fin 6),false)
      · subst s; exact ⟨mv,ht⟩
      · obtain ⟨u,hu⟩ := rest s he
        exact ⟨u,hm s _ hu⟩)
    have h := hn (k+1)
    rw [hk.2] at h
    exact False.elim (Bool.noConfusion h)

theorem safe (M : Machine) (hm : compatible (table) M) :
    WeightedBound 24000000 M := by
  intro k d hk hd
  have he := halterExact M hm k hk
  obtain ⟨s,hp⟩ := (mem_delays_iff (firstOne_terminal (table) (by rfl) M hm)).mp hd
  have h5 := terminal_delay_le_five hp
  omega


theorem cover : Cover (WeightedBound 24000000) table := Cover.leaf table safe
#print axioms firstHole
#print axioms cover
end BB6.Agent32Raw30OneREOneLAR33
