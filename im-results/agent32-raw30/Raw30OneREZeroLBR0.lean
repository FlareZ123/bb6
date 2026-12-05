import SweepPumping
import SparseBlankDelay
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace BB6.Agent32Raw30OneREZeroLBR0
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,1⟩)
  | 4,false => some (some ⟨false,false,1⟩)
  | 4,true => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨true,false,1⟩)
  | _,_ => none

def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩
def U : List Bool := [true]
def P : List Bool := [false,true,true]
def Q : List Bool := [true,true,false]
def T : List Bool := [true,true,true]
def A (a b : Nat) : Z0 := B [] (false::(rep U a ++ rep P b ++ [false,false]))

theorem rep_add (W : List Bool) (a b : Nat) :
    rep W (a+b) = rep W a ++ rep W b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,rep,ih,rep,List.append_assoc]

theorem triple (n r : Nat) : rep U (3*n+r) = rep T n ++ rep U r := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show 3*(n+1)+r=3+(3*n+r) by omega,rep_add,ih,rep]
    rfl

theorem scan1 (L R : List Bool) :
    run0 table 3 (B (false::L) (false::true::R)) =
      some (B (false::true::L) (false::R)) := rfl

theorem scan (n : Nat) (L R : List Bool) :
    run0 table (3*n) (B (false::L) (false::(rep U n++R))) =
      some (B (false::(rep U n++L)) (false::R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (scan1 L (rep U n++R)) (ih (true::L))
    have he : rep U n ++ true::L = rep U (n+1)++L := by
      rw [← show U++L=true::L by rfl,← List.append_assoc,rep_snoc]
      rfl
    rw [he] at h
    simpa only [rep,U,List.cons_append,List.nil_append,show 3+3*n=3*(n+1) by omega] using h

theorem scanBlank (n : Nat) (R : List Bool) :
    run0 table (3*(n+1)) (B [] (false::(rep U (n+1)++R))) =
      some (B (false::rep U (n+1)) (false::R)) := by
  have h1 : run0 table 3 (B [] (false::true::(rep U n++R))) =
      some (B [false,true] (false::(rep U n++R))) := rfl
  have h := join0 h1 (scan n [true] R)
  have he : rep U n ++ [true] = rep U (n+1) := by
    rw [show [true]=U by rfl,rep_snoc,rep]
  rw [he] at h
  simpa only [rep,U,List.cons_append,List.nil_append,show 3+3*n=3*(n+1) by omega] using h

theorem exitScan (L R : List Bool) :
    run0 table 5 (B (false::L) (false::false::true::true::R)) =
      some (E (true::true::true::true::L) (true::R)) := rfl

theorem esweep (n : Nat) (L R : List Bool) :
    run0 table n (E (rep U n++L) R) = some (E L (rep U n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 : run0 table 1 (E (true::(rep U n++L)) R) =
        some (E (rep U n++L) (true::R)) := rfl
    have h := join0 h1 (ih (true::R))
    have he : rep U n++true::R = rep U (n+1)++R := by
      rw [← show U++R=true::R by rfl,← List.append_assoc,rep_snoc]
      rfl
    rw [he] at h
    simpa only [rep,U,List.cons_append,List.nil_append,show 1+n=n+1 by omega] using h

theorem carry (a b : Nat) (ha : 0 < a) :
    run0 table (4*a+10) (A a (b+1)) = some (A (a+5) b) := by
  cases a with
  | zero => omega
  | succ a =>
    let R := rep P b++[false,false]
    have h1 := scanBlank a (rep P (b+1)++[false,false])
    have h1' : run0 table (3*(a+1)) (A (a+1) (b+1)) =
        some (B (false::rep U (a+1)) (false::false::true::true::R)) := by
      simpa only [A,rep,P,List.cons_append,List.nil_append,List.append_assoc,R] using h1
    have h2 := exitScan (rep U (a+1)) R
    have h3 := esweep (a+5) [] (true::R)
    have h3' : run0 table (a+5)
        (E (true::true::true::true::rep U (a+1)) (true::R)) =
        some (E [] (rep U (a+5)++true::R)) := by
      have he : true::true::true::true::rep U (a+1) = rep U (a+5)++[] := by
        rw [List.append_nil]
        calc
          _ = rep U 4 ++ rep U (a+1) := rfl
          _ = _ := by rw [← rep_add,show 4+(a+1)=a+5 by omega]
      rw [he]
      exact h3
    have h4 : run0 table 1 (E [] (rep U (a+5)++true::R)) =
        some (B [] (false::(rep U (a+5)++true::R))) := rfl
    have h := join0 (join0 (join0 h1' h2) h3') h4
    have he : rep U (a+5)++true::R = rep U ((a+1)+5)++R := by
      rw [← show U++R=true::R by rfl,← List.append_assoc,rep_snoc,
        show (a+1)+5=(a+5)+1 by omega]
      rfl
    rw [he] at h
    simpa only [A,R,List.append_assoc,show 3*(a+1)+5+(a+5)+1=4*(a+1)+10 by omega] using h

theorem turn (L : List Bool) :
    run0 table 6 (B (false::L) [false,false,false]) =
      some (B (true::true::true::L) [false]) := rfl

theorem prepare (a : Nat) (ha : 0 < a) :
    run0 table (3*a+6) (A a 0) = some (B (rep U (a+3)) [false]) := by
  cases a with
  | zero => omega
  | succ a =>
    have h1 := scanBlank a [false,false]
    have h := join0 h1 (turn (rep U (a+1)))
    have he : true::true::true::rep U (a+1) = rep U (a+1+3) := by
      calc
        _ = rep U 3 ++ rep U (a+1) := rfl
        _ = _ := by rw [← rep_add,show 3+(a+1)=a+1+3 by omega]
    rw [he] at h
    simpa only [A,rep,List.nil_append,List.append_nil] using h

theorem tripleStep (L R : List Bool) :
    run0 table 3 (B (T++L) R) = some (B L (Q++R)) := rfl

theorem tripleSweep (n : Nat) (L R : List Bool) :
    run0 table (3*n) (B (rep T n++L) R) =
      some (B L (rep Q n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := tripleStep (rep T n++L) R
    have h := join0 h1 (ih (Q++R))
    have he : rep Q n++(Q++R) = rep Q (n+1)++R := by
      rw [← List.append_assoc,rep_snoc]
      rfl
    rw [he] at h
    simpa only [rep,List.append_assoc,show 3+3*n=3*(n+1) by omega] using h

theorem rotatePackets (n : Nat) :
    [false]++rep Q n = rep P n++[false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,rep,← List.append_assoc,show [false]++Q=P++[false] by rfl,
      List.append_assoc,ih,List.append_assoc]

theorem packetForm (n : Nat) :
    rep Q (n+1)++[false] = true::true::(rep P n++[false,false]) := by
  have h := congrArg (fun x => [true,true]++x++[false]) (rotatePackets n)
  simpa only [rep,Q,List.cons_append,List.nil_append,List.append_assoc] using h

theorem prepTriple (n r : Nat) (ha : 0 < 3*n+r) :
    run0 table (3*(3*n+r)+6+3*(n+1)) (A (3*n+r) 0) =
      some (B (rep U r) (rep Q (n+1)++[false])) := by
  have h1 := prepare (3*n+r) ha
  have he : rep U (3*n+r+3) = rep T (n+1)++rep U r := by
    rw [show 3*n+r+3=3*(n+1)+r by omega,triple]
  rw [he] at h1
  exact join0 h1 (tripleSweep (n+1) (rep U r) [false])

theorem reset0 (n : Nat) (hn : 0 < n) :
    run0 table (12*n+15) (A (3*n) 0) = some (A 3 n) := by
  have h := prepTriple n 0 (by omega)
  rw [packetForm] at h
  have h2 : run0 table 6 (B [] (true::true::(rep P n++[false,false]))) =
      some (A 3 n) := rfl
  have h' := join0 h h2
  simpa only [Nat.add_zero,show 3*(3*n)+6+3*(n+1)+6=12*n+15 by omega] using h'

theorem reset1 (n : Nat) :
    run0 table (12*n+21) (A (3*n+1) 0) = some (A 4 n) := by
  have h := prepTriple n 1 (by omega)
  rw [packetForm] at h
  have h2 : run0 table 9 (B [true] (true::true::(rep P n++[false,false]))) =
      some (A 4 n) := rfl
  have h' := join0 h h2
  simpa only [show 3*(3*n+1)+6+3*(n+1)+9=12*n+21 by omega] using h'

theorem hit (n : Nat) :
    run0 table (12*n+17) (A (3*n+2) 0) =
      some (F [] (true::false::(rep Q (n+1)++[false]))) := by
  have h := prepTriple n 2 (by omega)
  have h2 : run0 table 2 (B [true,true] (rep Q (n+1)++[false])) =
      some (F [] (true::false::(rep Q (n+1)++[false]))) := rfl
  have h' := join0 h h2
  simpa only [show 3*(3*n+2)+6+3*(n+1)+2=12*n+17 by omega] using h'

def carryCost (a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 4*a+10 + carryCost (a+5) k

theorem drain (a b : Nat) (ha : 0 < a) :
    run0 table (carryCost a b) (A a b) = some (A (a+5*b) 0) := by
  induction b generalizing a with
  | zero => simp [carryCost,run0]
  | succ b ih =>
    have h := join0 (carry a b ha) (ih (a+5) (by omega))
    simpa only [carryCost,show a+5+5*b=a+5*(b+1) by omega] using h

theorem costFormula (a b : Nat) :
    carryCost a b = b*(4*a+10)+10*b*(b-1) := by
  induction b generalizing a with
  | zero => simp [carryCost]
  | succ b ih =>
    rw [carryCost,ih]
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.succ_sub_one]
      simp only [Nat.add_mul,Nat.mul_add]
      omega

theorem epoch0 (n : Nat) (hn : 0 < n) :
    run0 table (12*n+15+(n*22+10*n*(n-1))) (A (3*n) 0) =
      some (A (3+5*n) 0) := by
  have h := join0 (reset0 n hn) (drain 3 n (by omega))
  rw [costFormula] at h
  simpa only [show 4*3+10=22 by rfl] using h

theorem epoch1 (n : Nat) :
    run0 table (12*n+21+(n*26+10*n*(n-1))) (A (3*n+1) 0) =
      some (A (4+5*n) 0) := by
  have h := join0 (reset1 n) (drain 4 n (by omega))
  rw [costFormula] at h
  simpa only [show 4*4+10=26 by rfl] using h

theorem seed : run0 table 19 ⟨0,[],[]⟩ = some (A 4 0) := rfl

theorem run1 : run0 table 78 ⟨0,[],[]⟩ = some (A 9 0) := by
  have h := epoch1 1
  rw [show 3*1+1=4 by omega,show 4+5*1=9 by omega,show 12*1+21+(1*26+10*1*(1-1))=59 by omega] at h
  have g := join0 seed h
  rw [show 19+59=78 by omega] at g
  exact g

theorem run2 : run0 table 255 ⟨0,[],[]⟩ = some (A 18 0) := by
  have h := epoch0 3 (by omega)
  rw [show 3*3=9 by omega,show 3+5*3=18 by omega,show 12*3+15+(3*22+10*3*(3-1))=177 by omega] at h
  have g := join0 run1 h
  rw [show 78+177=255 by omega] at g
  exact g

theorem run3 : run0 table 774 ⟨0,[],[]⟩ = some (A 33 0) := by
  have h := epoch0 6 (by omega)
  rw [show 3*6=18 by omega,show 3+5*6=33 by omega,show 12*6+15+(6*22+10*6*(6-1))=519 by omega] at h
  have g := join0 run2 h
  rw [show 255+519=774 by omega] at g
  exact g

theorem run4 : run0 table 2263 ⟨0,[],[]⟩ = some (A 58 0) := by
  have h := epoch0 11 (by omega)
  rw [show 3*11=33 by omega,show 3+5*11=58 by omega,show 12*11+15+(11*22+10*11*(11-1))=1489 by omega] at h
  have g := join0 run3 h
  rw [show 774+1489=2263 by omega] at g
  exact g

theorem run5 : run0 table 6426 ⟨0,[],[]⟩ = some (A 99 0) := by
  have h := epoch1 19
  rw [show 3*19+1=58 by omega,show 4+5*19=99 by omega,show 12*19+21+(19*26+10*19*(19-1))=4163 by omega] at h
  have g := join0 run4 h
  rw [show 2263+4163=6426 by omega] at g
  exact g

theorem run6 : run0 table 18123 ⟨0,[],[]⟩ = some (A 168 0) := by
  have h := epoch0 33 (by omega)
  rw [show 3*33=99 by omega,show 3+5*33=168 by omega,show 12*33+15+(33*22+10*33*(33-1))=11697 by omega] at h
  have g := join0 run5 h
  rw [show 6426+11697=18123 by omega] at g
  exact g

theorem run7 : run0 table 50842 ⟨0,[],[]⟩ = some (A 283 0) := by
  have h := epoch0 56 (by omega)
  rw [show 3*56=168 by omega,show 3+5*56=283 by omega,show 12*56+15+(56*22+10*56*(56-1))=32719 by omega] at h
  have g := join0 run6 h
  rw [show 18123+32719=50842 by omega] at g
  exact g

theorem run8 : run0 table 141855 ⟨0,[],[]⟩ = some (A 474 0) := by
  have h := epoch1 94
  rw [show 3*94+1=283 by omega,show 4+5*94=474 by omega,show 12*94+21+(94*26+10*94*(94-1))=91013 by omega] at h
  have g := join0 run7 h
  rw [show 50842+91013=141855 by omega] at g
  exact g

theorem run9 : run0 table 395302 ⟨0,[],[]⟩ = some (A 793 0) := by
  have h := epoch0 158 (by omega)
  rw [show 3*158=474 by omega,show 3+5*158=793 by omega,show 12*158+15+(158*22+10*158*(158-1))=253447 by omega] at h
  have g := join0 run8 h
  rw [show 141855+253447=395302 by omega] at g
  exact g

theorem run10 : run0 table 1099675 ⟨0,[],[]⟩ = some (A 1324 0) := by
  have h := epoch1 264
  rw [show 3*264+1=793 by omega,show 4+5*264=1324 by omega,show 12*264+21+(264*26+10*264*(264-1))=704373 by omega] at h
  have g := join0 run9 h
  rw [show 395302+704373=1099675 by omega] at g
  exact g

theorem run11 : run0 table 3056854 ⟨0,[],[]⟩ = some (A 2209 0) := by
  have h := epoch1 441
  rw [show 3*441+1=1324 by omega,show 4+5*441=2209 by omega,show 12*441+21+(441*26+10*441*(441-1))=1957179 by omega] at h
  have g := join0 run10 h
  rw [show 1099675+1957179=3056854 by omega] at g
  exact g

theorem run12 : run0 table 8494443 ⟨0,[],[]⟩ = some (A 3684 0) := by
  have h := epoch1 736
  rw [show 3*736+1=2209 by omega,show 4+5*736=3684 by omega,show 12*736+21+(736*26+10*736*(736-1))=5437589 by omega] at h
  have g := join0 run11 h
  rw [show 3056854+5437589=8494443 by omega] at g
  exact g

theorem run13 : run0 table 23603770 ⟨0,[],[]⟩ = some (A 6143 0) := by
  have h := epoch0 1228 (by omega)
  rw [show 3*1228=3684 by omega,show 3+5*1228=6143 by omega,show 12*1228+15+(1228*22+10*1228*(1228-1))=15109327 by omega] at h
  have g := join0 run12 h
  rw [show 8494443+15109327=23603770 by omega] at g
  exact g

def final : Z0 := F [] (true::false::(rep Q 2048++[false]))

theorem firstHole : run0 table 23628351 ⟨0,[],[]⟩ = some final := by
  have h := hit 2047
  rw [show 3*2047+2=6143 by omega,show 12*2047+17=24581 by omega,
    show 2047+1=2048 by omega] at h
  have g := join0 run13 h
  rw [show 23603770+24581=23628351 by omega] at g
  exact g

theorem missing : step0 table final = none := rfl

/-- All completions reach the F0 query after the same live primitive prefix. -/
theorem query (m : Machine) (hm : compatible table m) :
    ∃ c : Config, run m 23628351 blank = some c ∧ readSlot c = (5,false) := by
  open BB6Coverage.Agent50Zipper in
  have hz : (zrun table 23628351 start).map project = some final :=
    (run_project table 23628351 start).trans firstHole
  cases h : zrun table 23628351 start with
  | none => simp [h] at hz
  | some z =>
    have hp : project z = final := by simpa [h] using hz
    have hr := zrun_sound table m hm 23628351 start z h
    rw [start_embed] at hr
    refine ⟨embed z,hr,?_⟩
    rw [read_embed]
    have he := congrArg (fun v : Z0 => (v.q,v.l.headD false)) hp
    exact he


open BB6.Agent13BlankDelay

theorem rest : ∀ s : Slot, s ≠ ((5 : Fin 6),false) → ∃ mv, table s = some (some mv) := by
  intro s hs
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b
  all_goals first | (exact False.elim (hs rfl)) | (exact ⟨_,rfl⟩)

/-- Moving completions have no halting instruction; the sole halting completion
    reaches its only missing instruction at the compressed exact time. -/
theorem halter_exact (m : Machine) (hm : compatible table m)
    (k : Nat) (hk : HaltsAfter m k) : k = 23628351 := by
  obtain ⟨c,hc,hs⟩ := query m hm
  cases ht : m (5,false) with
  | none =>
    have hn : HaltsAfter m 23628351 := by
      constructor
      · simp [hc]
      · rw [run,hc]; simp only [Option.bind_some,rawStep,hs,ht,Option.map_none]
    exact halting_time_unique m k 23628351 hk hn
  | some mv =>
    have htotal : ∀ s, ∃ v, m s = some v := by
      intro s
      by_cases he : s = ((5 : Fin 6),false)
      · subst s; exact ⟨mv,ht⟩
      · obtain ⟨v,hv⟩ := rest s he
        exact ⟨v,hm s _ hv⟩
    have hn : ∀ a, (run m a blank).isSome = true := by
      intro a
      induction a with
      | zero => rfl
      | succ a ih =>
        cases h : run m a blank with
        | none => simp [h] at ih
        | some c =>
          obtain ⟨v,hv⟩ := htotal (readSlot c)
          simp [run,h,rawStep,hv]
    have h := hn (k+1)
    rw [hk.2] at h
    exact False.elim (Bool.noConfusion h)

theorem bound (B : Nat) (hB : 23628357 ≤ B)
    (m : Machine) (hm : compatible table m) : WeightedBound B m := by
  intro k d hk hd
  have he := halter_exact m hm k hk
  obtain ⟨s,hp⟩ := (mem_delays_iff (firstOne_terminal table (by rfl) m hm)).mp hd
  have h5 := terminal_delay_le_five hp
  omega

theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 24000000 m :=
  bound _ (by decide +kernel) m hm

theorem cover : Cover (WeightedBound 24000000) table := Cover.leaf table safe

#print axioms halter_exact
#print axioms safe
#print axioms cover

#print axioms firstHole
#print axioms query
#print axioms missing
end BB6.Agent32Raw30OneREZeroLBR0
