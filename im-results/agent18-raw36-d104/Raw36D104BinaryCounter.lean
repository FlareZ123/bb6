import ClosedGrowth
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent29ClosedGrowth
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent31D104Binary

def table : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true  => some (some ⟨true, false, 3⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true  => some (some ⟨false, true, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true  => some (some ⟨true, true, 5⟩)
  | 3, false => some (some ⟨false, false, 3⟩)
  | 3, true  => some (some ⟨false, false, 4⟩)
  | 4, false => some (some ⟨true, true, 0⟩)
  | 4, true  => some (some ⟨true, false, 4⟩)
  -- F0 is the only unspecified transition of this exact literal.
  -- Use outer none so compatibility quantifies over every F0 completion.
  | 5, false => none
  | 5, true  => some (some ⟨false, false, 3⟩)
  | _, _ => none

/-- The exact D104 holdout leaves only F0 unassigned. -/
theorem f0_unassigned : table (5,false) = none := rfl

/-- Alternate zipper notation, with the scanned bit at the start of R. -/
def cfg (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,R.headD false::L,R.tail⟩
def P : List Bool := [false,true,true,true,true,true]
def Q : List Bool := [true,true,true,true,true,false]
def O : List Bool := [true,true,true,false,true,true]
def T0 : List Bool := [false,true,true,true,false,true,true,false,true,true,false,false,false]
def T1 : List Bool := [false,true,true,true,true,false,false,false,true,true,false,false,false]
def T2 : List Bool := [true,true,true,true,true,false,false,false]
def T3 : List Bool := [true,false,false,false,false]
def T4 : List Bool := [false,true,true,false,false,false]
def T5 : List Bool := [true,true,false,false,false,false]
def zz : List Bool := [false,false]
def oo : List Bool := [true,true]
def ones (n : Nat) := List.replicate n true
def zeros (n : Nat) := List.replicate n false

theorem bOne (L R : List Bool) :
  run0 table 18 (cfg 1 (zz++L) (P++R)) = some (cfg 1 (zz++O++L) R) := by rfl

theorem eOne (L R : List Bool) :
  run0 table 8 (cfg 4 (Q++L) (false::true::R)) = some (cfg 4 L (P++false::true::R)) := by rfl

theorem bSweep (n : Nat) (L R : List Bool) :
  run0 table (18*n) (cfg 1 (zz++L) (rep P n++R)) =
    some (cfg 1 (zz++rep O n++L) R) := by
  induction n generalizing L with
  | zero => simp [rep,run0]
  | succ n ih =>
    have h1 := bOne L (rep P n++R)
    have h2 := ih (O++L)
    have h := join0 h1 h2
    rw [Nat.mul_succ, Nat.add_comm (18*n) 18]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep O n) O L,rep_snoc O n] using h

theorem eSweep (n : Nat) (L R : List Bool) :
  run0 table (8*n) (cfg 4 (rep Q n++L) (false::true::R)) =
    some (cfg 4 L (rep P n++false::true::R)) := by
  induction n generalizing R with
  | zero => simp [rep,run0]
  | succ n ih =>
    have h1 := eOne (rep Q n++L) R
    have h2 := ih ([true,true,true,true,false,true]++R)
    change run0 table (8*n) (cfg 4 (rep Q n++L) (P++false::true::R)) =
        some (cfg 4 L (rep P n++(P++false::true::R))) at h2
    have h := join0 h1 h2
    rw [Nat.mul_succ, Nat.add_comm (8*n) 8]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep P n) P (false::true::R),rep_snoc P n] using h

theorem rotateOO (n : Nat) : oo++rep O n = rep Q n++oo := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change oo++(O++rep O n) = Q++rep Q n++oo
    rw [← List.append_assoc,show oo++O=Q++oo by rfl,List.append_assoc,ih,List.append_assoc]

theorem rotateTail (n : Nat) (L : List Bool) : oo++rep O n++L = rep Q n++oo++L := by
  rw [rotateOO]

theorem turn0 (L : List Bool) : run0 table 24 (cfg 1 (zz++L) T0) = some (cfg 4 (oo++L) T1) := by rfl
theorem turn1 (L : List Bool) : run0 table 52 (cfg 1 (zz++L) T1) = some (cfg 4 (oo++L) (P++T2)) := by rfl
theorem turn2 (L : List Bool) : run0 table 168 (cfg 1 (zz++L) T2) = some (cfg 4 (oo++L) (P++T3)) := by rfl
theorem turn3 (L : List Bool) : run0 table 36 (cfg 1 (zz++L) T3) = some (cfg 4 (oo++L) T4) := by rfl
theorem turn4 (L : List Bool) : run0 table 30 (cfg 1 (zz++O++L) T4) = some (cfg 4 (oo++L) (P++T5)) := by rfl
theorem turn5 (L : List Bool) : run0 table 48 (cfg 1 (zz++O++L) T5) = some (cfg 4 (oo++L) T0) := by rfl

/-- Every boundary phase consists of a right sweep, a finite turn and a left sweep. -/
theorem phase0 (b : Nat) (L : List Bool) :
  run0 table (26*b+24) (cfg 1 (zz++L) (rep P b++T0)) = some (cfg 4 (oo++L) (rep P b++T1)) := by
  have h1 := bSweep b L T0
  have h2 := turn0 (rep O b++L)
  have h3 : run0 table (8*b) (cfg 4 (oo++(rep O b++L)) T1) = some (cfg 4 (oo++L) (rep P b++T1)) := by
    rw [← List.append_assoc,rotateTail,List.append_assoc]
    exact eSweep b (oo++L) [true,true,true,false,false,false,true,true,false,false,false]
  have h := join0 (join0 h1 (by simpa only [List.append_assoc] using h2)) h3
  rw [show 26*b+24=18*b+24+8*b by omega]
  exact h

theorem phase1 (b : Nat) (L : List Bool) :
  run0 table (26*b+52) (cfg 1 (zz++L) (rep P b++T1)) = some (cfg 4 (oo++L) (rep P (b+1)++T2)) := by
  have h1 := bSweep b L T1
  have h2 := turn1 (rep O b++L)
  have h3 : run0 table (8*b) (cfg 4 (oo++(rep O b++L)) (P++T2)) = some (cfg 4 (oo++L) (rep P b++(P++T2))) := by
    rw [← List.append_assoc,rotateTail,List.append_assoc]
    exact eSweep b (oo++L) [true,true,true,true,true,true,true,true,true,false,false,false]
  have h := join0 (join0 h1 (by simpa only [List.append_assoc] using h2)) h3
  rw [show 26*b+52=18*b+52+8*b by omega]
  simpa only [← List.append_assoc (rep P b) P T2,rep_snoc P b,rep] using h

theorem phase2 (b : Nat) (L : List Bool) :
  run0 table (26*b+168) (cfg 1 (zz++L) (rep P b++T2)) = some (cfg 4 (oo++L) (rep P (b+1)++T3)) := by
  have h1 := bSweep b L T2
  have h2 := turn2 (rep O b++L)
  have h3 : run0 table (8*b) (cfg 4 (oo++(rep O b++L)) (P++T3)) = some (cfg 4 (oo++L) (rep P b++(P++T3))) := by
    rw [← List.append_assoc,rotateTail,List.append_assoc]
    exact eSweep b (oo++L) [true,true,true,true,true,false,false,false,false]
  have h := join0 (join0 h1 (by simpa only [List.append_assoc] using h2)) h3
  rw [show 26*b+168=18*b+168+8*b by omega]
  simpa only [← List.append_assoc (rep P b) P T3,rep_snoc P b,rep] using h

theorem phase3 (b : Nat) (L : List Bool) :
  run0 table (26*b+36) (cfg 1 (zz++L) (rep P b++T3)) = some (cfg 4 (oo++L) (rep P b++T4)) := by
  have h1 := bSweep b L T3
  have h2 := turn3 (rep O b++L)
  have h3 : run0 table (8*b) (cfg 4 (oo++(rep O b++L)) T4) = some (cfg 4 (oo++L) (rep P b++T4)) := by
    rw [← List.append_assoc,rotateTail,List.append_assoc]
    exact eSweep b (oo++L) [true,false,false,false]
  have h := join0 (join0 h1 (by simpa only [List.append_assoc] using h2)) h3
  rw [show 26*b+36=18*b+36+8*b by omega]
  exact h

theorem phase4 (b : Nat) (L : List Bool) :
  run0 table (26*b+48) (cfg 1 (zz++L) (rep P (b+1)++T4)) = some (cfg 4 (oo++L) (rep P (b+1)++T5)) := by
  have h1 := bSweep (b+1) L T4
  have h2 := turn4 (rep O b++L)
  have h3 : run0 table (8*b) (cfg 4 (oo++(rep O b++L)) (P++T5)) = some (cfg 4 (oo++L) (rep P b++(P++T5))) := by
    rw [← List.append_assoc,rotateTail,List.append_assoc]
    exact eSweep b (oo++L) [true,true,true,true,true,true,false,false,false,false]
  have h := join0 (join0 h1 (by simpa only [rep,List.append_assoc] using h2)) h3
  rw [show 26*b+48=18*(b+1)+30+8*b by omega]
  simpa only [← List.append_assoc (rep P b) P T5,rep_snoc P b,rep] using h

theorem phase5 (b : Nat) (L : List Bool) :
  run0 table (26*b+66) (cfg 1 (zz++L) (rep P (b+1)++T5)) = some (cfg 4 (oo++L) (rep P b++T0)) := by
  have h1 := bSweep (b+1) L T5
  have h2 := turn5 (rep O b++L)
  have h3 : run0 table (8*b) (cfg 4 (oo++(rep O b++L)) T0) = some (cfg 4 (oo++L) (rep P b++T0)) := by
    rw [← List.append_assoc,rotateTail,List.append_assoc]
    exact eSweep b (oo++L) [true,true,false,true,true,false,true,true,false,false,false]
  have h := join0 (join0 h1 (by simpa only [rep,List.append_assoc] using h2)) h3
  rw [show 26*b+66=18*(b+1)+48+8*b by omega]
  exact h


theorem bClearOne (L R : List Bool) :
  run0 table 2 (cfg 1 L (oo++R)) = some (cfg 1 (zz++L) R) := by rfl

theorem bClear (n : Nat) (L R : List Bool) :
  run0 table (2*n) (cfg 1 L (rep oo n++R)) = some (cfg 1 (rep zz n++L) R) := by
  induction n generalizing L with
  | zero => simp [rep,run0]
  | succ n ih =>
    have h := join0 (bClearOne L (rep oo n++R)) (ih (zz++L))
    rw [Nat.mul_succ,Nat.add_comm (2*n) 2]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep zz n) zz L,rep_snoc zz n] using h

theorem eScanOne (L R : List Bool) : run0 table 2 ⟨4,oo++L,R⟩ = some ⟨4,L,oo++R⟩ := by rfl

theorem eScan (n : Nat) (L R : List Bool) :
  run0 table (2*n) ⟨4,rep oo n++L,R⟩ = some ⟨4,L,rep oo n++R⟩ := by
  induction n generalizing R with
  | zero => simp [rep,run0]
  | succ n ih =>
    have h := join0 (eScanOne (rep oo n++L) R) (ih (oo++R))
    rw [Nat.mul_succ,Nat.add_comm (2*n) 2]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep oo n) oo R,rep_snoc oo n] using h

theorem eStart (L R : List Bool) :
  run0 table 3 (cfg 4 (true::L) (false::true::R)) = some ⟨4,true::L,false::true::R⟩ := by rfl

theorem carryTurn (L R : List Bool) :
  run0 table 5 ⟨4,zz++L,true::R⟩ = some (cfg 1 (oo++L) (true::R)) := by rfl

/-- Carry across exactly t low one-pairs, then flip a zero-pair. -/
theorem carry (t : Nat) (L R : List Bool) :
  run0 table (4*t+12) (cfg 4 (oo++rep oo t++zz++L) (false::true::R)) =
    some (cfg 1 (zz++rep zz t++oo++L) (false::true::R)) := by
  have h1 : run0 table 3 (cfg 4 (rep oo (t+1)++zz++L) (false::true::R)) =
      some ⟨4,rep oo (t+1)++zz++L,false::true::R⟩ := by
    simpa only [rep,List.append_assoc,oo,List.cons_append,List.nil_append] using eStart (true::(rep oo t++zz++L)) R
  have h2 := eScan (t+1) (zz++L) (false::true::R)
  have h3 : run0 table 5 ⟨4,zz++L,rep oo (t+1)++false::true::R⟩ =
      some (cfg 1 (oo++L) (rep oo (t+1)++false::true::R)) := by
    exact carryTurn L (true::(rep oo t++false::true::R))
  have h4 := bClear (t+1) (oo++L) (false::true::R)
  have h := join0 (join0 (join0 h1 (by simpa only [List.append_assoc] using h2)) h3) h4
  rw [show 4*t+12=3+2*(t+1)+5+2*(t+1) by omega]
  simpa only [rep,List.append_assoc] using h

theorem overflow (w : Nat) (R : List Bool) :
  run0 table (2*w+6) (cfg 4 (oo++rep oo w++oo) (false::true::R)) =
    some ⟨4,[true],true::(rep oo (w+1)++false::true::R)⟩ := by
  have h1 : run0 table 3 (cfg 4 (rep oo (w+2)) (false::true::R)) =
      some ⟨4,rep oo (w+2),false::true::R⟩ := by
    exact eStart (true::rep oo (w+1)) R
  have h2 := eScan (w+1) oo (false::true::R)
  have eq : rep oo (w+1)++oo=rep oo (w+2) := by
    rw [rep_snoc]; rfl
  rw [eq] at h2
  have h3 : run0 table 1 ⟨4,oo,rep oo (w+1)++false::true::R⟩ =
      some ⟨4,[true],true::(rep oo (w+1)++false::true::R)⟩ := by rfl
  have h := join0 (join0 h1 h2) h3
  rw [show 2*w+6=3+2*(w+1)+1 by omega]
  rw [← eq] at h
  simpa only [rep,List.append_assoc] using h

/-- Phase index h advances by one; each complete six-phase cycle adds one block. -/
def runway (a h : Nat) : List Bool :=
  let b := a+h/6
  match h%6 with
  | 0 => rep P b++T0
  | 1 => rep P b++T1
  | 2 => rep P (b+1)++T2
  | 3 => rep P (b+2)++T3
  | 4 => rep P (b+2)++T4
  | _ => rep P (b+2)++T5

theorem phaseCases (h : Nat) : h%6=0 ∨ h%6=1 ∨ h%6=2 ∨ h%6=3 ∨ h%6=4 ∨ h%6=5 := by omega

theorem prefixP (b : Nat) (R : List Bool) (hr : ∃ S, R=false::true::S) :
    ∃ S, rep P b++R=false::true::S := by
  cases b with
  | zero => simpa [rep] using hr
  | succ b => exact ⟨[true,true,true,true]++rep P b++R,rfl⟩

theorem prefixPsucc (b : Nat) (R : List Bool) : ∃ S, rep P (b+1)++R=false::true::S :=
  ⟨[true,true,true,true]++rep P b++R,rfl⟩

theorem runwayPrefix (a h : Nat) : ∃ R, runway a h=false::true::R := by
  rcases phaseCases h with hm|hm|hm|hm|hm|hm
  · simp only [runway,hm]; exact prefixP _ _ ⟨_,rfl⟩
  · simp only [runway,hm]; exact prefixP _ _ ⟨_,rfl⟩
  · simp only [runway,hm]; exact prefixPsucc _ _
  · simp only [runway,hm]; exact prefixPsucc _ _
  · simp only [runway,hm]; exact prefixPsucc _ _
  · simp only [runway,hm]; exact prefixPsucc _ _

theorem phaseMove (a h : Nat) (L : List Bool) :
    ∃ n, 0<n ∧ run0 table n (cfg 1 (zz++L) (runway a h)) =
      some (cfg 4 (oo++L) (runway a (h+1))) := by
  rcases phaseCases h with hm|hm|hm|hm|hm|hm
  · have hd : (h+1)/6=h/6 := by omega
    have hn : (h+1)%6=1 := by omega
    simp only [runway,hm,hd,hn]
    exact ⟨_,by omega,phase0 _ L⟩
  · have hd : (h+1)/6=h/6 := by omega
    have hn : (h+1)%6=2 := by omega
    simp only [runway,hm,hd,hn]
    exact ⟨_,by omega,phase1 _ L⟩
  · have hd : (h+1)/6=h/6 := by omega
    have hn : (h+1)%6=3 := by omega
    simp only [runway,hm,hd,hn]
    exact ⟨_,by omega,phase2 (a+h/6+1) L⟩
  · have hd : (h+1)/6=h/6 := by omega
    have hn : (h+1)%6=4 := by omega
    simp only [runway,hm,hd,hn]
    exact ⟨_,by omega,phase3 _ L⟩
  · have hd : (h+1)/6=h/6 := by omega
    have hn : (h+1)%6=5 := by omega
    simp only [runway,hm,hd,hn]
    exact ⟨_,by omega,phase4 (a+h/6+1) L⟩
  · have hd : (h+1)/6=h/6+1 := by omega
    have hn : (h+1)%6=0 := by omega
    simp only [runway,hm,hd,hn]
    simpa only [Nat.add_assoc] using
      (show ∃ n, 0<n ∧ run0 table n (cfg 1 (zz++L) (rep P (a+h/6+1+1)++T5)) =
          some (cfg 4 (oo++L) (rep P (a+h/6+1)++T0)) from ⟨_,by omega,phase5 (a+h/6+1) L⟩)

theorem bump (a h t : Nat) (L : List Bool) :
    ∃ n, 0<n ∧ run0 table n (cfg 1 (zz++rep oo t++zz++L) (runway a h)) =
      some (cfg 1 (zz++rep zz t++oo++L) (runway a (h+1))) := by
  obtain ⟨n,hp,h1⟩ := phaseMove a h (rep oo t++zz++L)
  obtain ⟨R,hr⟩ := runwayPrefix a (h+1)
  have h2 := carry t L R
  rw [← hr] at h2
  have H := join0 h1 (by simpa only [List.append_assoc] using h2)
  exact ⟨n+(4*t+12),by omega,by simpa only [List.append_assoc] using H⟩

/-- Traverse all width-w binary counters without testing exponentially many states.
    A lower-word traversal, one carry, and a second lower-word traversal prove the induction. -/
theorem countUp (w a h : Nat) (L : List Bool) :
    ∃ n, run0 table n (cfg 1 (zz++rep zz w++L) (runway a h)) =
      some (cfg 1 (zz++rep oo w++L) (runway a (h+(2^w-1)))) := by
  induction w generalizing h L with
  | zero => exact ⟨0,by simp [rep,run0]⟩
  | succ w ih =>
    obtain ⟨n1,h1⟩ := ih h (zz++L)
    obtain ⟨n2,_,h2⟩ := bump a (h+(2^w-1)) w L
    obtain ⟨n3,h3⟩ := ih (h+(2^w-1)+1) (oo++L)
    have hp := Nat.two_pow_pos w
    have he : h+(2^w-1)+1+(2^w-1)=h+(2^(w+1)-1) := by rw [Nat.pow_succ]; omega
    rw [he] at h3
    have h12 := join0 h1 (by simpa only [List.append_assoc] using h2)
    have H := join0 h12 (by simpa only [List.append_assoc] using h3)
    have hz : rep zz (w+1)=rep zz w++zz := by rw [rep_snoc]; rfl
    have ho : rep oo (w+1)=rep oo w++oo := by rw [rep_snoc]; rfl
    exact ⟨_,by simpa only [hz,ho,List.append_assoc] using H⟩

def suffix0 : List Bool := [true,true,true,false,true,true,false,true,true,false,false,false]
def suffix1 : List Bool := [true,true,true,true,true,true,true,true,true,true,false,false,false]
def bcount : Nat → Nat
  | 0 => 0
  | k+1 => 2*bcount k+1+k%2

def epoch (k : Nat) : Z0 :=
  ⟨4,[true],true::(rep oo (k+3)++false::rep Q (bcount k)++(if k%2=0 then suffix0 else suffix1))⟩

theorem rotateP (b : Nat) : rep P b++[false] = [false]++rep Q b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change P++rep P b++[false]=[false]++(Q++rep Q b)
    rw [List.append_assoc,ih,← List.append_assoc,show P++[false]=[false]++Q by rfl,List.append_assoc]

theorem runway0 (b : Nat) : rep P b++T0 = false::(rep Q b++suffix0) := by
  change rep P b++([false]++suffix0) = _
  rw [← List.append_assoc,rotateP,List.append_assoc]
  rfl

theorem runway2 (b : Nat) : rep P (b+1)++T2 = false::(rep Q b++suffix1) := by
  have H : rep P (b+1)=rep P b++P := by rw [rep_snoc]; rfl
  rw [H,List.append_assoc]
  change rep P b++([false]++suffix1) = _
  rw [← List.append_assoc,rotateP,List.append_assoc]
  rfl

theorem epochTurn (R : List Bool) :
  run0 table 6 ⟨4,[true],true::R⟩ = some (cfg 1 oo (true::true::R)) := by rfl

theorem epochStart (k : Nat) : ∃ n, run0 table n (epoch k) =
  some (cfg 1 (zz++rep zz (k+3)++oo) (runway (bcount k) (2*(k%2)))) := by
  have hr : runway (bcount k) (2*(k%2)) =
      false::(rep Q (bcount k)++(if k%2=0 then suffix0 else suffix1)) := by
    by_cases hp : k%2=0
    · simp [hp,runway,runway0]
    · have hp' : k%2=1 := by omega
      simp [hp',runway,runway2]
  let R := runway (bcount k) (2*(k%2))
  have h1 : run0 table 6 (epoch k) = some (cfg 1 oo (rep oo (k+4)++R)) := by
    simp only [epoch,List.append_assoc,List.cons_append]
    rw [← hr]
    exact epochTurn (rep oo (k+3)++R)
  have h2 := bClear (k+4) oo R
  exact ⟨_,by simpa only [rep,List.append_assoc] using join0 h1 h2⟩

theorem bcountPower (k : Nat) : 2^(k+2) = 3*(bcount k+1)+(if k%2=0 then 1 else 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+2=k+2+1 by omega,Nat.pow_succ,ih,bcount]
    by_cases hp : k%2=0
    · have hn : (k+1)%2=1 := by omega
      simp only [hp,hn,ite_true,show (1:Nat)≠0 by decide,ite_false]
      omega
    · have hp' : k%2=1 := by omega
      have hn : (k+1)%2=0 := by omega
      simp only [hp',hn,ite_true,show (1:Nat)≠0 by decide,ite_false]
      omega

theorem epochRunway (k : Nat) : runway (bcount k) (2*(k%2)+2^(k+3)) =
    false::(rep Q (bcount (k+1))++(if (k+1)%2=0 then suffix0 else suffix1)) := by
  have H := bcountPower k
  rw [show k+3=k+2+1 by omega,Nat.pow_succ,H]
  by_cases hp : k%2=0
  · have hn : (k+1)%2=1 := by omega
    simp only [hp,hn,ite_true,show (1:Nat)≠0 by decide,ite_false,Nat.mul_zero,Nat.zero_add]
    have hd : ((3*(bcount k+1)+1)*2)/6=bcount k+1 := by omega
    have hm : ((3*(bcount k+1)+1)*2)%6=2 := by omega
    simp only [runway,hd,hm,bcount,hp,Nat.add_zero]
    rw [show bcount k+(bcount k+1)=2*bcount k+1 by omega,runway2]
  · have hp' : k%2=1 := by omega
    have hn : (k+1)%2=0 := by omega
    simp only [hp',hn,ite_true,show (1:Nat)≠0 by decide,ite_false,Nat.mul_one]
    have hd : (2+(3*(bcount k+1)+2)*2)/6=bcount k+2 := by omega
    have hm : (2+(3*(bcount k+1)+2)*2)%6=0 := by omega
    simp only [runway,hd,hm,bcount,hp']
    rw [show bcount k+(bcount k+2)=2*bcount k+1+1 by omega,runway0]

theorem epochStep (k : Nat) : ∃ n, 0<n ∧ run0 table n (epoch k) = some (epoch (k+1)) := by
  let w := k+3
  let a := bcount k
  let h := 2*(k%2)
  obtain ⟨n1,H1⟩ := epochStart k
  obtain ⟨n2,H2⟩ := countUp w a h oo
  obtain ⟨n3,hp,H3⟩ := phaseMove a (h+(2^w-1)) (rep oo w++oo)
  have he : h+(2^w-1)+1=h+2^w := by have := Nat.two_pow_pos w; omega
  rw [he] at H3
  obtain ⟨R,hr⟩ := runwayPrefix a (h+2^w)
  have H4 := overflow w R
  rw [← hr] at H4
  have H := join0 (join0 (join0 H1 H2) H3) (by simpa only [List.append_assoc] using H4)
  have heq : runway a (h+2^w)=false::(rep Q (bcount (k+1))++(if (k+1)%2=0 then suffix0 else suffix1)) := epochRunway k
  rw [heq] at H
  exact ⟨n1+n2+n3+(2*w+6),by omega,by simpa only [epoch,w,List.append_assoc,List.cons_append,show k+3+1=k+1+3 by omega] using H⟩

theorem epochEntry : run0 table 542 ⟨0,[],[]⟩=some (epoch 0) := by rfl

/-- Full nonhalting consequence: the exact blank-root entry followed by
    arbitrarily many positive-cost epoch transitions. -/
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_invariant table (fun z => ∃ k, z = epoch k) 542 (epoch 0) epochEntry ⟨0,rfl⟩ _ m hm
  intro z hz
  obtain ⟨k,rfl⟩ := hz
  obtain ⟨n,hp,hs⟩ := epochStep k
  exact ⟨n,epoch (k+1),hp,hs,⟨k+1,rfl⟩⟩

#print axioms epochStep
#print axioms epochEntry
#print axioms never
end BB6.Agent31D104Binary
