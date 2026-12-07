import SweepPumping
namespace BB6.Agent32Raw30OneREOneLAR25
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,3⟩)
  | 5,true => some (some ⟨false,true,2⟩)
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
def F (L R : List Bool) : Z0 := ⟨5,R.headD false::L,R.tail⟩
def E (L R : List Bool) : Z0 := ⟨4,R.headD false::L,R.tail⟩
def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def A : List Bool := [true,true,true]
def M : List Bool := [true,true,false]
def J : List Bool := [false,false,true]
theorem k3 (L R : List Bool) :
    run0 table 3 (F L (A++R)) = some (F (M++L) R) := by cases R <;> rfl
theorem k9 (L R : List Bool) :
    run0 table 9 (F L (M++R)) = some (F (A++L) R) := by cases R <;> rfl
theorem k15 (L R : List Bool) :
    run0 table 15 (F L (true::false::false::false::R)) =
      some (F (A++L) (true::R)) := rfl
theorem bSweep (a : Nat) (L R : List Bool) :
    run0 table a (B (o a++L) R) = some (B L (z a++R)) := by
  induction a generalizing R with
  | zero => rfl
  | succ a ih =>
    have h1 : run0 table 1 (B (o (a+1)++L) R) = some (B (o a++L) (false::R)) := rfl
    have h := join0 h1 (ih (false::R))
    rw [show 1+a=a+1 by omega] at h
    have he : z a++false::R=z (a+1)++R := by rw [z_add,List.append_assoc]; rfl
    rw [he] at h
    exact h
theorem eSweep (d : Nat) (L R : List Bool) (hL : L.headD false=false) :
    run0 table (3*d+7) (E (o (d+1)++L) (false::R)) =
      some (F (A++L.tail) (o d++R)) := by
  induction d generalizing R with
  | zero =>
    cases L with
    | nil => cases R <;> rfl
    | cons b L => cases b <;> first | contradiction | (cases R <;> rfl)
  | succ d ih =>
    have h1 : run0 table 3 (E (o (d+2)++L) (false::R)) =
      some (E (o (d+1)++L) (false::true::R)) := rfl
    have h := join0 h1 (ih (true::R))
    have he : o d++true::R=o (d+1)++R := by rw [o_add,List.append_assoc]; rfl
    rw [he,show 3+(3*d+7)=3*(d+1)+7 by omega] at h
    exact h
theorem longK (a b : Nat) (L Y : List Bool) (hL : L.headD false=false) :
    run0 table (a+3*b+23)
      (F (o (a+2)++false::(o b++L)) (false::false::Y)) =
      some (F (A++L.tail) (o (b+2)++(z a++true::Y))) := by
  have h1 : run0 table 2 (F (o (a+2)++false::(o b++L)) (false::false::Y)) =
      some (B (o (a+3)++false::(o b++L)) (true::Y)) := rfl
  have h2 := bSweep (a+3) (false::(o b++L)) (true::Y)
  have h3 : run0 table 5 (B (false::(o b++L)) (z (a+3)++true::Y)) =
      some (E (o (b+3)++L) (false::(z a++true::Y))) := rfl
  have h4 := eSweep (b+2) L (z a++true::Y) hL
  have h := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 2+(a+3)+5+(3*(b+2)+7)=a+3*b+23 by omega] at h
  exact h
theorem longBlank (a b : Nat) (L : List Bool) (hL : L.headD false=false) :
    run0 table (a+3*b+23)
      (F (o (a+2)++false::(o b++L)) []) =
      some (F (A++L.tail) (o (b+2)++(z a++[true]))) := by
  have h1 : run0 table 2 (F (o (a+2)++false::(o b++L)) []) =
      run0 table 2 (F (o (a+2)++false::(o b++L)) [false,false]) := rfl
  have h := longK a b L [] hL
  rw [show a+3*b+23=2+(a+3*b+21) by omega,run0_add] at h ⊢
  rw [h1]
  exact h
theorem rep_snocM (n : Nat) : rep M n ++ M = M ++ rep M n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,List.append_assoc,ih]
theorem k3n (n : Nat) (L R : List Bool) :
    run0 table (3*n) (F L (o (3*n)++R)) =
      some (F (rep M n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (k3 L (o (3*n)++R)) (ih (M++L))
    have hr : o (3*(n+1))++R=A++(o (3*n)++R) := by
      rw [show 3*(n+1)=3*n+3 by omega]
      rfl
    have hl : rep M n++(M++L)=rep M (n+1)++L := by
      rw [← List.append_assoc,rep_snocM]; rfl
    rw [hl,show 3+3*n=3*(n+1) by omega] at h
    rw [hr]
    exact h
theorem k15n (n : Nat) (L R : List Bool) :
    run0 table (15*n) (F L (true::(z (3*n)++R))) =
      some (F (o (3*n)++L) (true::R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (k15 L (z (3*n)++R)) (ih (A++L))
    have hl : o (3*n)++(A++L)=o (3*(n+1))++L := by
      change o (3*n)++(o 3++L)=_
      rw [← List.append_assoc,← o_add,show 3*n+3=3*(n+1) by omega]
    rw [hl,show 15+15*n=15*(n+1) by omega] at h
    rw [show 3*(n+1)=3*n+3 by omega]
    exact h

def pack : List Nat → Nat → List Bool
  | [],r => o (3*r)
  | q::Q,r => o (3*q)++(M++pack Q r)
def bump : List Nat → List Nat
  | [] => []
  | q::Q => (q+1)::Q
def bumpR (P : List Nat) (r : Nat) : Nat := if P.isEmpty then r+1 else r
def nextP (q : Nat) (P : List Nat) : List Nat := List.replicate q 0 ++ bump P
def sect (p : Nat) (P : List Nat) (r : Nat) (R : List Bool) : Z0 :=
  F (o (3*p)++(M++pack P r)) R
theorem pack_bump (P : List Nat) (r : Nat) :
    A++pack P r=pack (bump P) (bumpR P r) := by
  cases P with
  | nil =>
    simp only [pack,bump,bumpR,List.isEmpty,if_true]
    rw [show 3*(r+1)=3*r+3 by omega]
    rfl
  | cons q Q =>
    simp only [pack,bump,bumpR,List.isEmpty,if_false]
    rw [show 3*(q+1)=3*q+3 by omega]
    rfl
theorem pack_zeros (q : Nat) (P : List Nat) (r : Nat) :
    pack (List.replicate q 0 ++ P) r=rep M q++pack P r := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.replicate_succ,List.cons_append,pack,ih]
    simp [o,rep,List.append_assoc]
theorem leftShape (p q : Nat) (P : List Nat) (r : Nat) :
    o (3*p)++(M++pack (q::P) r) =
      o (3*p+2)++false::(o (3*q+2)++false::pack P r) := by
  simp only [pack]
  have hp : o (3*p)++M=o (3*p+2)++[false] := by
    rw [o_add,List.append_assoc]; rfl
  have hq : o (3*q)++M=o (3*q+2)++[false] := by
    rw [o_add,List.append_assoc]; rfl
  rw [← List.append_assoc (o (3*p)),hp,List.append_assoc]
  rw [← List.append_assoc (o (3*q)),hq,List.append_assoc]
  rfl
theorem leftBottom (p r : Nat) :
    o (3*p)++(M++pack [] r)=o (3*p+2)++false::o (3*r) := by
  have hp : o (3*p)++M=o (3*p+2)++[false] := by
    rw [o_add,List.append_assoc]; rfl
  rw [← List.append_assoc,hp,List.append_assoc]
  rfl
theorem longMid (p q : Nat) (P : List Nat) (r : Nat) (b : Bool) (R : List Bool) :
    run0 table (3*p+9*q+29) (sect p (q::P) r (false::false::b::R)) =
      some (F (A++pack P r) (o (3*(q+1))++true::(z (3*p)++true::b::R))) := by
  have h := longK (3*p) (3*q+2) (false::pack P r) (b::R) rfl
  rw [show 3*p+3*(3*q+2)+23=3*p+9*q+29 by omega,
      show 3*q+2+2=3*(q+1)+1 by omega,o_add (3*(q+1)) 1,List.append_assoc] at h
  rw [sect,leftShape]
  exact h
theorem longMidBlank (p q : Nat) (P : List Nat) (r : Nat) :
    run0 table (3*p+9*q+29) (sect p (q::P) r []) =
      some (F (A++pack P r) (o (3*(q+1))++true::(z (3*p)++[true]))) := by
  have h := longBlank (3*p) (3*q+2) (false::pack P r) rfl
  rw [show 3*p+3*(3*q+2)+23=3*p+9*q+29 by omega,
      show 3*q+2+2=3*(q+1)+1 by omega,o_add (3*(q+1)) 1,List.append_assoc] at h
  rw [sect,leftShape]
  exact h
theorem midLeft (q : Nat) (P : List Nat) (r : Nat) :
    rep M (q+1)++(A++pack P r)=M++pack (nextP q P) (bumpR P r) := by
  rw [nextP,pack_zeros,← pack_bump]
  rfl
theorem midPrefix (p q : Nat) (P : List Nat) (r : Nat) :
    A++(o (3*p)++(rep M (q+1)++(A++pack P r))) =
      o (3*(p+1))++(M++pack (nextP q P) (bumpR P r)) := by
  rw [midLeft,show 3*(p+1)=3*p+3 by omega]
  rfl
theorem midBlank (p q : Nat) (P : List Nat) (r : Nat) :
    run0 table (18*p+12*q+41) (sect p (q::P) r []) =
      some (sect (p+1) (nextP q P) (bumpR P r) []) := by
  have h0 := longMidBlank p q P r
  have h1 := k3n (q+1) (A++pack P r) (true::(z (3*p)++[true]))
  have h2 := k15n p (rep M (q+1)++(A++pack P r)) [true]
  have h3 : run0 table 9 (F (o (3*p)++(rep M (q+1)++(A++pack P r))) [true,true]) =
      some (F (A++(o (3*p)++(rep M (q+1)++(A++pack P r)))) []) := rfl
  have h := join0 (join0 (join0 h0 h1) h2) h3
  rw [midPrefix,show 3*p+9*q+29+3*(q+1)+15*p+9=18*p+12*q+41 by omega] at h
  exact h
theorem midZero (p q : Nat) (P : List Nat) (r : Nat) (R : List Bool) :
    run0 table (18*p+12*q+41) (sect p (q::P) r (false::false::false::R)) =
      some (sect (p+1) (nextP q P) (bumpR P r) R) := by
  have h0 := longMid p q P r false R
  have h1 := k3n (q+1) (A++pack P r) (true::(z (3*p)++true::false::R))
  have h2 := k15n p (rep M (q+1)++(A++pack P r)) (true::false::R)
  have h3 := k9 (o (3*p)++(rep M (q+1)++(A++pack P r))) R
  have h := join0 (join0 (join0 h0 h1) h2) h3
  rw [midPrefix,show 3*p+9*q+29+3*(q+1)+15*p+9=18*p+12*q+41 by omega] at h
  exact h
theorem midJ (p q : Nat) (P : List Nat) (r : Nat) :
    run0 table (18*p+12*q+35) (sect p (q::P) r J) =
      some (sect 0 (p::nextP q P) (bumpR P r) []) := by
  have h0 := longMid p q P r true []
  have h1 := k3n (q+1) (A++pack P r) (true::(z (3*p)++[true,true]))
  have h2 := k15n p (rep M (q+1)++(A++pack P r)) [true,true]
  have h3 := k3 (o (3*p)++(rep M (q+1)++(A++pack P r))) []
  have h := join0 (join0 (join0 h0 h1) h2) h3
  rw [midLeft,show 3*p+9*q+29+3*(q+1)+15*p+3=18*p+12*q+35 by omega] at h
  exact h

def pending (k : Nat) : List Bool := z (3*k)++J
theorem bottomZero (r : Nat) :
    run0 table (12*r+26) (sect 0 [] r []) =
      some (sect 0 (List.replicate r 0) 1 []) := by
  have h0 := longBlank 0 (3*r) [] rfl
  have h1 := k3n (r+1) A []
  have hr : o (3*r+2)++[true]=o (3*(r+1))++[] := by
    rw [List.append_nil,show 3*(r+1)=3*r+2+1 by omega,o_add (3*r+2) 1]; rfl
  change run0 table _ _ = some (F A (o (3*r+2)++[true])) at h0
  rw [hr] at h0
  have h := join0 h0 h1
  rw [show 0+3*(3*r)+23+3*(r+1)=12*r+26 by omega] at h
  rw [sect,leftBottom,sect,← List.append_nil (List.replicate r 0),pack_zeros]
  simp only [List.append_nil,rep,List.append_assoc] at h
  exact h
theorem bottomPos (p r : Nat) :
    run0 table (3*(p+1)+12*(r+1)+32) (sect (p+1) [] (r+1) []) =
      some (sect 1 (List.replicate r 0) 1 (pending p)) := by
  have h0 := longBlank (3*(p+1)) (3*(r+1)) [] rfl
  have hr : o (3*(r+1)+2)++(z (3*(p+1))++[true]) =
      o (3*(r+1))++(M++pending p) := by
    rw [o_add (3*(r+1)) 2,show 3*(p+1)=3*p+3 by omega]
    simp only [pending,M,J,List.append_assoc]
    have hz : z (3*p)++[false,false,true]=z (3*p+2)++[true] := by
      rw [z_add,List.append_assoc]; rfl
    rw [hz,show 3*p+3=(3*p+2)+1 by omega,z]
    rfl
  rw [hr] at h0
  have h1 := k3n (r+1) A (M++pending p)
  have h2 := k9 (rep M (r+1)++A) (pending p)
  have h := join0 (join0 h0 h1) h2
  rw [show 3*(p+1)+3*(3*(r+1))+23+3*(r+1)+9=3*(p+1)+12*(r+1)+32 by omega] at h
  rw [sect,leftBottom,sect,← List.append_nil (List.replicate r 0),pack_zeros]
  simp only [List.append_nil,rep,List.append_assoc] at h
  exact h

def rank : List Nat → Nat
  | [] => 0
  | q::P => 2^q*(2*rank P+1)
def mass (P : List Nat) (r : Nat) : Nat := P.sum+P.length+r
theorem rank_pos (q : Nat) (P : List Nat) : 0<rank (q::P) := by
  simp only [rank]
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
theorem rank_bump (P : List Nat) : rank (bump P)=2*rank P := by
  cases P with
  | nil => rfl
  | cons q Q =>
    simp only [bump,rank,Nat.pow_succ]
    ac_rfl
theorem rank_zeros (q : Nat) (P : List Nat) :
    rank (List.replicate q 0++P)+1=2^q*(rank P+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [List.replicate_succ,List.cons_append,rank,Nat.pow_zero,Nat.one_mul,Nat.pow_succ]
    rw [Nat.mul_comm (2^q) 2,Nat.mul_assoc,← ih]
    omega
theorem rank_next (q : Nat) (P : List Nat) :
    rank (nextP q P)+1=rank (q::P) := by
  rw [nextP,rank_zeros,rank_bump,rank]
theorem rank_bound (P : List Nat) : rank P+1≤2^(P.sum+P.length) := by
  induction P with
  | nil => decide
  | cons q P ih =>
    have h := Nat.mul_le_mul_left (2^(q+1)) ih
    rw [← Nat.pow_add] at h
    simp only [List.sum_cons,List.length_cons,rank]
    rw [show q+P.sum+(P.length+1)=q+1+(P.sum+P.length) by omega]
    have hp : 1≤2^q := Nat.pow_pos (by decide)
    apply Nat.le_trans _ h
    rw [Nat.pow_succ,Nat.mul_assoc, Nat.mul_add (2^q) (2*rank P) 1,
      Nat.mul_add 2 (rank P) 1, Nat.mul_add (2^q) (2*rank P) (2*1)]
    rw [show 2*1=1+1 by decide,Nat.mul_add]
    omega
theorem rank_zero_list (n : Nat) :
    rank (List.replicate n 0)+1=2^n := by
  have h := rank_zeros n []
  simpa [rank] using h
theorem mass_next (q : Nat) (P : List Nat) (r : Nat) :
    mass (nextP q P) (bumpR P r)=mass (q::P) r := by
  cases P <;> simp [mass,nextP,bump,bumpR,List.sum_append] <;> omega
theorem bumpR_pos (P : List Nat) (r : Nat) (hr : 0<r) : 0<bumpR P r := by
  cases P <;> simp [bumpR] <;> omega

theorem blankDrain (n p : Nat) (P : List Nat) (r : Nat) (hn : rank P=n) :
    ∃ c, run0 table c (sect p P r [])=some (sect (p+n) [] (mass P r) []) := by
  induction n generalizing p P r with
  | zero =>
    cases P with
    | nil => exact ⟨0,by simp [mass,run0]⟩
    | cons q Q => have hp := rank_pos q Q; omega
  | succ n ih =>
    cases P with
    | nil => simp [rank] at hn
    | cons q Q =>
      have hr := rank_next q Q
      obtain ⟨c,hc⟩ := ih (p+1) (nextP q Q) (bumpR Q r) (by omega)
      have h := join0 (midBlank p q Q r) hc
      rw [mass_next,show p+1+n=p+(n+1) by omega] at h
      exact ⟨_,h⟩
theorem pendingDrain (k p : Nat) (P : List Nat) (r : Nat)
    (hn : k+1≤rank P) (hr : 0<r) :
    ∃ c Q s, 0<s ∧ run0 table c (sect p P r (pending k))=some (sect 0 Q s []) := by
  induction k generalizing p P r with
  | zero =>
    cases P with
    | nil => simp [rank] at hn
    | cons q Q => exact ⟨_,_,_,bumpR_pos Q r hr,midJ p q Q r⟩
  | succ k ih =>
    cases P with
    | nil => simp [rank] at hn
    | cons q Q =>
      have h := midZero p q Q r (pending k)
      have he : pending (k+1)=false::false::false::pending k := by
        unfold pending
        rw [show 3*(k+1)=3*k+3 by omega]
        rfl
      rw [← he] at h
      have hrank := rank_next q Q
      obtain ⟨c,T,s,hs,hc⟩ := ih (p+1) (nextP q Q) (bumpR Q r) (by omega) (bumpR_pos Q r hr)
      exact ⟨_,T,s,hs,join0 h hc⟩
def Good (p r : Nat) : Prop := 0<r ∧ p+1≤2^(r-1)
theorem drain_good (P : List Nat) (r : Nat) (hr : 0<r) :
    Good (rank P) (mass P r) := by
  have hb := rank_bound P
  have hm : P.sum+P.length≤mass P r-1 := by unfold mass; omega
  exact ⟨by unfold mass; omega,Nat.le_trans hb (Nat.pow_le_pow_right (by decide) hm)⟩
theorem bottom_return (p r : Nat) (hg : Good p r) :
    ∃ c q s, 0<c ∧ Good q s ∧ run0 table c (sect p [] r [])=some (sect q [] s []) := by
  cases p with
  | zero =>
    have h := bottomZero r
    obtain ⟨c,hc⟩ := blankDrain (rank (List.replicate r 0)) 0 (List.replicate r 0) 1 rfl
    have H := join0 h hc
    exact ⟨_,_,_,by omega,by simpa using drain_good (List.replicate r 0) 1 (by decide),H⟩
  | succ p =>
    cases r with
    | zero => exact False.elim (Nat.not_lt_zero _ hg.1)
    | succ r =>
      have h := bottomPos p r
      have hk : p+1≤rank (List.replicate r 0) := by
        have h1 := hg.2
        have h2 := rank_zero_list r
        simp at h1
        omega
      obtain ⟨c,Q,s,hs,hc⟩ := pendingDrain p 1 (List.replicate r 0) 1 hk (by decide)
      obtain ⟨d,hd⟩ := blankDrain (rank Q) 0 Q s rfl
      have H := join0 (join0 h hc) hd
      exact ⟨_,_,_,by omega,by simpa using drain_good Q s hs,H⟩
theorem seed : run0 table 25 ⟨0,[],[]⟩=some (sect 0 [] 1 []) := rfl
theorem arbitrary : ∀ k, ∃ t p r, k≤t ∧ Good p r ∧
    run0 table t ⟨0,[],[]⟩=some (sect p [] r []) := by
  intro k
  induction k with
  | zero => exact ⟨25,0,1,by omega,by unfold Good; decide,seed⟩
  | succ k ih =>
    obtain ⟨t,p,r,ht,hg,hr⟩ := ih
    obtain ⟨c,q,s,hc,hs,hn⟩ := bottom_return p r hg
    exact ⟨t+c,q,s,by omega,hs,join0 hr hn⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,p,r,ht,_,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project=some (sect p [] r []) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms rank_next
#print axioms bottom_return
#print axioms never
end BB6.Agent32Raw30OneREOneLAR25
