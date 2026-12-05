import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50OneLA26093
open BB6Coverage BB6Coverage.Agent31Pump
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,2⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨true,true,5⟩)
  | _,_ => none
abbrev A (l r : List Bool) : Z0 := ⟨0,l,r⟩
abbrev E (l r : List Bool) : Z0 := ⟨4,l,r⟩
abbrev F (l r : List Bool) : Z0 := ⟨5,l,r⟩
abbrev O (n : Nat) : List Bool := rep [true] n
abbrev I : List Bool := [false,true]
abbrev J : List Bool := [true,false]
theorem oadd (n k : Nat) : O (n+k) = O n++O k := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [rep,List.append_assoc,ih]
theorem launch (L R : List Bool) :
    run0 table 2 (A (false::L) ([true,true]++R)) =
      some (F ([true,false,true]++L) R) := by rfl
theorem fSweep (n : Nat) (L R : List Bool) :
    run0 table n (F (true::L) (O n++R)) =
      some (F (true::(O n++L)) R) := by
  have H := sweepR table 5 [true] [] [true] [true] 1
    (by intro l r; rfl) n L R
  simpa only [List.cons_append,List.nil_append,List.singleton_append,Nat.one_mul] using H
theorem aSweep (n : Nat) (L R : List Bool) :
    run0 table (3*n) (A (O n++L) (true::R)) =
      some (A L (true::(O n++R))) := by
  have H := sweepL table 0 [] [true] [true] [true] 3
    (by intro l r; rfl) n L R
  simpa only [List.cons_append,List.nil_append,List.singleton_append] using H
theorem eSweep (n : Nat) (L R : List Bool) :
    run0 table (2*n) (E (rep [true,true] n++L) R) =
      some (E L (rep J n++R)) := by
  have H := sweepL table 4 [] [] [true,true] J 2
    (by intro l r; rfl) n L R
  simpa only [List.nil_append] using H
theorem oDouble (n : Nat) : rep [true,true] n = O (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2+2*n by omega,oadd]
    simp only [rep,ih]
    rfl
theorem middle (n : Nat) (L R : List Bool) :
    run0 table (n+2) (A (false::L) (O (n+2)++R)) =
      some (F (O (n+1)++([false,true]++L)) R) := by
  have h1 := launch L (O n++R)
  have h2 := fSweep n ([false,true]++L) R
  have H := join0 h1 h2
  rw [show n+2=2+n by omega]
  rw [oadd 2 n]
  simpa only [rep,List.cons_append,List.nil_append,List.singleton_append,List.append_assoc] using H
theorem consume (n : Nat) (L R : List Bool) :
    run0 table (4*n+9) (A (false::L) (O (n+2)++I++R)) =
      some (A (false::true::L) (O (n+3)++R)) := by
  have h0 := middle n L (I++R)
  have h1 : run0 table 4 (F (O (n+1)++([false,true]++L)) (I++R)) =
      some (A (O (n+1)++([false,true]++L)) ([true,true]++R)) := by rfl
  have h2 := aSweep (n+1) ([false,true]++L) (true::R)
  have H := join0 (join0 h0 h1) h2
  rw [show 4*n+9=n+2+4+3*(n+1) by omega]
  have hr : true::(O (n+1)++true::R) = O (n+3)++R := by
    rw [show n+3=(n+2)+1 by omega,oadd (n+2) 1]
    simp only [rep,List.cons_append,List.nil_append,List.singleton_append,List.append_assoc]
  simpa only [List.cons_append,List.nil_append,List.singleton_append,List.append_assoc,hr] using H

def cc (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 4*a+9+cc (a+1) n
theorem consumeN (n a : Nat) (L S : List Bool) :
    run0 table (cc a n) (A (false::L) (O (a+2)++rep I n++S)) =
      some (A (false::(O n++L)) (O (a+n+2)++S)) := by
  induction n generalizing a L with
  | zero => simp [cc,rep,run0]
  | succ n ih =>
    have h1 := consume a L (rep I n++S)
    have h2 := ih (a+1) (true::L)
    have h2' : run0 table (cc (a+1) n) (A (false::true::L) (O (a+3)++(rep I n++S))) =
        some (A (false::(O (n+1)++L)) (O (a+(n+1)+2)++S)) := by
      rw [show a+1+2=a+3 by omega,show a+1+n+2=a+(n+1)+2 by omega] at h2
      have hh : O n++true::L = O (n+1)++L := by
        rw [oadd n 1]
        simp only [rep,List.append_assoc,List.cons_append,List.nil_append]
      simpa only [hh,List.append_assoc] using h2
    simpa only [cc,rep,List.append_assoc] using join0 h1 h2'
theorem terminal (n : Nat) (L : List Bool) :
    run0 table (4*n+10) (A (false::L) (O (2*n+3))) =
      some (A (true::L) (true::rep J (n+1)++[true,true])) := by
  have h0 := middle (2*n+1) L []
  have h0' : run0 table (2*n+3) (A (false::L) (O (2*n+3))) =
      some (F (rep [true,true] (n+1)++([false,true]++L)) []) := by
    rw [oDouble]
    simpa only [List.append_nil,show 2*n+1+2=2*n+3 by omega,show 2*(n+1)=2*n+1+1 by omega] using h0
  have h1 : run0 table 4 (F (rep [true,true] (n+1)++([false,true]++L)) []) =
      some (E (rep [true,true] (n+1)++([false,true]++L)) [true,true]) := by
    cases n <;> rfl
  have h2 := eSweep (n+1) ([false,true]++L) [true,true]
  have h3 : run0 table 1 (E ([false,true]++L) (rep J (n+1)++[true,true])) =
      some (A (true::L) (true::(rep J (n+1)++[true,true]))) := by rfl
  have H := join0 (join0 (join0 h0' h1) h2) h3
  rw [show 4*n+10=2*n+3+4+2*(n+1)+1 by omega]
  simpa only [List.cons_append] using H

theorem rotate (n : Nat) : rep J n++[true] = true::rep I n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc,ih]
    rfl
def home (n : Nat) : Z0 := A [] (O (n+2)++rep I n++[true])
def cost (n : Nat) : Nat := cc n n + (4*n+10) + 3*(n+1)
theorem growth (n : Nat) :
    run0 table (cost n) (home n) = some (home (n+1)) := by
  have h0 := consumeN n n [] [true]
  have h0' : run0 table (cc n n) (A [false] (O (n+2)++rep I n++[true])) =
      some (A (false::O n) (O (2*n+3))) := by
    have H : O (n+n+2)++[true] = O (2*n+3) := by
      rw [show 2*n+3=(n+n+2)+1 by omega,oadd (n+n+2) 1]
      rfl
    simpa only [List.append_nil,H] using h0
  have h1 := terminal n (O n)
  have h2 := aSweep (n+1) [] (rep J (n+1)++[true,true])
  have h2' : run0 table (3*(n+1)) (A (true::O n) (true::rep J (n+1)++[true,true])) =
      some (home (n+1)) := by
    have hr : true::(O (n+1)++(rep J (n+1)++[true,true])) =
        O (n+1+2)++rep I (n+1)++[true] := by
      have hh : rep J (n+1)++[true,true] = true::(rep I (n+1)++[true]) := by
        have h := congrArg (·++[true]) (rotate (n+1))
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
      rw [hh]
      rw [show n+1+2=(n+2)+1 by omega,oadd (n+2) 1]
      simp only [rep,List.append_assoc,List.cons_append,List.nil_append]
    have h2a : run0 table (3*(n+1)) (A (true::O n) (true::(rep J (n+1)++[true,true]))) =
        some (A [] (true::(O (n+1)++(rep J (n+1)++[true,true])))) := by
      simpa only [List.append_nil,rep,List.cons_append,List.nil_append] using h2
    rw [hr] at h2a
    simpa only [home,List.cons_append,List.append_assoc] using h2a
  have H := join0 (join0 h0' h1) h2'
  have hp : 0 < cost n := by unfold cost; omega
  have hpadded : run0 table (cost n) (home n) =
      run0 table (cost n) (A [false] (O (n+2)++rep I n++[true])) := by
    cases hc : cost n with
    | zero => omega
    | succ k => rfl
  rw [hpadded]
  exact H
theorem first : run0 table 6 ⟨0,[],[]⟩ = some (home 0) := by decide
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table home 6 cost first
    (by intro n; unfold cost; omega) growth m hm
#print axioms growth
#print axioms never
end BB6.Agent50OneLA26093
