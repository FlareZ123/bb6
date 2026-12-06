import HardRootChecks
import SweepPumping
import F02CorrelatedProof
import Lean.Elab.Tactic.Omega

/-! A binary counter with a finite right reservoir. The three exact tape
identities below are proved by positive-cost local sweeps; arithmetic alone
then supplies a forward invariant. No empirical orbit bound is assumed. -/
namespace BB6.Agent30F03Binary
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def parent : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, some ⟨false,true,0⟩, some ⟨false,false,0⟩, some ⟨false,true,2⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩])
def a : List Bool := [false,false,true]
def b : List Bool := [false,true,true]
def c : List Bool := [false,false,true,true]
def d : List Bool := [false,false,false,true]
def e : List Bool := [false,true]
def f : List Bool := [false,true,true]
def h : List Bool := [false,false,false,true,true]
def aa := a++a
def ab := a++b
def Z (L R : List Bool) : Z0 := ⟨0,L,R⟩
theorem start (L : List Bool) : run0 parent 5 (Z ([false]++L) ([])) = some (Z ([true,true]++L) (e)) := by rfl
theorem cs (L R : List Bool) : run0 parent 4 (Z ([true,true]++c++L) (e++R)) = some (Z ([true,true]++L) (e++d++R)) := by rfl
theorem ca (L R : List Bool) : run0 parent 4 (Z ([true,true]++a++L) (e++R)) = some (Z ([true]++L) (e++d++R)) := by rfl
theorem ba (L R : List Bool) : run0 parent 3 (Z ([true]++a++L) (e++R)) = some (Z ([true]++L) (e++a++R)) := by rfl
theorem bbd (L R : List Bool) : run0 parent 7 (Z ([true]++b++L) (e++d++R)) = some (Z ([false]++aa++L) (a++R)) := by rfl
theorem bba (L R : List Bool) : run0 parent 7 (Z ([true]++b++L) (e++a++R)) = some (Z ([false]++aa++L) (e++R)) := by rfl
theorem arr (L R : List Bool) : run0 parent 6 (Z ([false]++L) (e++aa++R)) = some (Z ([false]++ab++L) (e++R)) := by rfl
theorem ard (L R : List Bool) : run0 parent 6 (Z ([false]++L) (e++a++d++R)) = some (Z ([false]++ab++L) (a++R)) := by rfl
theorem rest (L R : List Bool) : run0 parent 4 (Z ([false]++L) (a++d++R)) = some (Z ([false]++c++L) (a++R)) := by rfl
theorem end0 (L : List Bool) : run0 parent 4 (Z ([false]++L) (a)) = some (Z ([false]++c++L) ([])) := by rfl
theorem startd (L R : List Bool) : run0 parent 5 (Z ([false]++L) (d++R)) = some (Z ([true,true]++L) (f++R)) := by rfl
theorem cf (L R : List Bool) : run0 parent 4 (Z ([true,true]++c++L) (f++R)) = some (Z ([true,true]++L) (e++h++R)) := by rfl
theorem af (L R : List Bool) : run0 parent 4 (Z ([true,true]++a++L) (f++R)) = some (Z ([true]++L) (e++h++R)) := by rfl
theorem bbh (L R : List Bool) : run0 parent 7 (Z ([true]++b++L) (e++h++R)) = some (Z ([false]++aa++L) (c++R)) := by rfl
theorem rah (L R : List Bool) : run0 parent 4 (Z ([false]++L) (a++h++R)) = some (Z ([false]++c++L) (c++R)) := by rfl
theorem endc (L R : List Bool) : run0 parent 4 (Z ([false]++L) (c++R)) = some (Z ([true]++c++L) (R)) := by rfl
theorem startb (L R : List Bool) : run0 parent 3 (Z ([true]++c++L) (R)) = some (Z ([true,true]++L) (e++[false]++R)) := by rfl
theorem endg (L R : List Bool) : run0 parent 4 (Z ([false]++L) (a++[false]++R)) = some (Z ([false]++c++L) (R)) := by rfl
theorem emptyb (R : List Bool) : run0 parent 3 (Z ([true]) (e++R)) = some (Z ([]) (e++a++R)) := by rfl
theorem emptya (R : List Bool) : run0 parent 6 (Z ([]) (e++aa++R)) = some (Z ([false]++ab) (e++R)) := by rfl
theorem aed (L R : List Bool) : run0 parent 7 (Z ([false]++L) (e++d++R)) = some (Z ([true]++b++L) (f++R)) := by rfl
theorem bfd (L R : List Bool) : run0 parent 7 (Z ([true]++b++L) (f++R)) = some (Z ([true]++aa++L) (R)) := by rfl
theorem seed22 (L R : List Bool) : run0 parent 22 (Z ([true]++aa++ab++L) (R)) = some (Z ([false]++ab++aa++L) (R)) := by rfl

theorem ba2 (L R : List Bool) :
    run0 parent 6 (Z ([true]++aa++L) (e++R)) = some (Z ([true]++L) (e++aa++R)) := by rfl
theorem bba2 (L R : List Bool) :
    run0 parent 7 (Z ([true]++b++L) (e++aa++R)) = some (Z ([false]++aa++L) (e++a++R)) := by rfl
theorem arr2 (L R : List Bool) :
    run0 parent 6 (Z ([false]++L) ((e++a)++aa++R)) = some (Z ([false]++ab++L) ((e++a)++R)) := by rfl

theorem a_comm (k : Nat) : rep aa k ++ a = a ++ rep aa k := by
  induction k with
  | zero => simp [rep]
  | succ k ih => simp only [rep,aa,List.append_assoc] at *; rw [ih]

theorem leftDigits (k : Nat) (L R : List Bool) :
    run0 parent (12*k+7) (Z ([true]++rep aa k++b++L) (e++d++R)) =
      some (Z ([false]++rep ab k++aa++L) (a++R)) := by
  cases k with
  | zero => simpa [rep] using bbd L R
  | succ k =>
    have h1 := sweepL parent 0 [true] e aa aa 6 ba2 (k+1) (b++L) (d++R)
    have h2 := bba2 L (rep aa k++d++R)
    have h3 := sweepR parent 0 [false] (e++a) aa ab 6 arr2 k (aa++L) (d++R)
    have h4 := ard (rep ab k++aa++L) R
    simp only [Z,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at h1 h2 h3 h4 ⊢
    rw [show 12*(k+1)+7=6*(k+1)+7+6*k+6 by omega]
    have h12 := join0 h1 (by simpa only [rep,List.append_assoc] using h2)
    have h123 := join0 h12 h3
    simpa only [rep,List.append_assoc] using join0 h123 h4

theorem core (j k : Nat) (L R : List Bool) :
    run0 parent (8*j+12*k+11) (Z ([true,true]++rep c j++rep aa k++ab++L) (e++R)) =
      some (Z ([false]++rep c j++rep ab k++aa++L) (a++R)) := by
  have h1 := sweepL parent 0 [true,true] e c d 4 cs j (rep aa k++ab++L) R
  have h2 := ca (rep aa k++b++L) (rep d j++R)
  have h3 := leftDigits k L (rep d j++R)
  have h4 := sweepR parent 0 [false] a d c 4 rest j (rep ab k++aa++L) R
  simp only [Z,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at h1 h2 h3 h4 ⊢
  have eq1 : rep aa k++(ab++L) = a++(rep aa k++(b++L)) := by
    simp only [ab,← List.append_assoc]
    rw [a_comm]
  have h12 := join0 h1 (by simpa only [← eq1] using h2)
  have h123 := join0 h12 h3
  rw [show 8*j+12*k+11=4*j+4+(12*k+7)+4*j by omega]
  exact join0 h123 h4

theorem decrement (j k : Nat) (L : List Bool) :
    run0 parent (8*j+12*k+20) (Z ([false]++rep c j++rep aa k++ab++L) []) =
      some (Z ([false]++rep c (j+1)++rep ab k++aa++L) []) := by
  have h1 := start (rep c j++rep aa k++ab++L)
  have h2 := core j k L []
  have h3 := end0 (rep c j++rep ab k++aa++L)
  simp only [Z,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at h1 h2 h3 ⊢
  rw [show 8*j+12*k+20=5+(8*j+12*k+11)+4 by omega]
  simpa only [rep,List.append_assoc] using join0 (join0 h1 h2) h3

theorem firstHalf (j : Nat) (L R : List Bool) :
    run0 parent (8*j+20) (Z ([false]++rep c j++ab++L) (d++R)) =
      some (Z ([true]++rep c (j+1)++aa++L) R) := by
  cases j with
  | zero =>
    have h1 := startd (ab++L) R
    have h2 := af (b++L) R
    have h3 := bbh L R
    have h4 := endc (aa++L) R
    simp only [Z,rep,ab,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at h1 h2 h3 h4 ⊢
    have H := join0 (join0 (join0 h1 h2) h3) h4
    exact H
  | succ j =>
    have h1 := startd (rep c (j+1)++ab++L) R
    have h2 := cf (rep c j++ab++L) R
    have h3 := core j 0 L (h++R)
    have h4 := rah (rep c j++aa++L) R
    have h5 := endc (c++rep c j++aa++L) R
    simp only [Z,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at h1 h2 h3 h4 h5 ⊢
    rw [show 8*(j+1)+20=5+4+(8*j+12*0+11)+4+4 by omega]
    exact join0 (join0 (join0 (join0 h1 h2) h3) h4) h5

theorem reservoir (j k : Nat) (L R : List Bool) :
    run0 parent (16*j+12*k+50) (Z ([false]++rep c j++ab++rep aa k++ab++L) (d++R)) =
      some (Z ([false]++rep c (j+1)++ab++rep ab k++aa++L) R) := by
  have h1 := firstHalf j (rep aa k++ab++L) R
  have h2 := startb (rep c j++aa++rep aa k++ab++L) R
  have h3 := core j (k+1) L ([false]++R)
  have h4 := endg (rep c j++rep ab (k+1)++aa++L) R
  simp only [Z,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at h1 h2 h3 h4 ⊢
  rw [show 16*j+12*k+50= (8*j+20)+3+(8*j+12*(k+1)+11)+4 by omega]
  exact join0 (join0 (join0 h1 h2) h3) h4

theorem fill (m n : Nat) :
    run0 parent (4*m+12*n+57) (Z ([false]++rep c m++rep aa (n+1)) []) =
      some (Z ([false]++ab++aa++rep ab n) (rep d m)) := by
  have h1 := start (rep c m++rep aa (n+1))
  have h2 := sweepL parent 0 [true,true] e c d 4 cs m (rep aa (n+1)) []
  have h3 := ca (a++rep aa n) (rep d m)
  have h4 := ba (rep aa n) (d++rep d m)
  have h5 := sweepL parent 0 [true] e aa aa 6 ba2 n [] (a++d++rep d m)
  have h6 := emptyb (rep aa n++a++d++rep d m)
  have h7 := emptya (rep aa n++d++rep d m)
  have h8 := sweepR parent 0 [false] e aa ab 6 arr n ab (d++rep d m)
  have h9 := aed (rep ab n++ab) (rep d m)
  have h10 := bfd (rep ab n++ab) (rep d m)
  have h11 := seed22 (rep ab n) (rep d m)
  simp only [Z,rep,aa,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢
  have H := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
  have eq1 : a++(rep (a++a) n++(a++(d++rep d m))) = a++(a++(rep (a++a) n++(d++rep d m))) := by
    have hh := a_comm n
    simp only [aa] at hh
    rw [← List.append_assoc (rep (a++a) n) a (d++rep d m),hh,List.append_assoc]
  rw [eq1] at H
  have H2 := join0 (join0 H h7) h8
  have H3 := join0 (join0 H2 h9) h10
  have hh := rep_snoc ab n
  rw [hh] at H3
  rw [show 4*m+12*n+57=5+4*m+4+3+6*n+3+6+6*n+7+7+22 by omega]
  exact join0 H3 h11

def bits (xs : List Bool) : List Bool :=
  match xs with
  | [] => []
  | false::ys => aa++bits ys
  | true::ys => ab++bits ys

def value (xs : List Bool) : Nat :=
  match xs with
  | [] => 0
  | false::ys => 2*value ys
  | true::ys => 1+2*value ys

def dec (xs : List Bool) : List Bool :=
  match xs with
  | [] => []
  | false::ys => true::dec ys
  | true::ys => false::ys

def conf (j : Nat) (xs : List Bool) (r : Nat) : Z0 :=
  Z ([false]++rep c j++bits xs) (rep d r)

theorem bits_append (xs ys : List Bool) :
    bits (xs++ys) = bits xs++bits ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [bits,ih,List.append_assoc]

theorem bits_zeros (n : Nat) : bits (List.replicate n false) = rep aa n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,bits,rep,ih]

theorem bits_ones (n : Nat) : bits (List.replicate n true) = rep ab n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,bits,rep,ih]

theorem val_zeros (n : Nat) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,value,ih]

theorem val_ones (n : Nat) : value (List.replicate n true)+1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,value,Nat.pow_succ]
    omega

theorem val_pos_split (xs : List Bool) (hp : 0 < value xs) :
    ∃ k t, xs = List.replicate k false++true::t := by
  induction xs with
  | nil => simp [value] at hp
  | cons x xs ih =>
    cases x with
    | true => exact ⟨0,xs,rfl⟩
    | false =>
      obtain ⟨k,t,ht⟩ := ih (by simp [value] at hp; omega)
      exact ⟨k+1,t,by simp [List.replicate_succ,ht]⟩

theorem val_zero_eq (xs : List Bool) (hz : value xs=0) :
    xs = List.replicate xs.length false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | true => simp [value] at hz
    | false =>
      have hz' : value xs=0 := by simp [value] at hz; omega
      simp only [List.length_cons,List.replicate_succ]
      exact congrArg (List.cons false) (ih hz')

theorem dec_len (xs : List Bool) : (dec xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [dec,ih]

theorem dec_val (xs : List Bool) (hp : 0 < value xs) :
    value (dec xs)+1=value xs := by
  induction xs with
  | nil => simp [value] at hp
  | cons x xs ih =>
    cases x with
    | true => simp [dec,value]; omega
    | false =>
      have H := ih (by simp [value] at hp; omega)
      simp [dec,value]
      omega

theorem dec_prefix (k : Nat) (t : List Bool) :
    dec (List.replicate k false++true::t)=List.replicate k true++false::t := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,dec,ih]

theorem dec_run (j : Nat) (xs : List Bool) (hp : 0 < value xs) :
    ∃ k, 0<k ∧ run0 parent k (conf j xs 0) = some (conf (j+1) (dec xs) 0) := by
  obtain ⟨n,t,rfl⟩ := val_pos_split xs hp
  refine ⟨8*j+12*n+20,by omega,?_⟩
  rw [dec_prefix]
  simpa only [conf,rep,bits_append,bits_zeros,bits_ones,bits,List.append_assoc] using decrement j n (bits t)

theorem reservoir_run (j r : Nat) (xs : List Bool) (hp : 0 < value xs) :
    ∃ k, 0<k ∧ run0 parent k (conf j (true::xs) (r+1)) =
        some (conf (j+1) (true::dec xs) r) := by
  obtain ⟨n,t,rfl⟩ := val_pos_split xs hp
  refine ⟨16*j+12*n+50,by omega,?_⟩
  rw [dec_prefix]
  simpa only [conf,rep,bits_append,bits_zeros,bits_ones,bits,List.append_assoc] using reservoir j n (bits t) (rep d r)

theorem drain (r j : Nat) (xs : List Bool) (hv : r ≤ value xs) :
    ∃ k ys, run0 parent k (conf j (true::xs) r) =
        some (conf (j+r) (true::ys) 0) ∧ ys.length=xs.length ∧ value ys+r=value xs := by
  induction r generalizing j xs with
  | zero => exact ⟨0,xs,rfl,rfl,by omega⟩
  | succ r ih =>
    have hp : 0 < value xs := by omega
    obtain ⟨k,hk,h1⟩ := reservoir_run j r xs hp
    have H := dec_val xs hp
    obtain ⟨t,ys,h2,hl,he⟩ := ih (j+1) (dec xs) (by omega)
    refine ⟨k+t,ys,?_,?_,by omega⟩
    · have h3 := join0 h1 h2
      simpa only [show j+1+r=j+(r+1) by omega] using h3
    · rw [hl,dec_len]

def Inv (z : Z0) : Prop :=
  ∃ j xs, z=conf j xs 0 ∧ 2≤xs.length ∧ j+value xs+2 ≤ 2^xs.length

theorem entry_run : run0 parent 84 ⟨0,[],[]⟩ = some (conf 1 [true,false] 0) := by
  decide +kernel

theorem entry_Inv : Inv (conf 1 [true,false] 0) := by
  exact ⟨1,[true,false],rfl,by decide,by decide⟩

theorem progress (z : Z0) (hz : Inv z) :
    ∃ k z', 0<k ∧ run0 parent k z = some z' ∧ Inv z' := by
  obtain ⟨j,xs,rfl,hl,hb⟩ := hz
  by_cases hp : 0<value xs
  · obtain ⟨k,hk,hr⟩ := dec_run j xs hp
    refine ⟨k,_,hk,hr,j+1,dec xs,rfl,?_,?_⟩
    · rwa [dec_len]
    · rw [dec_len]
      have hv := dec_val xs hp
      omega
  · have hz : value xs=0 := by omega
    have he := val_zero_eq xs hz
    obtain ⟨n,hn⟩ : ∃ n, xs.length=n+1 := ⟨xs.length-1,by omega⟩
    have H : xs=List.replicate (n+1) false := by rw [he,hn]
    have hfill : run0 parent (4*j+12*n+57) (conf j xs 0) =
        some (conf 0 (true::false::List.replicate n true) j) := by
      rw [H]
      simpa only [conf,rep,bits,bits_zeros,bits_ones,List.nil_append,List.append_assoc] using fill j n
    have hv := val_ones n
    have hn' : 1≤n := by omega
    have hpw : 2^(n+1)=2*2^n := by rw [Nat.pow_succ,Nat.mul_comm]
    have hpw' : 2^(n+2)=4*2^n := by rw [show n+2=n+1+1 by omega,Nat.pow_succ,hpw]; omega
    rw [hn,hz] at hb
    have hneed : j≤value (false::List.replicate n true) := by simp only [value]; omega
    obtain ⟨t,ys,hd,hy,hv'⟩ := drain j 0 (false::List.replicate n true) hneed
    have hj := join0 hfill hd
    refine ⟨4*j+12*n+57+t,_,by omega,hj, j,true::ys,?_,?_,?_⟩
    · simp
    · simp [hy]
    · simp only [List.length_cons,value] at *
      rw [hy,List.length_replicate,hpw']
      omega

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=
  BB6.Agent10F02Correlated.never_of_section parent Inv 84 _ entry_run entry_Inv progress m hm

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms decrement
#print axioms reservoir
#print axioms fill
#print axioms progress
#print axioms never
#print axioms cover
end BB6.Agent30F03Binary
