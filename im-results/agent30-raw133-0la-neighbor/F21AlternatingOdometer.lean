import BinaryGrowthCore
import F02CorrelatedProof

namespace BB6.Agent10F21Pair
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def p0 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,false,5⟩, some ⟨true,false,4⟩, some ⟨true,true,2⟩, some ⟨false,false,0⟩, some ⟨false,false,3⟩, some ⟨true,false,0⟩, some ⟨true,true,3⟩])
def p1 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,2⟩, some ⟨true,false,4⟩, some ⟨true,true,2⟩, some ⟨false,false,0⟩, some ⟨false,false,3⟩, some ⟨true,false,0⟩, some ⟨true,true,3⟩])

def x := rep [false,true]
def u := rep [true,false]
def y := rep [true]

@[simp] theorem x_zero : x 0 = [] := rfl
@[simp] theorem u_zero : u 0 = [] := rfl
@[simp] theorem y_zero : y 0 = [] := rfl
theorem x_succ (n : Nat) : x (n+1) = false::true::x n := rfl
theorem u_succ (n : Nat) : u (n+1) = true::false::u n := rfl
theorem y_succ (n : Nat) : y (n+1) = true::y n := rfl

theorem rep_add (P : List Bool) (a b : Nat) : rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [rep,ih,List.append_assoc]

theorem x_add (a b : Nat) : x (a+b) = x a ++ x b := rep_add _ _ _
theorem y_add (a b : Nat) : y (a+b) = y a ++ y b := rep_add _ _ _

theorem x_push (n : Nat) (L : List Bool) : x n ++ false::true::L = x (n+1) ++ L := by
  rw [x_add]
  simp [x,rep,List.append_assoc]
theorem y_push (n : Nat) (L : List Bool) : y n ++ true::L = y (n+1) ++ L := by
  rw [y_add]
  simp [y,rep,List.append_assoc]

def BL (R : List Bool) : Z0 := ⟨0,[],R⟩
def AC (L : List Bool) (j c : Nat) : Z0 := ⟨0,true::L,u j++x 1++y c⟩
def CC (L R : List Bool) : Z0 := ⟨2,R.headD false::true::L,R.tail⟩
def DC (L R : List Bool) : Z0 := ⟨3,L,R⟩

/-- All primitive laws refer to arbitrary untouched tails. The C1 variants
differ only in the cost of the same rightward one-cell scan. -/
structure Laws (p : PartialMachine) (t : Nat) : Prop where
  start : ∀ R, run0 p 2 (BL (false::R)) = some (CC [true] R)
  cPair : ∀ L R, run0 p 2 (CC L (false::true::R)) = some (CC (false::true::L) R)
  cOne : ∀ L R, run0 p t (CC L (true::R)) = some (CC (true::L) R)
  cStop : ∀ L R, run0 p 3 (CC L (false::false::R)) = some ⟨0,true::L,false::true::R⟩
  cBlank : ∀ L, run0 p 3 (CC L []) = some (AC L 0 0)
  aPop : ∀ L R, run0 p 2 ⟨0,true::false::true::L,R⟩ = some ⟨0,true::L,true::false::R⟩
  aD : ∀ L R, run0 p 4 ⟨0,true::true::L,R⟩ = some (DC L (false::true::R))
  dPair : ∀ L R, run0 p 2 (DC (false::true::L) R) = some (DC L (false::true::R))
  dOne : ∀ L R, run0 p 1 (DC (true::L) R) = some (CC L R)
  dBlank : ∀ R, run0 p 2 (DC [] R) = some (BL (false::true::R))

theorem laws0 : Laws p0 3 := by constructor <;> intros <;> rfl
theorem laws1 : Laws p1 1 := by constructor <;> intros <;> rfl

def Route (p : PartialMachine) (a b : Z0) : Prop := ∃ n, run0 p n a = some b
def Positive (p : PartialMachine) (a b : Z0) : Prop := ∃ n, 0 < n ∧ run0 p n a = some b

theorem route_refl (p : PartialMachine) (a : Z0) : Route p a a := ⟨0,rfl⟩
theorem route_of_run {p : PartialMachine} {a b : Z0} {n : Nat}
    (h : run0 p n a = some b) : Route p a b := ⟨n,h⟩
theorem route_trans {p : PartialMachine} {a b c : Z0}
    (h : Route p a b) (g : Route p b c) : Route p a c := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨k,hk⟩ := g
  exact ⟨n+k,join0 hn hk⟩
theorem pos_route {p : PartialMachine} {a b : Z0} (h : Positive p a b) : Route p a b := by
  obtain ⟨n,_,hn⟩ := h
  exact ⟨n,hn⟩
theorem pos_trans {p : PartialMachine} {a b c : Z0}
    (h : Positive p a b) (g : Route p b c) : Positive p a c := by
  obtain ⟨n,hp,hn⟩ := h
  obtain ⟨k,hk⟩ := g
  exact ⟨n+k,by omega,join0 hn hk⟩
theorem pos_of_run {p : PartialMachine} {a b : Z0} {n : Nat}
    (hp : 0<n) (h : run0 p n a = some b) : Positive p a b := ⟨n,hp,h⟩

theorem c_pairs (p : PartialMachine) (t : Nat) (h : Laws p t)
    (n : Nat) (L R : List Bool) : Route p (CC L (x n++R)) (CC (x n++L) R) := by
  induction n generalizing L with
  | zero => exact route_refl _ _
  | succ n ih =>
    have h1 := route_of_run (h.cPair L (x n++R))
    have h2 := ih (false::true::L)
    rw [x_push] at h2
    exact route_trans h1 h2

theorem c_ones (p : PartialMachine) (t : Nat) (h : Laws p t)
    (n : Nat) (L R : List Bool) : Route p (CC L (y n++R)) (CC (y n++L) R) := by
  induction n generalizing L with
  | zero => exact route_refl _ _
  | succ n ih =>
    have h1 := route_of_run (h.cOne L (y n++R))
    have h2 := ih (true::L)
    rw [y_push] at h2
    exact route_trans h1 h2

theorem d_pairs (p : PartialMachine) (t : Nat) (h : Laws p t)
    (n : Nat) (L R : List Bool) : Route p (DC (x n++L) R) (DC L (x n++R)) := by
  induction n generalizing R with
  | zero => exact route_refl _ _
  | succ n ih =>
    have h1 := route_of_run (h.dPair (x n++L) R)
    have h2 := ih (false::true::R)
    rw [x_push] at h2
    exact route_trans h1 h2

theorem a_pop (p : PartialMachine) (t : Nat) (h : Laws p t)
    (L : List Bool) (j c : Nat) : Route p (AC (false::true::L) j c) (AC L (j+1) c) := by
  exact route_of_run (h.aPop L (u j++x 1++y c))

theorem a_pops (p : PartialMachine) (t : Nat) (h : Laws p t)
    (n : Nat) (L : List Bool) (j c : Nat) : Route p (AC (x n++L) j c) (AC L (j+n) c) := by
  induction n generalizing j with
  | zero => exact route_refl _ _
  | succ n ih =>
    have h1 := a_pop p t h (x n++L) j c
    have h2 := ih (j+1)
    rw [show j+1+n=j+(n+1) by omega] at h2
    exact route_trans h1 h2

/-- After taking two extra-one tokens and the intervening alternating
pairs, scan back right across the transferred pairs. -/
theorem toC (p : PartialMachine) (t : Nat) (h : Laws p t)
    (k : Nat) (L : List Bool) (j c : Nat) :
    Route p (AC (true::(x k++true::L)) j c) (CC (x (k+1)++L) (u j++x 1++y c)) := by
  let R := u j++x 1++y c
  have h1 := route_of_run (h.aD (x k++true::L) R)
  have h2 := d_pairs p t h k (true::L) (false::true::R)
  rw [x_push] at h2
  have h3 := route_of_run (h.dOne L (x (k+1)++R))
  have h4 := c_pairs p t h (k+1) L R
  exact route_trans h1 (route_trans h2 (route_trans h3 h4))

/-- If the left token word has only one remaining extra one, the
leftward sweep reaches the blank exterior and returns to A0. -/
theorem bottom (p : PartialMachine) (t : Nat) (h : Laws p t)
    (k j c : Nat) : Route p (AC (true::x k) j c) (BL (x (k+2)++u j++x 1++y c)) := by
  let R := u j++x 1++y c
  have h1 := route_of_run (h.aD (x k) R)
  have h2 := d_pairs p t h k [] (false::true::R)
  rw [x_push] at h2
  simp only [List.append_nil] at h2
  have h3 := route_of_run (h.dBlank (x (k+1)++R))
  have hh := route_trans h1 (route_trans h2 h3)
  simpa [AC,R,List.append_assoc,x_succ] using hh

theorem right_pos (j c : Nat) :
    u (j+1)++x 1++y c = true::(x j++false::false::y (c+1)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [u_succ]
    simp only [List.cons_append]
    rw [ih]
    rfl

/-- Positive transferred-pair count: the first double zero is inside
the finite right word. Each rotation consumes one extra-one token. -/
theorem jump_pos (p : PartialMachine) (t : Nat) (h : Laws p t)
    (k j c : Nat) (L : List Bool) :
    Route p (AC (true::(x k++true::L)) (j+1) c)
      (AC (x j++true::(x (k+1)++L)) 0 (c+1)) := by
  have h1 := toC p t h k L (j+1) c
  rw [right_pos] at h1
  have h2 := route_of_run (h.cOne (x (k+1)++L) (x j++false::false::y (c+1)))
  have h3 := c_pairs p t h j (true::(x (k+1)++L)) (false::false::y (c+1))
  have h4 := route_of_run (h.cStop (x j++true::(x (k+1)++L)) (y (c+1)))
  exact route_trans h1 (route_trans h2 (route_trans h3 h4))

/-- No transferred pairs: scan the right ones to the blank exterior,
returning all of them as extra-one tokens on the left. -/
theorem jump_zero (p : PartialMachine) (t : Nat) (h : Laws p t)
    (k c : Nat) (L : List Bool) :
    Route p (AC (true::(x k++true::L)) 0 c)
      (AC (y c++x (k+2)++L) 0 0) := by
  have h1 := toC p t h k L 0 c
  have h2 := c_pairs p t h 1 (x (k+1)++L) (y c)
  have h3 := c_ones p t h c (x (k+2)++L) []
  simp only [List.append_nil] at h3
  have h4 := route_of_run (h.cBlank (y c++x (k+2)++L))
  have hh := route_trans h1 (route_trans h2 h3)
  have hh' : Route p (AC (true::(x k++true::L)) 0 c) (CC (y c++x (k+2)++L) []) := by
    simpa only [List.append_assoc] using hh
  exact route_trans hh' h4

/-- Repeated positive rotations consume the remaining j extra ones,
while increasing the alternating interval and the right run of ones. -/
theorem walk (p : PartialMachine) (t : Nat) (h : Laws p t)
    (j k c : Nat) (L : List Bool) :
    Route p (AC (true::(x k++y (j+1)++L)) j c)
      (AC (true::(x (k+j)++true::L)) 0 (c+j)) := by
  induction j generalizing k c with
  | zero => simpa [y_succ] using (route_refl p (AC (true::(x k++true::L)) 0 c))
  | succ j ih =>
    have h1 := jump_pos p t h k j c (y (j+1)++L)
    have h2 := a_pops p t h j (true::(x (k+1)++y (j+1)++L)) 0 (c+1)
    have h3 := ih (k+1) (c+1)
    rw [show k+1+j=k+(j+1) by omega,show c+1+j=c+(j+1) by omega] at h3
    simp only [List.append_assoc,Nat.zero_add] at h1 h2 h3
    have hh := route_trans h1 (route_trans h2 h3)
    simpa only [y_succ,List.append_assoc,List.cons_append] using hh

theorem rotate_many (p : PartialMachine) (t : Nat) (h : Laws p t)
    (n : Nat) (L : List Bool) :
    Route p (AC (y (n+2)++L) n 0) (AC (y n++x (n+2)++L) 0 0) := by
  have h1 := walk p t h n 0 0 L
  have h2 := jump_zero p t h n n L
  simp only [x_zero,List.nil_append,Nat.zero_add] at h1
  have hh := route_trans h1 h2
  simpa only [y_succ,List.cons_append] using hh

/-- g(k)=2^(k+1)-2. Defining it by its recurrence keeps all
count identities in linear arithmetic, with no huge exponent evaluation. -/
def g : Nat → Nat
  | 0 => 0
  | k+1 => 2*g k+2

/-- Every run of g(k) extra-one tokens can be converted to the same
number of alternating tokens, for arbitrary untouched left suffix.
The two recursive calls surround a single exact rotation walk. -/
theorem reduce (p : PartialMachine) (t : Nat) (h : Laws p t)
    (k : Nat) (L : List Bool) :
    Route p (AC (y (g k)++L) 0 0) (AC (x (g k)++L) 0 0) := by
  induction k generalizing L with
  | zero => exact route_refl _ _
  | succ k ih =>
    let n := g k
    have h1 := ih (y (n+2)++L)
    have h2 := a_pops p t h n (y (n+2)++L) 0 0
    have h3 := rotate_many p t h n L
    have h4 := ih (x (n+2)++L)
    simp only [Nat.zero_add,List.append_assoc] at h1 h2 h3 h4
    have hh := route_trans h1 (route_trans h2 (route_trans h3 h4))
    change Route p (AC (y (2*n+2)++L) 0 0) (AC (x (2*n+2)++L) 0 0)
    rw [show 2*n+2=n+(n+2) by omega,y_add,x_add]
    simpa only [n,List.append_assoc] using hh

/-- Blank-left configurations. The parameter a is one less than the
initial number of alternating pairs, so all starts have a known 01. -/
def Xcfg (a b c : Nat) : Z0 :=
  BL (x (a+1)++true::(x b++false::false::y c))
def Ycfg (a c : Nat) : Z0 := BL (x (a+1)++y c)

theorem x_entry (p : PartialMachine) (t : Nat) (h : Laws p t)
    (a b c : Nat) :
    Positive p (Xcfg a b c) (AC (x b++true::(x a++[true,true])) 0 c) := by
  let R := x b++false::false::y c
  have h1 := pos_of_run (by decide : 0<2) (h.start (true::(x a++true::R)))
  have h2 := route_of_run (h.cOne [true] (x a++true::R))
  have h3 := c_pairs p t h a [true,true] (true::R)
  have h4 := route_of_run (h.cOne (x a++[true,true]) R)
  have h5 := c_pairs p t h b (true::(x a++[true,true])) (false::false::y c)
  have h6 := route_of_run (h.cStop (x b++true::(x a++[true,true])) (y c))
  exact pos_trans h1 (route_trans h2 (route_trans h3 (route_trans h4 (route_trans h5 h6))))

theorem y_entry (p : PartialMachine) (t : Nat) (h : Laws p t)
    (a c : Nat) :
    Positive p (Ycfg a c) (AC (y c++x a++[true,true]) 0 0) := by
  have h1 := pos_of_run (by decide : 0<2) (h.start (true::(x a++y c)))
  have h2 := route_of_run (h.cOne [true] (x a++y c))
  have h3 := c_pairs p t h a [true,true] (y c)
  have h4 := c_ones p t h c (x a++[true,true]) []
  simp only [List.append_nil] at h4
  have h5 := route_of_run (h.cBlank (y c++x a++[true,true]))
  have hh := pos_trans h1 (route_trans h2 (route_trans h3 h4))
  have hh' : Positive p (Ycfg a c) (CC (y c++x a++[true,true]) []) := by
    simpa [Ycfg,x_succ,List.append_assoc] using hh
  exact pos_trans hh' h5

theorem bottom_pos (p : PartialMachine) (t : Nat) (h : Laws p t)
    (k j c : Nat) : Route p (AC (true::x k) (j+1) c) (Xcfg (k+1) j (c+1)) := by
  have hh := bottom p t h k (j+1) c
  have he : x (k+2)++u (j+1)++x 1++y c =
      x (k+2)++true::(x j++false::false::y (c+1)) := by
    rw [← right_pos]
    simp only [List.append_assoc]
  rw [he] at hh
  exact hh

theorem bottom_zero (p : PartialMachine) (t : Nat) (h : Laws p t)
    (k c : Nat) : Route p (AC (true::x k) 0 c) (Ycfg (k+2) c) := by
  have hh := bottom p t h k 0 c
  simp only [u_zero,List.append_nil] at hh
  rw [← x_add] at hh
  exact hh

/-- Two positive rotations followed by popping the alternating prefix. -/
theorem x_mid (p : PartialMachine) (t : Nat) (h : Laws p t)
    (a b c : Nat) :
    Positive p (Xcfg a (b+2) c) (AC (true::x (a+2)) b (c+2)) := by
  have h1 := x_entry p t h a (b+2) c
  have h2 := a_pops p t h (b+2) (true::(x a++[true,true])) 0 c
  have h3 := jump_pos p t h a (b+1) c [true]
  have h4 := a_pops p t h (b+1) (true::(x (a+1)++[true])) 0 (c+1)
  have h5 := jump_pos p t h (a+1) b (c+1) []
  simp only [List.append_nil] at h5
  have h6 := a_pops p t h b (true::x (a+2)) 0 (c+2)
  simp only [Nat.zero_add] at h2 h4 h6
  exact pos_trans h1 (route_trans h2 (route_trans h3 (route_trans h4 (route_trans h5 h6))))

theorem x_next (p : PartialMachine) (t : Nat) (h : Laws p t)
    (a b c : Nat) : Positive p (Xcfg a (b+3) c) (Xcfg (a+3) b (c+3)) :=
  pos_trans (x_mid p t h a (b+1) c) (bottom_pos p t h (a+2) b (c+2))

theorem x_end (p : PartialMachine) (t : Nat) (h : Laws p t)
    (a c : Nat) : Positive p (Xcfg a 2 c) (Ycfg (a+4) (c+2)) :=
  pos_trans (x_mid p t h a 0 c) (bottom_zero p t h (a+2) (c+2))

/-- Sweep b by threes, preserving its residue; no finite b cap. -/
theorem x_repeat (p : PartialMachine) (t : Nat) (h : Laws p t)
    (n a b c : Nat) :
    Route p (Xcfg a (b+3*n) c) (Xcfg (a+3*n) b (c+3*n)) := by
  induction n generalizing a c with
  | zero => exact route_refl _ _
  | succ n ih =>
    have h1 := pos_route (x_next p t h a (b+3*n) c)
    have h2 := ih (a+3) (c+3)
    have hh := route_trans h1 h2
    simpa only [show b+3*(n+1)=b+3*n+3 by omega,
      show a+3*(n+1)=a+3+3*n by omega,show c+3*(n+1)=c+3+3*n by omega] using hh

/-- With no middle pairs, the first zero-rotation exposes g(k)
extra ones, which are converted by reduce. -/
theorem x_reset (p : PartialMachine) (t : Nat) (h : Laws p t)
    (k : Nat) : Positive p (Xcfg (g k) 0 (g k)) (Xcfg 1 (2*g k+1) 1) := by
  let c := g k
  have h1 := x_entry p t h c 0 c
  have h2 := jump_zero p t h c c [true]
  have h3 := reduce p t h k (x (c+2)++[true])
  have h4 := a_pops p t h (c+(c+2)) [true] 0 0
  have h5 := bottom_pos p t h 0 (2*c+1) 0
  have h12 := pos_trans h1 h2
  simp only [List.append_assoc] at h12 h3
  have h123 := pos_trans h12 h3
  have h123' : Positive p (Xcfg c 0 c) (AC (x (c+(c+2))++[true]) 0 0) := by
    simpa only [x_add,List.append_assoc] using h123
  have h1234 := pos_trans h123' h4
  simp only [Nat.zero_add] at h1234
  have he : c+(c+2)=(2*c+1)+1 := by omega
  rw [he] at h1234
  exact pos_trans h1234 h5

theorem y_reset (p : PartialMachine) (t : Nat) (h : Laws p t)
    (k : Nat) : Positive p (Ycfg (g k+2) (g k)) (Xcfg 2 (2*g k) 2) := by
  let c := g k
  have h1 := y_entry p t h (c+2) c
  have h2 := reduce p t h k (x (c+2)++[true,true])
  simp only [List.append_assoc] at h1 h2
  have hh := pos_trans h1 h2
  have hh' : Positive p (Ycfg (c+2) c) (AC (x (c+(c+2))++[true,true]) 0 0) := by
    simpa only [x_add,List.append_assoc] using hh
  have h3 := a_pops p t h (c+(c+2)) [true,true] 0 0
  have h4 := jump_pos p t h 0 (2*c+1) 0 []
  have h5 := a_pops p t h (2*c+1) (true::x 1) 0 1
  have h6 := bottom_pos p t h 1 (2*c) 1
  have hh3 := pos_trans hh' h3
  simp only [Nat.zero_add] at hh3 h5
  have he : c+(c+2)=(2*c+1)+1 := by omega
  rw [he] at hh3
  have hh4 := pos_trans hh3 h4
  exact pos_trans hh4 (route_trans h5 h6)

def m : Nat → Nat
  | 0 => 0
  | n+1 => 4*m n+2

theorem g_even (n : Nat) : g (2*n) = 3*m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,g,g,ih,m]
    omega

def family (n : Nat) : Z0 := Ycfg (g (2*n)+2) (g (2*n))

/-- Exact, strictly positive return between successive blank-left
sections: g(2n) -> g(2n+2), without ever asking for B1. -/
theorem growth (p : PartialMachine) (t : Nat) (h : Laws p t)
    (n : Nat) : Positive p (family n) (family (n+1)) := by
  let a := m n
  have e0 : g (2*n)=3*a := g_even n
  have e1 : g (2*n+1)=6*a+2 := by rw [g,e0]; omega
  have e2 : g (2*(n+1))=12*a+6 := by
    rw [show 2*(n+1)=(2*n+1)+1 by omega,g,e1]
    omega
  have h1 := y_reset p t h (2*n)
  rw [e0] at h1
  have h2 := x_repeat p t h (2*a) 2 0 2
  have h2' : Route p (Xcfg 2 (2*(3*a)) 2) (Xcfg (6*a+2) 0 (6*a+2)) := by
    simpa only [show 0+3*(2*a)=2*(3*a) by omega,show 2+3*(2*a)=6*a+2 by omega] using h2
  have h3 := x_reset p t h (2*n+1)
  rw [e1] at h3
  have h4 := x_repeat p t h (4*a+1) 1 2 1
  have h4' : Route p (Xcfg 1 (2*(6*a+2)+1) 1) (Xcfg (12*a+4) 2 (12*a+4)) := by
    simpa only [show 2+3*(4*a+1)=2*(6*a+2)+1 by omega,show 1+3*(4*a+1)=12*a+4 by omega] using h4
  have h5 := x_end p t h (12*a+4) (12*a+4)
  have hh := pos_trans h1 (route_trans h2' (route_trans (pos_route h3) (route_trans h4' (pos_route h5))))
  simpa only [family,e0,e2] using hh

theorem entry0 : run0 p0 11 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem entry1 : run0 p1 11 ⟨0,[],[]⟩ = some (family 0) := by rfl

def Inv (z : Z0) : Prop := ∃ i, z = family i

theorem cover_of_laws (p : PartialMachine) (t : Nat) (h : Laws p t)
    (he : run0 p 11 ⟨0,[],[]⟩ = some (family 0)) (B : Nat) :
    Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section p Inv 11 (family 0) he ⟨0,rfl⟩ _ m hm
  intro z hz
  obtain ⟨i,rfl⟩ := hz
  obtain ⟨n,hn,hr⟩ := growth p t h i
  exact ⟨n,family (i+1),hn,hr,⟨i+1,rfl⟩⟩

theorem p0_cover (B : Nat) : Cover (WeightedBound B) p0 := cover_of_laws p0 3 laws0 entry0 B
theorem p1_cover (B : Nat) : Cover (WeightedBound B) p1 := cover_of_laws p1 1 laws1 entry1 B
#print axioms reduce
#print axioms growth
#print axioms p0_cover
#print axioms p1_cover
end BB6.Agent10F21Pair
