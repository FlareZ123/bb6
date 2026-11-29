import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10RA266
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,false,4⟩)
  | _,_ => none

abbrev X : List Bool := [false,true]
abbrev Y : List Bool := [true,false]
abbrev TT : List Bool := [true,true]
abbrev H : List Bool := [true,false,true]
def o (n : Nat) : List Bool := rep [true] n

theorem rep_add' (W : List Bool) (a b : Nat) : rep W (a+b) = rep W a ++ rep W b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem repTT (n : Nat) : rep TT n = o (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      rep TT (n+1) = TT++rep TT n := rfl
      _ = TT++o (2*n) := by rw [ih]
      _ = o (2*(n+1)) := by unfold o; rw [show 2*(n+1)=2+2*n by omega,rep_add']; rfl

theorem rotX (n : Nat) : [false] ++ rep Y n = rep X n ++ [false] := rotate false [true] n
theorem rotY (n : Nat) : [true] ++ rep X n = rep Y n ++ [true] := rotate true [false] n

def stage (n : Nat) : Z0 := ⟨4,[false]++rep X (3*(n+1)),H⟩
def body (j m : Nat) : Z0 := ⟨4,[],rep X (j+1)++o (3*m)⟩

theorem prepPair (L R : List Bool) : run0 table 22 ⟨4,([false]++X)++X++L,H++R⟩ = some ⟨4,([false]++X)++L,H++TT++R⟩ := rfl

theorem prepEnd (R : List Bool) : run0 table 17 ⟨4,[false]++X,H++R⟩ = some ⟨4,[],X++X++TT++R⟩ := rfl

theorem prepareAux (k : Nat) :
    run0 table (22*k+17) ⟨4,[false]++rep X (k+1),H⟩ = some ⟨4,[],rep X 2++o (2*(k+1))⟩ := by
  have h1 := sweepL table 4 ([false]++X) H X TT 22 prepPair k [] []
  simp only [List.append_nil,repTT] at h1
  have h2 := prepEnd (o (2*k))
  have G := join0 h1 h2
  have hr : o (2*(k+1)) = TT++o (2*k) := by
    unfold o
    rw [show 2*(k+1)=2+2*k by omega,rep_add']; rfl
  rw [hr]
  simpa only [rep,List.append_assoc,List.nil_append] using G

theorem prepare (n : Nat) : run0 table (22*(3*n+2)+17) (stage n) = some (body 1 (2*(n+1))) := by
  unfold stage body
  simpa only [show 3*n+2+1=3*(n+1) by omega,show 2*(3*(n+1))=3*(2*(n+1)) by omega] using prepareAux (3*n+2)

theorem Astart (R : List Bool) : run0 table 3 ⟨4,[],X++R⟩ = some ⟨0,[false,false,true],[true]++R⟩ := rfl

theorem rightY (L R : List Bool) : run0 table 2 ⟨0,[false,false]++L,Y++R⟩ = some ⟨0,[false,false]++Y++L,R⟩ := rfl

theorem startSweep (j : Nat) (R : List Bool) :
    run0 table (3+2*j) ⟨4,[],rep X (j+1)++R⟩ = some ⟨0,[false,false]++rep Y j++[true],[true]++R⟩ := by
  have h1 := Astart (rep X j++R)
  have h2 := sweepR table 0 [false,false] [] Y Y 2 rightY j [true] ([true]++R)
  simp only [List.nil_append] at h2
  have hr : [true]++(rep X j++R) = rep Y j++([true]++R) := by
    rw [←List.append_assoc,rotY,List.append_assoc]
  rw [hr] at h1
  have G := join0 h1 h2
  simpa only [rep,List.append_assoc] using G

theorem Aturn (L R : List Bool) : run0 table 6 ⟨0,[false,false]++L,[true,true,true,true]++R⟩ = some ⟨4,rep Y 3++L,R⟩ := rfl

theorem leftY (L R : List Bool) : run0 table 2 ⟨4,Y++L,R⟩ = some ⟨4,L,X++R⟩ := rfl

theorem lastY (R : List Bool) : run0 table 2 ⟨4,[true],R⟩ = some ⟨4,[],X++R⟩ := rfl

theorem inner (j m : Nat) : run0 table (4*j+17) (body j (m+1)) = some (body (j+3) m) := by
  have h1 := startSweep j (o (3*(m+1)))
  have hr : [true]++o (3*(m+1)) = [true,true,true,true]++o (3*m) := by
    unfold o
    rw [show 3*(m+1)=3+3*m by omega,rep_add']; rfl
  rw [hr] at h1
  have h2 := Aturn (rep Y j++[true]) (o (3*m))
  simp only [List.append_assoc] at h1 h2
  have G := join0 h1 h2
  have hl : rep Y 3++(rep Y j++[true]) = rep Y (j+3)++[true] := by
    rw [←List.append_assoc,←rep_add',Nat.add_comm]
  rw [hl] at G
  have h3 := sweepL table 4 [] [] Y X 2 leftY (j+3) [true] (o (3*m))
  simp only [List.nil_append] at h3
  have h4 := lastY (rep X (j+3)++o (3*m))
  have J := join0 (join0 G h3) h4
  rw [show 4*j+17=3+2*j+6+2*(j+3)+2 by omega]
  unfold body
  simpa only [rep,List.append_assoc] using J

def triClock : Nat → Nat → Nat
  | _,0 => 0
  | j,m+1 => (4*j+17)+triClock (j+3) m

theorem triangle (j m : Nat) : run0 table (triClock j m) (body j m) = some (body (j+3*m) 0) := by
  induction m generalizing j with
  | zero => simp [triClock,run0]
  | succ m ih =>
    have G := join0 (inner j m) (ih (j+3))
    simpa only [triClock,show j+3+3*m=j+3*(m+1) by omega] using G

theorem triClock_closed (j m : Nat) : triClock j m = 4*j*m+6*m*m+11*m := by
  induction m generalizing j with
  | zero => simp [triClock]
  | succ m ih =>
    simp only [triClock,ih,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm]
    omega

theorem finishA (L : List Bool) : run0 table 22 ⟨0,[false,false]++L,[true]⟩ = some ⟨4,[false,false,true,false]++L,H⟩ := rfl

theorem finish (j : Nat) : run0 table (2*j+25) (body j 0) = some ⟨4,[false]++rep X (j+2),H⟩ := by
  have h1 := startSweep j []
  simp only [List.append_nil] at h1
  have h2 := finishA (rep Y j++[true])
  simp only [List.append_assoc] at h1 h2
  have G := join0 h1 h2
  rw [show 2*j+25=3+2*j+22 by omega]
  unfold body
  have hl : [false,false,true,false]++(rep Y j++[true]) = [false]++rep X (j+2) := by
    change [false]++(X++([false]++(rep Y j++[true]))) = _
    rw [←List.append_assoc [false] (rep Y j) [true],rotX,List.append_assoc]
    change [false]++(X++(rep X j++X)) = _
    rw [rep_snoc]; rfl
  rw [hl] at G
  simpa only [o,rep,List.append_nil] using G

def clock (n : Nat) := (22*(3*n+2)+17)+triClock 1 (2*(n+1))+(2*(1+3*(2*(n+1)))+25)

theorem clock_closed (n : Nat) : clock n = 24*(n+1)*(n+1)+108*(n+1)+22 := by
  simp only [clock,triClock_closed,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [show 2*(2*(6*n))=24*n by omega]
  omega

theorem growth (n : Nat) : run0 table (clock n) (stage n) = some (stage (2*n+2)) := by
  have G := join0 (join0 (prepare n) (triangle 1 (2*(n+1)))) (finish (1+3*(2*(n+1))))
  unfold clock stage
  simpa only [stage,show 1+3*(2*(n+1))+2=3*(2*n+2+1) by omega] using G

def param : Nat → Nat | 0 => 0 | n+1 => 2*param n+2

theorem entry : run0 table 42 ⟨0,[],[]⟩ = some (stage 0) := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => stage (param n)) 42
    (fun n => clock (param n)) entry (by intro n; unfold clock; omega)
    (by intro n; exact growth (param n)) m hm

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent16Raw44B10RA266
