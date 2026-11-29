import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent29D122RecursiveGrowth
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none

def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def S : Nat → List Bool
  | 0 => [false,false,false]
  | n+1 => [true,true,true,false]++S n
def R (n : Nat) := false::S n
def h : Nat → Nat
  | 0 => 21
  | n+1 => 3*h n+22

theorem recursive (n : Nat) (a b : Bool) (L : List Bool) :
    run0 table (h n) (A (false::false::a::b::L) (S n)) =
    some (A (b::L) (a::true::R n)) := by
  induction n generalizing a b L with
  | zero => cases a <;> cases b <;> rfl
  | succ n ih =>
    have e1 : run0 table 4 (A (false::false::a::b::L) (S (n+1))) =
        some (A ([false,false,false,false,true,false]++a::b::L) (S n)) := by rfl
    have g1 := ih false false (true::false::a::b::L)
    have e2 : run0 table 3 (A (false::true::false::a::b::L) (false::true::R n)) =
        some (A ([false,false,true,true,true,false]++a::b::L) (S n)) := by rfl
    have g2 := ih true true (true::false::a::b::L)
    have e3 : run0 table 2 (A (true::true::false::a::b::L) (true::true::R n)) =
        some (A (false::a::b::L) ([true,true,true,true]++R n)) := by rfl
    have e4 : run0 table 9 (A (false::a::b::L) ([true,true,true,true]++R n)) =
        some (A ([false,false,true,true,false,true]++a::b::L) (S n)) := by rfl
    have g3 := ih true true (false::true::a::b::L)
    have e5 : run0 table 4 (A (true::false::true::a::b::L) (true::true::R n)) =
        some (A (b::L) (a::true::R (n+1))) := by cases a <;> rfl
    rw [show h (n+1) = 4+(h n+(3+(h n+(2+(9+(h n+4)))))) by simp [h]; omega]
    exact join0 e1 (join0 g1 (join0 e2 (join0 g2 (join0 e3 (join0 e4 (join0 g3 e5))))))

def phase (n : Nat) := A [] ([true,true,false,true,true]++R n)

theorem first (n : Nat) : run0 table 26 (phase n) =
    some (A [false,false,true,true,false,true,true] (S n)) := by rfl

theorem middle (n : Nat) : run0 table 4 (A [true,false,true,true] (true::true::R n)) =
    some (A [] (true::true::R (n+1))) := by rfl

theorem second (n : Nat) : run0 table 41 (A [] (true::true::R (n+1))) =
    some (A [false,false,true,true,false,true,true,true] (S n)) := by rfl

theorem endphase (n : Nat) : run0 table 13 (A [true,false,true,true,true] (true::true::R n)) =
    some (phase (n+1)) := by rfl

theorem epoch (n : Nat) : run0 table (84+2*h n) (phase n) = some (phase (n+1)) := by
  rw [show 84+2*h n = 26+(h n+(4+(41+(h n+13)))) by omega]
  exact join0 (first n) (join0 (recursive n true true [false,true,true])
    (join0 (middle n) (join0 (second n) (join0 (recursive n true true [false,true,true,true]) (endphase n)))))

theorem entry : run0 table 54 ⟨0,[],[]⟩ = some (phase 0) := by rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 54 (fun n => 84+2*h n) entry (by intro n; omega) epoch m hm
#print axioms recursive
#print axioms epoch
#print axioms never
end BB6.Agent29D122RecursiveGrowth
