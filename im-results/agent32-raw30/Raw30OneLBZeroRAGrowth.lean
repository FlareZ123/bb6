import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneLBZeroRAGrowth
open BB6Coverage BB6Coverage.Agent31Pump

-- Literal table 1RB0LE1RC0RA0RD1LB1LB1RE1LA0LF1LE---
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | _,_ => none

def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩
def P10 (n : Nat) := rep [true,false] n
def P01 (n : Nat) := rep [false,true] n
def Ones (n : Nat) := rep [true] n
def cfg (a b k : Nat) : Z0 :=
  E [] (false::(P10 a ++ false::(P10 b ++ [false,true,false] ++ Ones k)))

-- Seven arbitrary-tail literal macros, no simulation extrapolation.
theorem start (R : List Bool) :
    run0 table 3 (E [] (false::R)) = some (A [false,false,true] R) := by rfl
theorem forwardOne (L R : List Bool) :
    run0 table 2 (A (false::false::L) (true::false::R)) =
      some (A (false::false::true::false::L) R) := by rfl
theorem middleMore (L R : List Bool) :
    run0 table 5 (A (false::false::L) (false::true::false::R)) =
      some (E (false::true::false::L) (false::false::R)) := by rfl
theorem middleZero (L R : List Bool) :
    run0 table 9 (A (false::false::L) (false::false::true::false::R)) =
      some (F (false::L) (false::false::true::false::true::R)) := by rfl
theorem backE (L R : List Bool) :
    run0 table 2 (E (false::true::L) R) = some (E L (false::true::R)) := by rfl
theorem backF (L R : List Bool) :
    run0 table 2 (F (false::true::L) R) = some (F L (false::true::R)) := by rfl
theorem finish (R : List Bool) :
    run0 table 7 (F [] R) = some (E [] (false::true::false::R)) := by rfl

theorem frameQ (a : Nat) : false::(P10 a ++ [true]) = P01 (a+1) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change false::true::(false::(P10 a ++ [true])) = false::true::P01 (a+1)
    rw [ih]

theorem frameQQ (a : Nat) :
    false::true::false::(P10 a ++ [true]) = P01 (a+2) := by
  change false::true::(false::(P10 a ++ [true])) = false::true::P01 (a+1)
  rw [frameQ]

theorem qrot (n : Nat) (R : List Bool) :
    P01 n ++ false::R = false::(P10 n ++ R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false::true::(P01 n ++ false::R) = false::true::false::(P10 n ++ R)
    rw [ih]

theorem forward (a : Nat) (R : List Bool) :
    run0 table (3+2*a) (E [] (false::(P10 a ++ R))) =
      some (A (false::false::(P10 a ++ [true])) R) := by
  have hs := sweepR table 0 [false,false] [] [true,false] [true,false] 2
    (by intro L R; rfl) a [true] R
  change run0 table (2*a) (A [false,false,true] (P10 a ++ R)) =
    some (A (false::false::(P10 a ++ [true])) R) at hs
  exact join0 (start (P10 a ++ R)) hs

theorem more (a b k : Nat) :
    run0 table (4*a+12) (cfg a (b+1) k) = some (cfg (a+2) b k) := by
  let R := P10 b ++ [false,true,false] ++ Ones k
  have h1 := forward a (false::true::false::R)
  have h2 := middleMore (P10 a ++ [true]) R
  have h12 := join0 h1 h2
  rw [frameQQ] at h12
  have hs := sweepL table 4 [] [] [false,true] [false,true] 2
    (by intro L R; rfl) (a+2) [] (false::false::R)
  simp only [List.append_nil,List.nil_append] at hs
  change run0 table (2*(a+2)) (E (P01 (a+2)) (false::false::R)) =
    some (E [] (P01 (a+2) ++ false::false::R)) at hs
  have h := join0 h12 hs
  rw [qrot] at h
  rw [show 3+2*a+5+2*(a+2)=4*a+12 by omega] at h
  exact h

theorem zero (a k : Nat) :
    run0 table (4*a+21) (cfg a 0 k) = some (cfg 1 (a+1) (k+1)) := by
  let R := Ones k
  have h1 := forward a (false::false::true::false::R)
  have h2 := middleZero (P10 a ++ [true]) R
  have h12 := join0 h1 h2
  rw [frameQ] at h12
  have hs := sweepL table 5 [] [] [false,true] [false,true] 2
    (by intro L R; rfl) (a+1) [] (false::false::true::false::true::R)
  simp only [List.append_nil,List.nil_append] at hs
  change run0 table (2*(a+1)) (F (P01 (a+1)) (false::false::true::false::true::R)) =
    some (F [] (P01 (a+1) ++ false::false::true::false::true::R)) at hs
  have h123 := join0 h12 hs
  have h := join0 h123 (finish (P01 (a+1) ++ false::false::true::false::true::R))
  rw [qrot] at h
  rw [show 3+2*a+9+2*(a+1)+7=4*a+21 by omega] at h
  simpa [cfg, P10, Ones, rep, R, List.append_assoc] using h

structure Params where
  a : Nat
  b : Nat
  k : Nat
def next (p : Params) : Params :=
  match p.b with
  | 0 => ⟨1,p.a+1,p.k+1⟩
  | b+1 => ⟨p.a+2,b,p.k⟩
def cost (p : Params) : Nat :=
  match p.b with
  | 0 => 4*p.a+21
  | _+1 => 4*p.a+12
def orbit : Nat → Params
  | 0 => ⟨1,2,1⟩
  | n+1 => next (orbit n)
def family (n : Nat) : Z0 :=
  let p := orbit n
  cfg p.a p.b p.k

theorem entry : run0 table 43 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem epoch (p : Params) :
    run0 table (cost p) (cfg p.a p.b p.k) =
      some (cfg (next p).a (next p).b (next p).k) := by
  rcases p with ⟨a,b,k⟩
  cases b with
  | zero => exact zero a k
  | succ b => exact more a b k
theorem growth (n : Nat) :
    run0 table (cost (orbit n)) (family n) = some (family (n+1)) :=
  epoch (orbit n)
theorem positive (p : Params) : 0 < cost p := by
  rcases p with ⟨a,b,k⟩
  cases b <;> simp [cost]

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 43 (fun n => cost (orbit n)) entry
    (fun n => positive (orbit n)) growth m hm

#print axioms more
#print axioms zero
#print axioms never
end BB6.Agent32Raw30OneLBZeroRAGrowth
