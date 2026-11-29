import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1ZeroLE.Growth3062

def p : PartialMachine := table [21,22,22,0,11,6,16,23,4,19,25,20]
abbrev ones (n : Nat) := rep [true] n
theorem ones_succ (n : Nat) : ones (n+1) = true::ones n := rfl
theorem ones_add (m n : Nat) : ones (m+n) = ones m ++ ones n := by
  induction m with
  | zero => simp [ones,rep]
  | succ m ih => rw [show m+1+n=m+n+1 by omega,ones_succ,ih,ones_succ]; rfl

def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def mid (a b : Nat) : Z0 := A (false::ones (4*a+2)) (false::false::ones (2*b+1))
theorem sweepD (n : Nat) (L R : List Bool) : run0 p n ⟨3,true::L,ones n++R⟩ = some ⟨3,true::(ones n++L),R⟩ := by
  simpa only [List.nil_append,List.cons_append,Nat.one_mul] using sweepR p 3 [true] [] [true] [true] 1 (by intro L R; rfl) n L R

theorem moveA (L R : List Bool) : run0 p 11 (A (true::true::true::L) (false::false::false::R)) = some (A (true::true::L) (false::false::false::true::R)) := by rfl

theorem sweepA (n : Nat) (L R : List Bool) : run0 p (11*n) (A ([true,true]++ones n++L) ([false,false,false]++R)) = some (A ([true,true]++L) ([false,false,false]++ones n++R)) :=
  sweepL p 0 [true,true] [false,false,false] [true] [true] 11 moveA n L R

theorem resetEnter (L : List Bool) : run0 p 10 (A (false::true::true::L) [false,false,true]) = some (A (true::true::true::L) [false,false,false,true]) := by rfl

theorem resetFinish (R : List Bool) : run0 p 12 (A [true,true] (false::false::false::R)) = some (A [false,true,true] (false::false::true::R)) := by rfl

theorem reset (a : Nat) : run0 p (44*a+33) (mid a 0) = some (mid 0 (2*a+1)) := by
  have h1 := resetEnter (ones (4*a))
  have h2 := sweepA (4*a+1) [] [true]
  simp only [List.append_nil] at h2
  rw [List.append_assoc [false,false,false],show [true]=ones 1 by rfl,← ones_add] at h2
  have h3 := resetFinish (ones (4*a+2))
  have H := join0 (join0 h1 h2) h3
  rw [show 10+11*(4*a+1)+12=44*a+33 by omega] at H
  unfold mid
  rw [show 4*a+2=4*a+1+1 by omega,show 2*(2*a+1)+1=4*a+2+1 by omega,ones_succ,ones_succ,ones_succ (4*a+2)]
  exact H

theorem enter (a b : Nat) : run0 p (2*b+10) (mid a (b+1)) = some (A (ones (2*b+2)++false::ones (4*a+4)) [false,true]) := by
  have h1 (L R : List Bool) : run0 p 3 (A (false::L) (false::false::true::R)) = some ⟨3,true::false::true::true::L,R⟩ := by rfl
  have h2 := sweepD (2*b+2) (false::true::true::ones (4*a+2)) []
  rw [List.append_nil] at h2
  have h3 (L : List Bool) : run0 p 5 ⟨3,true::true::true::L,[]⟩ = some (A (true::true::L) [false,true]) := by rfl
  have h2' : run0 p (2*b+2) ⟨3,true::false::true::true::ones (4*a+2),ones (2*b+2)⟩ = some ⟨3,true::true::true::(ones (2*b)++false::true::true::ones (4*a+2)),[]⟩ := by
    simpa only [show 2*b+2=2*b+1+1 by omega,ones_succ,List.cons_append] using h2
  have H := join0 (join0 (h1 (ones (4*a+2)) (ones (2*b+2))) h2') (h3 (ones (2*b)++false::true::true::ones (4*a+2)))
  rw [show 3+(2*b+2)+5=2*b+10 by omega] at H
  unfold mid
  rw [show 2*(b+1)+1=2*b+2+1 by omega,show 4*a+4=4*a+2+1+1 by omega,show 2*b+2=2*b+1+1 by omega]
  simp only [ones_succ,List.cons_append] at H ⊢
  exact H

theorem short (L : List Bool) : run0 p 10 (A (true::true::false::L) [false,true]) = some (A (false::true::true::L) [false,false,true]) := by rfl

theorem prime (L : List Bool) : run0 p 9 (A (true::true::true::L) [false,true]) = some (A (true::true::L) [false,false,false,true]) := by rfl

theorem finish (L R : List Bool) : run0 p 12 (A (true::true::false::L) (false::false::false::R)) = some (A (false::true::true::L) (false::false::true::R)) := by rfl

theorem advance (a b : Nat) : run0 p (24*b+20) (mid a (b+1)) = some (mid (a+1) b) := by
  cases b with
  | zero =>
    have h := join0 (enter a 0) (short (ones (4*a+4)))
    unfold mid
    rw [show 4*(a+1)+2=4*a+4+1+1 by omega,ones_succ,ones_succ]
    exact h
  | succ j =>
    have h1 := enter a (j+1)
    have h2 := prime (ones (2*j+1)++false::ones (4*a+4))
    have h3 := sweepA (2*j+1) (false::ones (4*a+4)) [true]
    rw [List.append_assoc [false,false,false],show [true]=ones 1 by rfl,← ones_add] at h3
    have h4 := finish (ones (4*a+4)) (ones (2*j+2))
    have H := join0 (join0 (join0 h1 (by simpa only [show 2*(j+1)+2=2*j+1+1+1+1 by omega,ones_succ,List.cons_append,List.nil_append,rep] using h2)) h3) h4
    rw [show 2*(j+1)+10+9+11*(2*j+1)+12=24*(j+1)+20 by omega] at H
    unfold mid
    rw [show 4*(a+1)+2=4*a+4+1+1 by omega,show 2*(j+1)+1=2*j+2+1 by omega]
    simp only [ones_succ,List.cons_append] at H ⊢
    exact H

def next (a b : Nat) : Nat × Nat := match b with | 0 => (0,2*a+1) | j+1 => (a+1,j)
def cost (a b : Nat) : Nat := match b with | 0 => 44*a+33 | j+1 => 24*j+20
def iter : Nat → Nat × Nat | 0 => (0,0) | n+1 => next (iter n).1 (iter n).2
def family (n : Nat) := mid (iter n).1 (iter n).2
def period (n : Nat) := cost (iter n).1 (iter n).2
theorem growth (n : Nat) : run0 p (period n) (family n) = some (family (n+1)) := by
  unfold period family
  rw [show iter (n+1) = next (iter n).1 (iter n).2 by rfl]
  cases h : (iter n).2 with
  | zero => simpa [h,cost,next] using reset (iter n).1
  | succ j => simpa [h,cost,next] using advance (iter n).1 j

theorem first : run0 p 13 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 13 period first (by intro n; unfold period cost; split <;> omega) growth m hm
#print axioms growth
#print axioms never
end BB6.Agent23C1ZeroLE.Growth3062
