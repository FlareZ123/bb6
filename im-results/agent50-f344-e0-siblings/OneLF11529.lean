import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50OneLF11529
open BB6Coverage BB6Coverage.Agent31Pump
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => none
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,false,3⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none

abbrev X : List Bool := [true,true,false]
abbrev Y : List Bool := [false,false,true]
abbrev Z : List Bool := [false,true,true]
abbrev F (l r : List Bool) : Z0 := ⟨5,l,r⟩
abbrev D (l r : List Bool) : Z0 := ⟨3,l,r⟩
abbrev E (l r : List Bool) : Z0 := ⟨4,l,r⟩

def inc : List Bool → List Bool
  | [] => [true]
  | false::ds => true::ds
  | true::ds => false::inc ds
def carryCost : List Bool → Nat
  | [] => 3
  | false::_ => 3
  | true::ds => carryCost ds + 2

theorem rightBlock (L R : List Bool) :
    run0 table 3 (F (false::L) (X++R)) =
      some (F (false::(Y++L)) R) := rfl
theorem rightFirst (R : List Bool) :
    run0 table 3 (F [] (X++R)) = some (F (false::Y) R) := rfl
theorem rightPass (n : Nat) (R : List Bool) :
    run0 table (3*(n+1)) (F [] (rep X (n+1)++R)) =
      some (F (false::rep Y (n+1)) R) := by
  have h0 := rightFirst (rep X n++R)
  have h1 := sweepR table 5 [false] [] X Y 3 rightBlock n Y R
  have h := join0 h0 h1
  rw [show 3*(n+1)=3+3*n by omega]
  change run0 table (3+3*n) (F [] (X++(rep X n++R))) =
    some (F (false::(rep Y n++Y)) R) at h
  rw [rep_snoc Y n] at h
  simpa only [rep,List.append_assoc] using h

theorem enter (L R : List Bool) :
    run0 table 8 (F (false::L) (false::false::R)) =
      some (E (true::true::true::L) R) := rfl

theorem carry (ds L : List Bool) :
    run0 table (carryCost ds) (E (true::L) ds) =
      some (D L (false::inc ds)) := by
  induction ds generalizing L with
  | nil => rfl
  | cons b ds ih =>
    cases b
    · rfl
    · have h0 : run0 table 1 (E (true::L) (true::ds)) =
          some (E (true::true::L) ds) := rfl
      have h1 := ih (true::L)
      have h2 : run0 table 1 (D (true::L) (false::inc ds)) =
          some (D L (false::false::inc ds)) := rfl
      have h := join0 (join0 h0 h1) h2
      simpa only [carryCost,inc,show 1+carryCost ds+1=carryCost ds+2 by omega] using h

theorem clearTwo (L R : List Bool) :
    run0 table 2 (D (true::true::L) R) =
      some (D L (false::false::R)) := rfl
theorem leftBlock (L R : List Bool) :
    run0 table 3 (D (Y++L) R) =
      some (D L (Z++R)) := rfl
theorem leave (R : List Bool) :
    run0 table 2 (D [] R) = some (F [] (true::true::R)) := rfl

theorem rotateBlocks (m : Nat) (R : List Bool) :
    [true,true]++rep Z m++false::R = rep X (m+1)++R := by
  have h := rotate false [true,true] m
  change [false]++rep X m = rep Z m++[false] at h
  calc
    _ = [true,true]++(rep Z m++[false])++R := by
      simp only [List.append_assoc]; rfl
    _ = [true,true]++([false]++rep X m)++R := by rw [← h]
    _ = _ := by simp only [rep,List.append_assoc]; rfl

def home (n : Nat) (ds : List Bool) : Z0 :=
  F [] (rep X (n+1)++false::false::ds)

theorem round (n : Nat) (ds : List Bool) :
    run0 table (6*(n+1)+carryCost ds+12) (home n ds) =
      some (home (n+1) (inc ds)) := by
  have h0 := rightPass n (false::false::ds)
  have h1 := enter (rep Y (n+1)) ds
  have h2 := carry ds (true::true::rep Y (n+1))
  have h3 := clearTwo (rep Y (n+1)) (false::inc ds)
  have h4 := sweepL table 3 [] [] Y Z 3 leftBlock (n+1) [] (false::false::false::inc ds)
  simp only [List.nil_append,List.append_nil] at h4
  have h5 := leave (rep Z (n+1)++false::false::false::inc ds)
  have h := join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5
  rw [show 3*(n+1)+8+carryCost ds+2+3*(n+1)+2=6*(n+1)+carryCost ds+12 by omega] at h
  change run0 table (6*(n+1)+carryCost ds+12) (home n ds) =
      some (F [] ([true,true]++rep Z (n+1)++false::false::false::inc ds)) at h
  rw [rotateBlocks] at h
  exact h

def digits : Nat → List Bool
  | 0 => [true]
  | n+1 => inc (digits n)
def family (n : Nat) : Z0 := home (n+2) (digits n)
theorem first : run0 table 42 ⟨0,[],[]⟩ = some (family 0) := by decide
theorem growth (n : Nat) :
    run0 table (6*(n+3)+carryCost (digits n)+12) (family n) =
      some (family (n+1)) := by
  simpa only [family,digits,Nat.add_assoc,Nat.add_comm 1 2] using round (n+2) (digits n)

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 42 (fun n => 6*(n+3)+carryCost (digits n)+12)
    first (by intro; omega) growth m hm
#print axioms round
#print axioms growth
#print axioms never
end BB6.Agent50OneLF11529
