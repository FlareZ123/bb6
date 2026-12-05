import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50ZeroLF944
open BB6Coverage BB6Coverage.Agent31Pump
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none
abbrev P : List Bool := [true,true,false,false,true,false,false,true,true,true,true,false]
abbrev X : List Bool := [true,true,false,true,true,true,true,true,true,false]
abbrev M : List Bool := [true,true,true,true,true]
abbrev Y : List Bool := [false,false,true,true,true]
abbrev S : List Bool := [false,false,true,true,true,true,false,true,false,false,true,true]
abbrev T : List Bool := [true,false,true,false,false,true,true]
abbrev W : List Bool := [false,false,true,false,false,true,false,false,false,false]
abbrev V : List Bool := [true,false,false,true,false]
abbrev K : List Bool := [true,false,false,true,false,true]
abbrev b1 : List Bool := [true,true,false,false,true,false,true]
abbrev r1 : List Bool := [true,true,true,true,true,false]
abbrev f1 : List Bool := [true]
abbrev b2 : List Bool := [true,false,false,false]
abbrev r2 : List Bool := [true,true,false,true,true,true,true,true]
abbrev z3 : List Bool := [false,false,false]
abbrev d3 : List Bool := [false,false,true]
abbrev a4 : List Bool := [false,false,true,false,true]
abbrev r4 : List Bool := [true,true,false,true,true,true]
abbrev r5 : List Bool := [true,true,false,false,true,true,true,true,true,true,false]
abbrev A (l r : List Bool) : Z0 := ⟨0,l,r⟩
abbrev B (l r : List Bool) : Z0 := ⟨1,l,r⟩
abbrev D (l r : List Bool) : Z0 := ⟨3,l,r⟩
theorem start (r : List Bool) :
  run0 table 180 (A [] (P++r)) = some (B b1 (r1++X++r)) := by rfl

theorem first1 (r : List Bool) :
  run0 table 30 (B b1 (r1++X++r)) = some (B (f1++W++K) (r1++r)) := by rfl

theorem step1 (l r : List Bool) :
  run0 table 30 (B (f1++l) (r1++X++r)) = some (B (f1++W++l) (r1++r)) := by rfl

theorem bridge1 (l r : List Bool) :
  run0 table 3 (B (f1++l) (r1++M++r)) = some (B (b2++l) (r2++r)) := by rfl

theorem first2 (l r : List Bool) :
  run0 table 51 (B (b2++l) (r2++Y++r)) = some (B (f1++V++z3++l) (r2++r)) := by rfl

theorem step2 (l r : List Bool) :
  run0 table 51 (B (f1++l) (r2++Y++r)) = some (B (f1++V++l) (r2++r)) := by rfl

theorem bridge2 (l : List Bool) :
  run0 table 188 (B (f1++V++l) (r2++T)) = some (D (d3++V++V++V++l) T) := by rfl

theorem first3 (l : List Bool) :
  run0 table 35 (D (d3++V++l) T) = some (D (d3++l) S) := by rfl

theorem step3 (l r : List Bool) :
  run0 table 35 (D (d3++V++l) r) = some (D (d3++l) (Y++r)) := by rfl

theorem bridge3 (l r : List Bool) :
  run0 table 39 (D (d3++z3++l) (Y++r)) = some (A (a4++l) (r4++r)) := by rfl

theorem first4 (l r : List Bool) :
  run0 table 134 (A (a4++W++l) (r4++r)) = some (A (a4++l) (r5++M++r)) := by rfl

theorem step4 (l r : List Bool) :
  run0 table 134 (A (a4++W++l) (r5++r)) = some (A (a4++l) (r5++X++r)) := by rfl

theorem finish (r : List Bool) :
  run0 table 51 (A (a4++K) (r5++r)) = some (A [] (P++X++r)) := by rfl

def home (n : Nat) : Z0 := A [] (P++rep X (n+1)++M++rep Y n++S)
theorem first : run0 table 1185 ⟨0,[],[]⟩ = some (home 0) := by decide

theorem growth (n : Nat) : run0 table (945+250*n) (home n) = some (home (n+1)) := by
  let L := rep W (n+1)++W++K
  let R := M++rep Y n++S
  have h0 := start (rep X (n+1)++R)
  have h1 := first1 (rep X (n+1)++R)
  have h2 := sweepR table 1 f1 r1 X W 30 step1 (n+1) (W++K) R
  have h2' : run0 table (30*(n+1)) (B (f1++W++K) (r1++rep X (n+1)++R)) =
      some (B (f1++L) (r1++R)) := by
    simpa only [L,List.append_assoc] using h2
  have h3 := bridge1 L (rep Y n++S)
  have h3' : run0 table 3 (B (f1++L) (r1++R)) =
      some (B (b2++L) (r2++Y++rep Y n++T)) := by
    have hs : S = Y++T := by rfl
    have hr : rep Y n++S = Y++rep Y n++T := by
      rw [hs,← List.append_assoc,rep_snoc]
    simpa only [R,List.append_assoc,hr] using h3
  have h4 := first2 L (rep Y n++T)
  have h5 := sweepR table 1 f1 r2 Y V 51 step2 n (V++z3++L) T
  have h5' : run0 table (51*n) (B (f1++V++z3++L) (r2++rep Y n++T)) =
      some (B (f1++V++rep V n++z3++L) (r2++T)) := by
    have hv : rep V n++V++z3++L = V++rep V n++z3++L := by
      rw [rep_snoc]
    simpa only [List.append_assoc,← List.append_assoc (rep V n) V (z3++L),rep_snoc V n] using h5
  have h6 := bridge2 (rep V n++z3++L)
  have h7 := first3 (V++V++rep V n++z3++L)
  have h8 := sweepL table 3 d3 [] V Y 35
    (by intro l r; simpa only [List.nil_append] using step3 l r) (n+2) (z3++L) S
  have h8' : run0 table (35*(n+2)) (D (d3++V++V++rep V n++z3++L) S) =
      some (D (d3++z3++L) (Y++rep Y (n+1)++S)) := by
    simpa only [rep,List.nil_append,List.append_assoc] using h8
  have h9 := bridge3 L (rep Y (n+1)++S)
  have h10 := first4 (rep W n++W++K) (rep Y (n+1)++S)
  have h10' : run0 table 134 (A (a4++L) (r4++rep Y (n+1)++S)) =
      some (A (a4++rep W (n+1)++K) (r5++M++rep Y (n+1)++S)) := by
    have hw : rep W n++W = rep W (n+1) := by
      rw [rep_snoc]
      rfl
    simpa only [L,rep,List.append_assoc,← List.append_assoc (rep W n) W K,hw] using h10
  have h11 := sweepL table 0 a4 r5 W X 134 step4 (n+1) K (M++rep Y (n+1)++S)
  have h12 := finish (rep X (n+1)++M++rep Y (n+1)++S)
  have h01 := join0 h0 h1
  have h23 := join0 (join0 h2' h3') h4
  have h56 := join0 h5' h6
  have h78 := join0 h7 h8'
  have h910 := join0 h9 h10'
  have h12' : run0 table 51 (A (a4++K) (r5++rep X (n+1)++(M++rep Y (n+1)++S))) = some (home (n+1)) := by
    simpa only [home,rep,List.append_assoc] using h12
  have h1112 := join0 h11 h12'
  have h := join0 (join0 (join0 (join0 (join0 h01 h23) h56) h78) h910) h1112
  simpa only [home,R,rep,List.append_assoc,show 180+30+(30*(n+1)+3+51)+(51*n+188)+(35+35*(n+2))+(39+134)+(134*(n+1)+51)=945+250*n by omega] using h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table home 1185 (fun n => 945+250*n) first (by intro n; omega) growth m hm
#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent50ZeroLF944
