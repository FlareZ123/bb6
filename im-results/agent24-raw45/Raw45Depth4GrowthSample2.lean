import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent24Raw45Depth4GrowthSample2
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- The depth-four Raw45 residual
    1RB1LB_1RC0LA_0RD0RE_1LD1RB_0LA---_------.
    E1, F0 and F1 remain arbitrary. -/
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true  => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true  => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true  => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true  => some (some ⟨true,true,1⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | _,_ => none

/-- E-state section with a fixed 00/11 left boundary and a growing
    alternating right word. -/
def rightWord (k : Nat) : List Bool :=
  rep [true,false] (2*k+4) ++ [true]

def phase (k : Nat) : Z0 :=
  ⟨4,[false,false]++[true,true],rightWord k⟩

private theorem ePair (L R : List Bool) :
    run0 table 4 ⟨4,[false,false]++L,[true,false]++R⟩ =
      some ⟨4,[false,false]++[true,true]++L,R⟩ := by rfl

private theorem eLast (L : List Bool) :
    run0 table 4 ⟨4,[false,false]++L,[true]⟩ =
      some ⟨4,[false,false]++[true,true]++L,[]⟩ := by rfl

private theorem setup (L : List Bool) :
    run0 table 6 ⟨4,[false,false]++L,[]⟩ =
      some ⟨3,[true,true]++L,[true,true]⟩ := by rfl

private theorem turn (L : List Bool) :
    run0 table 2 ⟨3,[true,true]++L,[true,true]⟩ =
      some ⟨0,[true,true]++L,[false,true]⟩ := by rfl

private theorem aPair (L R : List Bool) :
    run0 table 2 ⟨0,[true,true]++L,[false,true]++R⟩ =
      some ⟨0,L,[false,true]++[false,true]++R⟩ := by rfl

private theorem final (R : List Bool) :
    run0 table 3 ⟨0,[],[false,true,false]++R⟩ =
      some ⟨4,[false,false,true,true],R⟩ := by rfl

private theorem right_shape (n : Nat) :
    [true]++rep [false,true] (n+2) =
      rep [true,false] (n+2)++[true] := by
  simpa only [List.cons_append,List.nil_append] using
    (rotate true [false] (n+2))

/-- Blank-tape entrance to the first E-state section, after 66 steps. -/
theorem entry : run0 table 66 ⟨0,[],[]⟩ = some (phase 0) := by decide

/-- The epoch uses an E-right sweep, a six-step setup and D-turn,
    an A-left pair sweep, and a three-step return to E. -/
theorem growth (k : Nat) :
    run0 table (12*k+45) (phase k) = some (phase (k+1)) := by
  let n := 2*k+4
  have hs : run0 table (4*n) (phase k) =
      some ⟨4,[false,false]++rep [true,true] n++[true,true],[true]⟩ := by
    simpa [phase,rightWord,n,List.append_assoc] using
      sweepR table 4 [false,false] [] [true,false] [true,true] 4 ePair
        n [true,true] [true]
  have he : run0 table 4
      ⟨4,[false,false]++rep [true,true] n++[true,true],[true]⟩ =
      some ⟨4,[false,false]++rep [true,true] (n+2),[]⟩ := by
    have h := eLast (rep [true,true] n++[true,true])
    have hrep : rep [true,true] n++[true,true] =
        rep [true,true] (n+1) := by
      simpa only [rep,List.append_assoc] using
        rep_snoc [true,true] n
    have hleft : [false,false]++[true,true]++rep [true,true] (n+1) =
        [false,false]++rep [true,true] (n+2) := by
      simp only [rep,List.append_assoc]
    simpa only [List.append_assoc,hrep,hleft] using h
  have h1 := join0 hs he
  have h2 : run0 table 8
      ⟨4,[false,false]++rep [true,true] (n+2),[]⟩ =
      some ⟨0,rep [true,true] (n+3),[false,true]⟩ := by
    have hsetup := setup (rep [true,true] (n+2))
    have hturn := turn (rep [true,true] (n+2))
    have H := join0 hsetup hturn
    have hout : [true,true]++rep [true,true] (n+2) =
        rep [true,true] (n+3) := by
      rw [show n+3=(n+2)+1 by omega]
      rfl
    rw [hout] at H
    exact H
  have h3 : run0 table (2*(n+3))
      ⟨0,rep [true,true] (n+3),[false,true]⟩ =
      some ⟨0,[],[false,true]++rep [false,true] (n+3)⟩ := by
    simpa only [List.nil_append,List.append_nil] using
      sweepL table 0 [] [false,true] [true,true] [false,true] 2 aPair
        (n+3) [] []
  have h4 : run0 table 3
      ⟨0,[],[false,true]++rep [false,true] (n+3)⟩ =
      some (phase (k+1)) := by
    have hrep : rep [false,true] (n+3) =
        [false,true]++rep [false,true] (n+2) := by
      rw [show n+3=(n+2)+1 by omega]
      rfl
    have hf := final ([true]++rep [false,true] (n+2))
    have hout : (some (⟨4,[false,false,true,true],
        [true]++rep [false,true] (n+2)⟩ : Z0)) =
        some (⟨4,[false,false,true,true],
          rep [true,false] (n+2)++[true]⟩ : Z0) := by
      congr 1
      rw [right_shape n]
    have H := hf.trans hout
    rw [hrep]
    simpa [phase,rightWord,show 2*(k+1)+4=n+2 by omega,List.append_assoc] using H
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have ht : (4*n+4)+8+2*(n+3)+3=12*k+45 := by dsimp [n]; omega
  simpa only [ht] using H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 66 (fun k => 12*k+45) entry
    (fun k => by omega) growth m hm

theorem literal_cover (bound : Nat) : Cover (DecidedBelow bound) table :=
  Cover.leaf table (fun m hm => Or.inl (never m hm))

#print axioms entry
#print axioms growth
#print axioms never
#print axioms literal_cover
end BB6.Agent24Raw45Depth4GrowthSample2
