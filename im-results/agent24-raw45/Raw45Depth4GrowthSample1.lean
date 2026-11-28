import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent24Raw45Depth4GrowthSample1
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- The depth-four Raw45 residual
    1RB1LB_1RC0LA_0RD0LE_1LD1RB_---1RA_------.
    E0, F0 and F1 remain arbitrary. -/
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true  => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true  => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true  => some (some ⟨false,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true  => some (some ⟨true,true,1⟩)
  | 4,true  => some (some ⟨true,true,0⟩)
  | _,_ => none

/-- E-state section: two fixed zeros, an alternating right word,
    and a growing even-length block to the left. -/
def rightWord (k : Nat) : List Bool :=
  [false,false] ++ rep [true,false] (2*k+4) ++ [true]

def phase (k : Nat) : Z0 := ⟨4,[true]++[true],rightWord k⟩

private theorem ePair (L R : List Bool) :
    run0 table 4 ⟨4,[true]++L,[false,false]++[true,false]++R⟩ =
      some ⟨4,[true]++[true,true]++L,[false,false]++R⟩ := by rfl

private theorem eLast (L : List Bool) :
    run0 table 4 ⟨4,[true]++L,[false,false]++[true]⟩ =
      some ⟨4,[true]++[true,true]++L,[false]⟩ := by rfl

private theorem setup (L : List Bool) :
    run0 table 4 ⟨4,[true]++L,[false]⟩ =
      some ⟨3,[false,false]++[true,true,true]++L,[]⟩ := by rfl

private theorem turn (L : List Bool) :
    run0 table 4 ⟨3,[false,false]++[true,true,true]++L,[]⟩ =
      some ⟨0,[true,true,true]++L,[false,true]⟩ := by rfl

private theorem aPair (L R : List Bool) :
    run0 table 2 ⟨0,[true,true]++L,[false,true]++R⟩ =
      some ⟨0,L,[false,true]++[false,true]++R⟩ := by rfl

private theorem final (R : List Bool) :
    run0 table 3 ⟨0,[],[false,true]++R⟩ =
      some ⟨4,[true,true],[false]++R⟩ := by rfl

private theorem commute_one (n : Nat) :
    rep [true,true] n ++ [true] = [true] ++ rep [true,true] n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      rep [true,true] (n+1) ++ [true] =
        [true,true] ++ (rep [true,true] n ++ [true]) := by rfl
      _ = [true,true] ++ ([true] ++ rep [true,true] n) := by rw [ih]
      _ = [true] ++ rep [true,true] (n+1) := by rfl

private theorem sweep_end_left (n : Nat) :
    [true] ++ ([true,true] ++ (rep [true,true] n ++ [true])) =
      rep [true,true] (n+2) := by
  have hc := commute_one n
  calc
    [true] ++ ([true,true] ++ (rep [true,true] n ++ [true])) =
        [true,true,true] ++ (rep [true,true] n ++ [true]) := by
          simp only [List.append_assoc,List.cons_append,List.nil_append]
    _ = [true,true,true] ++ ([true] ++ rep [true,true] n) := by rw [hc]
    _ = rep [true,true] (n+2) := by rfl

private theorem right_shape (n : Nat) :
    [false]++rep [false,true] (n+3) =
      [false,false]++rep [true,false] (n+2)++[true] := by
  have hrep : rep [false,true] (n+3) =
      [false,true] ++ rep [false,true] (n+2) := by
    rw [show n+3=(n+2)+1 by omega]
    rfl
  have hrot : [true] ++ rep [false,true] (n+2) =
      rep [true,false] (n+2) ++ [true] := by
    simpa only [List.cons_append,List.nil_append] using
      (rotate true [false] (n+2))
  calc
    [false]++rep [false,true] (n+3) =
        [false,false]++([true]++rep [false,true] (n+2)) := by
          rw [hrep]
          simp only [List.append_assoc,List.cons_append,List.nil_append]
    _ = [false,false]++(rep [true,false] (n+2)++[true]) := by
          rw [hrot]
    _ = [false,false]++rep [true,false] (n+2)++[true] := by
          simp only [List.append_assoc]

/-- Blank-tape entrance to the first E-state section, after 66 steps. -/
theorem entry : run0 table 66 ⟨0,[],[]⟩ = some (phase 0) := by decide

/-- Each epoch consists of an E-right alternating sweep, a D-turn,
    an A-left pair sweep, and a final E-section reset.  The parameter
    increases by one (two alternating pairs) in 12*k+45 steps. -/
theorem growth (k : Nat) :
    run0 table (12*k+45) (phase k) = some (phase (k+1)) := by
  let n := 2*k+4
  have hs : run0 table (4*n) (phase k) =
      some ⟨4,[true]++rep [true,true] n++[true],[false,false]++[true]⟩ := by
    simpa only [phase,rightWord,List.append_assoc] using
      sweepR table 4 [true] [false,false] [true,false] [true,true] 4 ePair
        n [true] [true]
  have he : run0 table 4
      ⟨4,[true]++rep [true,true] n++[true],[false,false]++[true]⟩ =
      some ⟨4,rep [true,true] (n+2),[false]⟩ := by
    have h := eLast (rep [true,true] n++[true])
    simpa only [List.append_assoc,sweep_end_left] using h
  have h1 := join0 hs he
  have h2 : run0 table 8
      ⟨4,rep [true,true] (n+2),[false]⟩ =
      some ⟨0,rep [true,true] (n+3),[false,true]⟩ := by
    let L : List Bool := [true]++rep [true,true] (n+1)
    have hsetup := setup L
    have hturn := turn L
    have H := join0 hsetup hturn
    have hin : rep [true,true] (n+2) = [true]++L := by
      rw [show n+2=(n+1)+1 by omega]
      rfl
    have hout : [true,true,true]++L = rep [true,true] (n+3) := by
      simp [L,rep,List.append_assoc]
    rw [← hin] at H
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
    have hf := final (rep [false,true] (n+3))
    rw [right_shape n] at hf
    simpa [phase,rightWord,show 2*(k+1)+4=n+2 by omega] using hf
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
end BB6.Agent24Raw45Depth4GrowthSample1
