import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent24Raw45Depth4GrowthSample3
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- The depth-four Raw45 residual
    1RB1LB_1RC0LA_0RD1LE_1LD1RB_---1RD_------.
    E0, F0 and F1 remain arbitrary. -/
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true  => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true  => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true  => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true  => some (some ⟨true,true,1⟩)
  | 4,true  => some (some ⟨true,true,3⟩)
  | _,_ => none

/-- E-state section with a two-one left word and a growing
    right word 1(01)^(2k+5). -/
def rightWord (k : Nat) : List Bool :=
  [true] ++ rep [false,true] (2*k+5)

def phase (k : Nat) : Z0 := ⟨4,[true,true],rightWord k⟩

private theorem ePair (L R : List Bool) :
    run0 table 4 ⟨4,[true]++L,[true]++[false,true]++R⟩ =
      some ⟨4,[true]++[true,true]++L,[true]++R⟩ := by rfl

private theorem setup (L : List Bool) :
    run0 table 4 ⟨4,[true]++L,[true]⟩ =
      some ⟨3,[false,false]++[true,true,true]++L,[]⟩ := by rfl

private theorem dPrelude (L : List Bool) :
    run0 table 2 ⟨3,[false,false]++[true,true,true]++L,[]⟩ =
      some ⟨3,[true,true,true]++L,[true,true]⟩ := by rfl

private theorem turn (L : List Bool) :
    run0 table 2 ⟨3,[true,true,true]++L,[true,true]⟩ =
      some ⟨0,[true,true,true]++L,[false,true]⟩ := by rfl

private theorem aPair (L R : List Bool) :
    run0 table 2 ⟨0,[true,true]++L,[false,true]++R⟩ =
      some ⟨0,L,[false,true]++[false,true]++R⟩ := by rfl

private theorem final (R : List Bool) :
    run0 table 3 ⟨0,[],[false,true]++R⟩ =
      some ⟨4,[true,true],[true]++R⟩ := by rfl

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

/-- Blank-tape entrance to the first E-state section, after 66 steps. -/
theorem entry : run0 table 66 ⟨0,[],[]⟩ = some (phase 0) := by decide

/-- Each epoch sweeps the alternating right word, turns through D,
    sweeps left through one-pairs, and returns to the next E section. -/
theorem growth (k : Nat) :
    run0 table (12*k+45) (phase k) = some (phase (k+1)) := by
  let n := 2*k+5
  have hs : run0 table (4*n) (phase k) =
      some ⟨4,[true]++(rep [true,true] n++[true]),[true]⟩ := by
    simpa [phase,rightWord,n,List.append_assoc] using
      (sweepR table 4 [true] [true] [false,true] [true,true] 4 ePair
        n [true] [])
  have h2 : run0 table 8
      ⟨4,[true]++(rep [true,true] n++[true]),[true]⟩ =
      some ⟨0,rep [true,true] (n+2),[false,true]⟩ := by
    let L : List Bool := rep [true,true] n++[true]
    have hsetup := setup L
    have hpre := dPrelude L
    have hturn := turn L
    have H := join0 (join0 hsetup hpre) hturn
    have hout : [true,true,true]++L = rep [true,true] (n+2) := by
      have hc := commute_one n
      dsimp [L]
      calc
        [true,true,true]++(rep [true,true] n++[true]) =
            [true,true,true]++([true]++rep [true,true] n) := by rw [hc]
        _ = rep [true,true] (n+2) := by rfl
    rw [hout] at H
    simpa only [List.append_assoc] using H
  have h3 : run0 table (2*(n+2))
      ⟨0,rep [true,true] (n+2),[false,true]⟩ =
      some ⟨0,[],[false,true]++rep [false,true] (n+2)⟩ := by
    simpa only [List.nil_append,List.append_nil] using
      sweepL table 0 [] [false,true] [true,true] [false,true] 2 aPair
        (n+2) [] []
  have h4 : run0 table 3
      ⟨0,[],[false,true]++rep [false,true] (n+2)⟩ =
      some (phase (k+1)) := by
    simpa [phase,rightWord,show 2*(k+1)+5=n+2 by omega] using
      final (rep [false,true] (n+2))
  have H := join0 (join0 (join0 hs h2) h3) h4
  have ht : 4*n+8+2*(n+2)+3=12*k+45 := by dsimp [n]; omega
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
end BB6.Agent24Raw45Depth4GrowthSample3
