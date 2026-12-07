import Box27D03V06FourResidue
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D03V06Clock
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent49.Box27D03V06FourResidue

def clockB : Nat → Nat
  | 0 => 0
  | j+1 => 3*clockB j+16*j+22

theorem clockB_closed (j : Nat) : clockB j+8*j+15=15*3^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [clockB,Nat.pow_succ]
    omega

def R1Clock (j : Nat) : Prop :=
  ∀ (m : Nat) (L R : List Bool), run0 table (clockB j+4*j+5) ⟨0,false::L,W (4*j+1) (m+1) R⟩ =
      some ⟨3,L,W (4*j+1) (m+2) R⟩
def R2Clock (j : Nat) : Prop :=
  ∀ (m : Nat) (L R : List Bool), run0 table (clockB j+4*j+6) ⟨0,false::L,W (4*j+2) (m+1) R⟩ =
      some ⟨0,true::L,W (4*j+1) (m+2) R⟩
def BlocksClock (j : Nat) : Prop :=
  ∀ (m : Nat) (L R : List Bool), run0 table (clockB j) ⟨0,rep Z (4*j)++L,W 1 (m+1) R⟩ =
      some ⟨0,L,W (4*j+1) (m+1) R⟩

theorem r1Zero : R1Clock 0 := by
  intro m L R
  have H1 := init 0 (m+1) L R
  have H2 : run0 table 1 ⟨3,true::L,false::true::(rep U (m+1)++R)⟩ =
      some ⟨3,L,W 1 (m+2) R⟩ := by rfl
  exact join0 H1 H2

theorem r2OfBlocks (j : Nat) (hb : BlocksClock j) : R2Clock j := by
  intro m L R
  have H1 := init (4*j+1) (m+1) L R
  have H2 : run0 table 1 ⟨3,rep Z (4*j+1)++true::L,false::true::(rep U (m+1)++R)⟩ =
      some ⟨0,rep Z (4*j)++true::L,W 1 (m+2) R⟩ := by rfl
  have H3 := hb (m+1) (true::L) R
  have ht : clockB j+4*j+6 = 1+(4*j+1)+3+1+clockB j := by omega
  rw [ht]
  exact join0 (join0 H1 H2) H3

-- A four-zero block uses the odd and even return at the same smaller
-- index, then the second sweep. This is the induction-enabling rule.
theorem block (j : Nat) (h1 : R1Clock j) (h2 : R2Clock j) (m : Nat) (L R : List Bool) :
    run0 table ((clockB j+4*j+5)+1+(clockB j+4*j+6)+(1+4*j+4+(4*j+4)+1)) ⟨0,false::false::false::false::L,W (4*j+1) (m+1) R⟩ =
      some ⟨0,L,W (4*j+5) (m+1) R⟩ := by
  have H1 := h1 m (false::false::false::L) R
  have H2 : run0 table 1 ⟨3,false::false::false::L,W (4*j+1) (m+2) R⟩ =
      some ⟨0,false::false::L,W (4*j+2) (m+2) R⟩ := by rfl
  have H3 := h2 (m+1) (false::L) R
  have H4 := second (4*j) (m+1) false L R
  exact join0 (join0 (join0 H1 H2) H3) H4

theorem blocksSucc (j : Nat) (hb : BlocksClock j) (h1 : R1Clock j) (h2 : R2Clock j) :
    BlocksClock (j+1) := by
  intro m L R
  have H1 := hb m (false::false::false::false::L) R
  have H2 := block j h1 h2 m L R
  have he : 4*(j+1)=4*j+4 := by omega
  have he' : 4*(j+1)+1=4*j+5 := by omega
  rw [he',he,rep_add]
  have hc : clockB (j+1) = clockB j + ((clockB j+4*j+5)+1+(clockB j+4*j+6)+(1+4*j+4+(4*j+4)+1)) := by
    rw [clockB]; omega
  rw [hc]
  simpa only [Z,rep,List.cons_append,List.nil_append,List.append_assoc] using join0 H1 H2

theorem r1Succ (j : Nat) (hb : BlocksClock j) (h1 : R1Clock j) (h2 : R2Clock j) : R1Clock (j+1) := by
  intro m L R
  have H1 := init (4*j+4) (m+1) L R
  have H2 : run0 table 1 ⟨3,rep Z (4*j+4)++true::L,false::true::(rep U (m+1)++R)⟩ =
      some ⟨0,rep Z (4*j+3)++true::L,W 1 (m+2) R⟩ := by rfl
  have H3 := hb (m+1) (false::false::false::true::L) R
  have H3' : run0 table (clockB j) ⟨0,rep Z (4*j+3)++true::L,W 1 (m+2) R⟩ =
      some ⟨0,false::false::false::true::L,W (4*j+1) (m+2) R⟩ := by
    rw [rep_add]
    simpa only [Z,rep,List.cons_append,List.nil_append,List.append_assoc] using H3
  have H4 := h1 (m+1) (false::false::true::L) R
  have H5 : run0 table 1 ⟨3,false::false::true::L,W (4*j+1) (m+3) R⟩ =
      some ⟨0,false::true::L,W (4*j+2) (m+3) R⟩ := by rfl
  have H6 := h2 (m+2) (true::L) R
  have H7 := second (4*j) (m+2) true L R
  have J := join0 (join0 (join0 (join0 (join0 (join0 H1 H2) H3') H4) H5) H6) H7
  have hc : clockB (j+1)+4*(j+1)+5 = 1+(4*j+4)+3+1+clockB j+(clockB j+4*j+5)+1+(clockB j+4*j+6)+(1+4*j+4+(4*j+4)+1) := by
    rw [clockB]; omega
  rw [hc]
  simpa [show 4*(j+1)+1=4*j+5 by omega, show 4*j+4+1=4*j+5 by omega] using J

theorem allRules (j : Nat) : BlocksClock j ∧ R1Clock j ∧ R2Clock j := by
  induction j with
  | zero =>
    have hb : BlocksClock 0 := by intro m L R; exact rfl
    exact ⟨hb,r1Zero,r2OfBlocks 0 hb⟩
  | succ j ih =>
    obtain ⟨hb,h1,h2⟩ := ih
    have hn := blocksSucc j hb h1 h2
    exact ⟨hn,r1Succ j hb h1 h2,r2OfBlocks (j+1) hn⟩

theorem nextClock (j : Nat) :
    run0 table (30*3^j-8) (front j) = some (front (j+1)) := by
  obtain ⟨_,h1,h2⟩ := allRules j
  have H1 := h1 0 [] []
  have H1' : run0 table (clockB j+4*j+5) (front j) = some ⟨3,[],W (4*j+1) 2 []⟩ := by
    exact H1
  have H2 : run0 table 1 ⟨3,[],W (4*j+1) 2 []⟩ =
      some ⟨0,[],W (4*j+2) 2 []⟩ := by rfl
  have H3 := h2 1 [] []
  have H3' : run0 table (clockB j+4*j+6) ⟨0,[],W (4*j+2) 2 []⟩ =
      some ⟨0,[true],W (4*j+1) 3 []⟩ := by exact H3
  have H4 := secondCore (4*j) 1 [] []
  have H5 : run0 table 1 ⟨3,[],W (4*j+4) 1 []⟩ =
      some ⟨0,[],W (4*j+5) 1 []⟩ := by rfl
  have hc := clockB_closed j
  have ht : 30*3^j-8 = (clockB j+4*j+5)+1+(clockB j+4*j+6)+(1+4*j+4+(4*j+4))+1 := by omega
  rw [ht]
  simpa only [front,show 4*(j+1)+1=4*j+5 by omega] using
    join0 (join0 (join0 (join0 H1' H2) H3') H4) H5

theorem frontTime (j : Nat) :
    run0 table (15*3^j-8*j-11) ⟨0,[],[]⟩ = some (front j) := by
  induction j with
  | zero => exact entry
  | succ j ih =>
    have hc := clockB_closed j
    have hc' := clockB_closed (j+1)
    have ht : 15*3^(j+1)-8*(j+1)-11 =
        (15*3^j-8*j-11)+(30*3^j-8) := by
      rw [Nat.pow_succ]
      omega
    rw [ht]
    exact join0 ih (nextClock j)

#print axioms clockB_closed
#print axioms allRules
#print axioms nextClock
#print axioms frontTime
end BB6.Agent49.Box27D03V06Clock
