import E4B2Index8Clock

namespace BB6.Agent48E4B2Index8
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem fillExact (marked : Bool) (d j : Nat) (bs : List Bool) (t : Nat)
    (hm : marked=true → bs≠[]) (hd : value bs+d+1=2^bs.length)
    (hc : t+charge marked (List.replicate bs.length true) =
      2*d*d+(20+2*flag marked)*d+4*d*j+charge marked bs) :
    run0 table t (conf marked j bs)=some (conf marked (j+d) (List.replicate bs.length true)) := by
  obtain ⟨s,hs,h⟩ := fill marked d j bs hm hd
  have he : s=t := by omega
  rwa [he] at hs

def bs0 : List Bool := [false,true,false]
def bs1 : List Bool := List.replicate 4 true ++ List.replicate 3 false
def bs2 : List Bool := true :: (List.replicate 57 false ++ true :: List.replicate 6 false)
def longD : Nat := 36605257771267391486
def longM : Nat := 18302628885633695742
def longCost : Nat := 2679889793001863514917082649290522754272
def firstHole : Nat := 2679889793001863515356345742545731482773
def finalC : Z0 :=
  ⟨4,[true]++(U++(rep ZB 64++S)),
    [false,true,false,true,true,false]++(rep UR (longM+1)++tailR)⟩

theorem rootSeed : run0 table 96 ⟨0,[],[]⟩ = some (conf false 1 bs0) := by exact seed

theorem rootFill0 : run0 table 146 (conf false 1 bs0) = some (a 6 (rep U 3++S)) := by
  exact fillExact false 5 1 bs0 146 (by simp) (by decide +kernel) (by decide +kernel)

theorem rootOverflow0 : run0 table 111 (a 6 (rep U 3++S)) = some (conf false 1 bs1) := by
  exact evenOverflow 3 3

theorem rootFill1 : run0 table 27740 (conf false 1 bs1) = some (a 113 (rep U 7++S)) := by
  exact fillExact false 112 1 bs1 27740 (by simp) (by decide +kernel) (by decide +kernel)

theorem rootOverflow1 : run0 table 1016 (a 113 (rep U 7++S)) =
    some (special (rep U 57++(rep ZB 7++S))) := by
  exact oddOverflow 56 7

theorem rootMarkedInit : run0 table 715 (special (rep U 57++(rep ZB 7++S))) =
    some (conf true 1 bs2) := by
  exact specialInit 57 (rep ZB 6++S)

theorem rootLongFill : run0 table longCost (conf true 1 bs2) =
    some (a (2*(longM+1)+1) (U++(P++(rep U 64++S)))) := by
  have h := fillExact true longD 1 bs2 longCost
    (by intro _; decide +kernel) (by decide +kernel) (by decide +kernel)
  have he : 1+longD=2*(longM+1)+1 := by decide +kernel
  rw [he] at h
  have hword : conf true (2*(longM+1)+1) (List.replicate bs2.length true) =
      a (2*(longM+1)+1) (U++(P++(rep U 64++S))) := by
    have hl : bs2.length=65 := by decide +kernel
    rw [hl]
    change a _ (U++(P++enc (List.replicate 64 true))) = _
    have hh := encRep true 64 []
    simp only [List.append_nil,ite_true,enc] at hh
    rw [hh]
  rwa [hword] at h

theorem rootLongOverflow : run0 table (76+16*longM+12*64)
    (a (2*(longM+1)+1) (U++(P++(rep U 64++S)))) =
    some (special (rep U (longM+1)++(N++(U++(rep ZB 64++S))))) :=
  markedOddOverflow longM 64

theorem rootEnd : run0 table (17+8*(longM+1))
    (special (rep U (longM+1)++(N++(U++(rep ZB 64++S))))) =
    some finalC :=
  terminalMarker (longM+1) (U++(rep ZB 64++S))

theorem root : run0 table firstHole ⟨0,[],[]⟩=some finalC := by
  have h := join0 (join0 (join0 (join0 (join0 (join0 (join0 rootSeed rootFill0)
    rootOverflow0) rootFill1) rootOverflow1) rootMarkedInit) rootLongFill) rootLongOverflow
  have hh := join0 h rootEnd
  rw [show 96+146+111+27740+1016+715+longCost+(76+16*longM+12*64)+(17+8*(longM+1))=firstHole by decide +kernel] at hh
  exact hh

/-- All completions share the entire live prefix and read E1 at its end. -/
theorem rootRead (m : Machine) (hm : compatible table m) :
    ∃ c : Config, run m firstHole blank=some c ∧ readSlot c=(4,true) := by
  have hz := run_project table firstHole start
  change (zrun table firstHole start).map project = run0 table firstHole ⟨0,[],[]⟩ at hz
  rw [root] at hz
  cases h : zrun table firstHole start with
  | none => simp [h] at hz
  | some z =>
    have hp : project z=finalC := by simpa [h] using hz
    refine ⟨embed z,?_,?_⟩
    · have hrun := zrun_sound table m hm firstHole start z h
      rw [start_embed] at hrun
      exact hrun
    · rw [read_embed]
      change ((project z).q,(project z).l.headD false)=(4,true)
      rw [hp]
      rfl

theorem haltAt (m : Machine) (hm : compatible table m) (hh : m (4,true)=none) :
    run m firstHole blank ≠ none ∧ run m (firstHole+1) blank=none := by
  obtain ⟨c,hc,hr⟩ := rootRead m hm
  constructor
  · rw [hc]
    simp
  · rw [run_append,hc]
    change rawStep m c=none
    rw [rawStep,hr,hh]
    rfl

#print axioms root
#print axioms rootRead
#print axioms haltAt
end BB6.Agent48E4B2Index8
