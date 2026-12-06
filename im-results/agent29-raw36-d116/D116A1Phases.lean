import D116A1RunTokens
set_option maxHeartbeats 0
namespace BB6.Agent7D116A1Phases
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7D116A1RunTokens

def Pos (L : List Nat) : Prop := ∀ n ∈ L, 0 < n
theorem posNil : Pos [] := by simp [Pos]
theorem posCons {n : Nat} {L : List Nat} (hn : 0<n) (h : Pos L) : Pos (n::L) := by
  intro j hj
  simp only [List.mem_cons] at hj
  rcases hj with rfl | hj
  · exact hn
  · exact h j hj
theorem posTail {n : Nat} {L : List Nat} (h : Pos (n::L)) : Pos L :=
  fun j hj => h j (List.mem_cons.mpr (Or.inr hj))
theorem posBump (L : List Nat) (h : Pos L) : Pos (bump L) := by
  cases L with
  | nil => exact posCons (by omega) (posCons (by omega) posNil)
  | cons n L => exact posCons (by omega) (posCons (by omega) (posTail h))
theorem rgCons (n : Nat) (G : List Nat) (hn : 0<n) : RightGood (n::G) := by
  simp [RightGood]
  omega

/-- Sufficient language of a complete A-phase.
The inductive clauses mirror the right-stack parser; they do not depend on left-stack data. -/
inductive AOK : List Nat → Prop
  | nil : AOK []
  | two (G) : AOK (2::G)
  | large (k G) : AOK ((k+4)::G)
  | oneEnd : AOK [1]
  | oneZeroEnd : AOK [1,0]
  | oneZero (k G) : AOK (1::0::k::G)
  | three (G) (hg : RightGood G) (h : AOK G) : AOK (3::G)
  | oneOne (G) (hg : RightGood G) (h : AOK G) : AOK (1::1::G)
  | oneThree (G) (hg : RightGood G) (h : AOK G) : AOK (1::3::G)
  | oneTwo (G) (h : AOK (1::G)) : AOK (1::2::G)
  | oneLarge (k G) (h : AOK ((k+3)::G)) : AOK (1::(k+4)::G)

theorem aSweep {G : List Nat} (h : AOK G) (L : List Nat) (hp : Pos L) :
    ∃ L' G', Pos L' ∧ RightGood G' ∧ Reach (AC L G) (EC L' G') := by
  induction h generalizing L with
  | nil => exact ⟨L,[1],hp,rgCons 1 [] (by decide),acend L⟩
  | two G => exact ⟨L,1::0::G,hp,rgCons 1 _ (by decide),ac2 L G⟩
  | large k G => exact ⟨L,1::(k+2)::G,hp,rgCons 1 _ (by decide),aclarge k L G⟩
  | oneEnd =>
    exact ⟨bump L,[1],posBump L hp,rgCons 1 [] (by decide),reach_join (ac1end L) (acend (bump L))⟩
  | oneZeroEnd => exact ⟨L,[],hp,by simp [RightGood],ac10end L⟩
  | oneZero k G => exact ⟨L,(k+3)::G,hp,rgCons _ _ (by omega),ac10 k L G⟩
  | three G hg h ih =>
    obtain ⟨L',G',hl,hg',hr⟩ := ih (3::L) (posCons (by decide) hp)
    exact ⟨L',G',hl,hg',reach_join (ac3 L G hg) hr⟩
  | oneOne G hg h ih =>
    obtain ⟨L',G',hl,hg',hr⟩ := ih (3::L) (posCons (by decide) hp)
    exact ⟨L',G',hl,hg',reach_join (ac11 L G hg) hr⟩
  | oneThree G hg h ih =>
    obtain ⟨L',G',hl,hg',hr⟩ := ih (1::3::L) (posCons (by decide) (posCons (by decide) hp))
    exact ⟨L',G',hl,hg',reach_join (ac13 L G hg) hr⟩
  | oneTwo G h ih =>
    obtain ⟨L',G',hl,hg',hr⟩ := ih (bump L) (posBump L hp)
    exact ⟨L',G',hl,hg',reach_join (ac12 L G) hr⟩
  | oneLarge k G h ih =>
    obtain ⟨L',G',hl,hg',hr⟩ := ih (bump L) (posBump L hp)
    exact ⟨L',G',hl,hg',reach_join (ac1large k L G) hr⟩

theorem eSweep (L G : List Nat) (hp : Pos L) (hg : RightGood G) :
    ∃ L' G', Pos L' ∧ RightGood G' ∧ Reach (EC L G) (AC L' G') := by
  induction L generalizing G with
  | nil => exact ⟨[1],G,posCons (by decide) posNil,hg,ecEnd G⟩
  | cons n L ih =>
    have hn : 0<n := hp n (by simp)
    have ht := posTail hp
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        obtain ⟨L',G',hl,hg',hr⟩ := ih (1::G) ht (rgCons 1 G (by decide))
        exact ⟨L',G',hl,hg',reach_join (ec1 L G hg) hr⟩
      | succ n =>
        cases n with
        | zero => exact ⟨bump L,G,posBump L ht,hg,ec2 L G⟩
        | succ k =>
          obtain ⟨L',G',hl,hg',hr⟩ := ih ((k+3)::G) ht (rgCons _ _ (by omega))
          exact ⟨L',G',hl,hg',reach_join (ecLarge k L G hg) hr⟩

theorem phaseRound {G : List Nat} (h : AOK G) (L : List Nat) (hp : Pos L) :
    ∃ L' G', Pos L' ∧ RightGood G' ∧ Reach (AC L G) (AC L' G') := by
  obtain ⟨l,g,hl,hg,hr⟩ := aSweep h L hp
  obtain ⟨l',g',hl',hg',hr'⟩ := eSweep l g hl hg
  exact ⟨l',g',hl',hg',reach_join hr hr'⟩

#print axioms aSweep
#print axioms eSweep
#print axioms phaseRound
end BB6.Agent7D116A1Phases
