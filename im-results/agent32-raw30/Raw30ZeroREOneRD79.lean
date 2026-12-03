import Raw30ZeroREOneRD79Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent32Raw30ZeroREOneRD79
open BB6Coverage BB6Coverage.Agent31Pump

/-- Consume the transient leading b left by an even Q-return.
    The following zero is either the distinguished marker or the first a. -/
theorem afterB (n : Nat) (L V : List Bool) (hL : Stack L) (hV : Pure V) :
    ∃ L' W, Stack L' ∧ Right W ∧ Live (A L (b++AA n++false::V)) (A L' W) := by
  cases n with
  | zero =>
    exact ⟨Pe 0 L,V,Stack.even 0 L hL,Right.pure V hV,⟨4,by omega,rfl⟩⟩
  | succ n =>
    exact ⟨Po 0 L,AA n++false::V,Stack.odd 0 L hL,
      Right.mark n V hV,⟨11,by omega,rfl⟩⟩

theorem pureMore (n : Nat) (L V : List Bool) (hL : Stack L) (hV : Pure V) :
    ∃ L' W, Stack L' ∧ Right W ∧ Live (A L (AA n++b++a++V)) (A L' W) := by
  cases n with
  | zero =>
    exact ⟨Po 0 L,V,Stack.odd 0 L hL,Right.pure V hV,⟨11,by omega,rfl⟩⟩
  | succ n =>
    have h : Live (A L (AA (n+1)++b++a++V)) (A (Qe n L) (true::V)) :=
      ⟨3+2*(n+1)+1,by omega,rightExit2 (n+1) L V⟩
    have g := qEvenReturn n L V hL
    obtain ⟨L',W,hL',hW,k⟩ := afterB n (inc3 L) V (stackInc3 L hL) hV
    exact ⟨L',W,hL',hW,compose (compose h g) k⟩

theorem pureEnd (n : Nat) (L : List Bool) (d : Bool) (hL : Stack L) :
    ∃ L' W, Stack L' ∧ Right W ∧ Live (A L (AA n++pad d)) (A L' W) := by
  cases n with
  | zero =>
    obtain ⟨L',W,hL',hW,g⟩ := blankGrow L (pad d) hL (by cases d <;> simp [pad])
    exact ⟨L',W,hL',Right.pure W hW,g⟩
  | succ n =>
    have g := end2 n L (pad d) hL (by cases d <;> rfl) (by cases d <;> rfl)
    have hdrop : (pad d).drop 2 = [] := by cases d <;> rfl
    rw [hdrop] at g
    exact ⟨inc3 L,AA n++[false],stackInc3 L hL,
      Right.pure _ (Pure.last n true),g⟩

theorem markPos (n : Nat) (L V : List Bool) (hL : Stack L) (hV : Pure V) :
    ∃ L' W, Stack L' ∧ Right W ∧ Live (A L (AA (n+1)++false::V)) (A L' W) := by
  have g := end2 n L (false::V) hL rfl (pureHead V hV)
  exact ⟨inc3 L,AA n++false::V.tail,stackInc3 L hL,
    Right.pure _ (purePrefix n _ (pureRestore V hV)),by cases V <;> exact g⟩

theorem markZero (L V : List Bool) (hL : Stack L) (hV : Pure V) :
    ∃ L' W, Stack L' ∧ Right W ∧ Live (A L (false::V)) (A L' W) := by
  cases hV with
  | last n d =>
    cases n with
    | zero =>
      obtain ⟨L',W,hL',hW,g⟩ := blankGrow L (false::pad d) hL (by cases d <;> simp [pad])
      exact ⟨L',W,hL',Right.pure W hW,g⟩
    | succ n =>
      cases n with
      | zero =>
        exact ⟨inc3 L,a,stackInc3 L hL,Right.pure a (Pure.last 1 false),end3zero L hL d⟩
      | succ n =>
        obtain ⟨L',W,hL',hW,k⟩ := afterB n (inc3 L) [] (stackInc3 L hL) (Pure.last 0 false)
        exact ⟨L',W,hL',hW,compose (end3succ n L hL d) k⟩
  | more n V hV =>
    have h : Live (A L (false::(AA n++b++a++V))) (A (Qo n L) (true::V)) :=
      ⟨4+2*n+1,by omega,rightExit3 n L V⟩
    exact ⟨inc3 L,AA (n+1)++false::V,stackInc3 L hL,Right.mark (n+1) V hV,
      compose h (qOddReturn n L V hL)⟩

theorem grow (L W : List Bool) (hL : Stack L) (hW : Right W) :
    ∃ L' W', Stack L' ∧ Right W' ∧ Live (A L W) (A L' W') := by
  cases hW with
  | pure W h =>
    cases h with
    | last n d => exact pureEnd n L d hL
    | more n V hV => exact pureMore n L V hL hV
  | mark n V hV =>
    cases n with
    | zero => exact markZero L V hL hV
    | succ n => exact markPos n L V hL hV

theorem seed : run0 table 44 ⟨0,[],[]⟩ = some (A (Po 0 []) (AA 1++pad true)) := rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t L W, k ≤ t ∧ Stack L ∧ Right W ∧
      run0 table t ⟨0,[],[]⟩ = some (A L W) := by
    intro k
    induction k with
    | zero =>
      exact ⟨44,Po 0 [],AA 1++pad true,by omega,Stack.odd 0 [] Stack.nil,
        Right.pure _ (Pure.last 1 true),seed⟩
    | succ k ih =>
      obtain ⟨t,L,W,ht,hL,hW,hr⟩ := ih
      obtain ⟨L',W',hL',hW',s,hs,g⟩ := grow L W hL hW
      exact ⟨t+s,L',W',by omega,hL',hW',join0 hr g⟩
  intro n
  obtain ⟨t,L,W,ht,_,_,hr⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project = some (A L W) :=
    (run_project table t start).trans hr
  cases h : Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := Agent50Zipper.zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms grow
#print axioms never
end BB6.Agent32Raw30ZeroREOneRD79
