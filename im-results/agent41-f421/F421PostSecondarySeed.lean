import F421PostSecondary

namespace F421PostSecondarySeed
open F421SecondaryLifetimes F421CreditLedger F421PendingData
open F421TertiaryGuard BB6Coverage.Agent41F421.EpochWords

theorem tagIterPositive (k : Nat) (ts : List Tag) (hp : Positive (ts.map Prod.fst)) :
    Positive ((tagIter k ts).map Prod.fst) := by
  induction k generalizing ts with
  | zero => exact hp
  | succ k ih =>
    apply ih
    rw [tagNextP]
    exact advancePositive _ hp

theorem physicalGood (B k : Nat) (cs : List PC) (ls : List Nat)
    (hB : 2≤B) (hp : Positive ls) (he : pProjection cs=physicalP B ls) :
    sPGood k B cs := by
  induction cs generalizing B ls with
  | nil => trivial
  | cons c cs ih =>
    cases ls with
    | nil => simp [pProjection,physicalP] at he
    | cons l ls =>
      simp only [pProjection,List.map_cons,physicalP,List.cons.injEq] at he
      refine ⟨Or.inr ⟨hB,l,hp l (by simp),by rw [he.1]; ac_rfl⟩,?_⟩
      exact ih (2*B) ls (by omega) (fun l hl => hp l (by simp [hl])) he.2

abbrev cells : List PC := ⟨2818045,131073⟩::⟨6946811,2883586⟩::F421PhysicalSource.decode 4 0 factoredEndpoint
abbrev a : Nat := 2*2^8217-1
abbrev b : Nat := 3*2^8217-1

theorem endpointGuard (n a b x y : Nat) (cs : List PC) (xs : List TC)
    (hp : sPrimary n a b cs) (hx : n+3≤x) (hy : n+2≤y) (hc : counter xs=n) (hg : stailGood xs) :
    sPrimary 0 (sIter n (a,b,cs)).1 (sIter n (a,b,cs)).2.1 (sIter n (a,b,cs)).2.2 := by
  have hh := secondaryEpochExact n a b x y cs xs [] hp hx hy hc hg
  rcases he : sIter n (a,b,cs) with ⟨a',b',ds⟩
  rw [he] at hh
  exact hh.1

/-- All head P runs remain exact multiples of their positional budget;
    the two protected far cells can pay for one further A drain. -/
theorem seedGuard : sPrimary 1 a b cells := by
  have hh := endpointGuard 32750 2047 3071 1703916 262124 firstPrimary firstTail
    firstPrimaryGood (by decide) (by decide) (by decide) (by simp [stailGood,firstTail,counter,bit])
  rw [source_endpoint] at hh
  have hg : sPrimary 0 a b cells := hh
  obtain ⟨a',b',ds,hs,hp,hq,ha,hb⟩ := firstCreditEndpoint
  rw [source_endpoint] at hs
  have hs' := congrArg (fun x : Nat × Nat × List PC => x.2.2.drop 2) hs
  have he : F421PhysicalSource.decode 4 0 factoredEndpoint=ds := hs'
  have hpos := tagIterPositive 32750 firstTags (by simp [Positive,firstTags])
  have hhead : sPGood 1 4 (F421PhysicalSource.decode 4 0 factoredEndpoint) := by
    rw [he]; exact physicalGood 4 1 ds _ (by decide) hpos hp
  exact ⟨hg.1,hg.2.1,⟨Or.inl (by decide),Or.inl (by decide),hhead⟩,hg.2.2.2.1,hg.2.2.2.2⟩

theorem cells_length : cells.length=8217 := by
  simp only [cells,List.length_cons,F421PhysicalSource.decode_length,factored_count]

#print axioms seedGuard
end F421PostSecondarySeed

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed

/-- The first A and B drains beyond the certified secondary zero are
    source-reachable, with at least 2^8217 additional original steps. -/
theorem blankPostSecondaryAB (m : Machine) (hm : compatible table m) :
    ∃ n pos, 24+seedBound+32750+2^8217≤n ∧ run m n blank = some
      (embed ⟨3,pos,postSecondaryAB a b 1671166 229374 cells (sTailFinal firstTail) (spell firstSuffix),[true]⟩) := by
  obtain ⟨n,pos,hn,hr⟩ := blankFirstInterval m hm
  have h := postSecondaryABReach a b 1671166 229374 cells (sTailFinal firstTail) (spell firstSuffix)
    seedGuard (by decide) (by decide) (by simp [svalid,sTailFinal,firstTail,counter,bit])
  rw [cells_length] at h
  obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n (2^8217) pos _ _ hr h
  exact ⟨k,p,by omega,hk'⟩

#print axioms blankPostSecondaryAB
end BB6Coverage.Agent41F421.Compressed
