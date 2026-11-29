import F421PrimaryEventsBridge

namespace BB6Coverage.Agent41F421.EpochWords
open F421TertiaryGuard (Cell drain QBudget)
open F421PairedProjection

/-- Budget remaining after an arbitrary prefix of the tertiary epoch. -/
theorem tIter_primarySlack (k slack a b : Nat) (cs : List PC)
    (hg : primary (k+slack) a b cs) :
    let (a',b',ds) := tIter k (a,b,cs)
    primary slack a' b' ds := by
  induction k generalizing a b cs with
  | zero => simpa [tIter] using hg
  | succ k ih =>
    have hg' : primary (k+slack+1) a b cs := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hg
    have hn := tNext_primary (k+slack) a b cs hg'
    rcases he : tNext a b cs with ⟨a1,b1,cs1⟩
    rw [he] at hn
    simpa [tIter,he] using ih a1 b1 cs1 hn

theorem nextPRuns_cross (b x : Nat) (cs : List PC) (hp : pLower 1 cs) :
    nextPRuns (crossDirect b x cs) = cs.map Cell.p := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    have hc := hp c (by simp)
    have ht := ih c.p (fun d hd => hp d (by simp [hd]))
    cases cs with
    | nil => simp [nextPRuns,crossDirect]; omega
    | cons d ds =>
      simp only [nextPRuns,crossDirect,List.tail_cons,List.map_cons] at ht ⊢
      rw [ht]
      simp only [List.cons.injEq,and_true]
      omega

theorem crossDirect_length (b x : Nat) (cs : List PC) :
    (crossDirect b x cs).length = cs.length+1 := by
  rw [←crossFarEq]; exact crossLength b x cs

theorem tertiaryEventSeed (M : Nat) :
    crossDirect 39 4 (tertiaryPrimary M) =
      ⟨16*M-1,3⟩::⟨32*M-1,38*M-3⟩::⟨24*M-17,20*M-5⟩::mark [⟨5,15⟩] := by
  simp [crossDirect,tertiaryPrimary,mark]
  omega

def epochHead (S : Nat) : List Cell := pIter S 15 [⟨5,15⟩]

def epochZeroHead (S : Nat) : List Cell :=
    zeroHead (8*2^(epochHead S).length-1) (epochHead S)

def epochPRuns (M S : Nat) : List Nat :=
    [38*M-2+2*S,20*M-4+4*S] ++ (epochZeroHead S).map (fun c => c.q+1)

/-- Exact P-run projection of the source endpoint. The normalized ghost
is included, so the result covers every P-run, including the last. -/
theorem tertiaryZeroPRuns (M S : Nat) (hM : 4≤M) (hS : S+1=M/2) :
    let (a1,b1,cs1) := tIter S (15,39,tertiaryPrimary M)
    let (_,_,ds) := tZeroNext a1 b1 cs1
    pLower 1 ds → ds.map Cell.p = epochPRuns M S := by
  have hp : primary (S+1) 15 39 (tertiaryPrimary M) := by rw [hS]; exact tertiaryPrimaryGuard M hM
  have hprim := tIter_primarySlack S 1 15 39 (tertiaryPrimary M) hp
  have hiter := tIter_eventIter S 15 39 (tertiaryPrimary M) (show primary S 15 39 (tertiaryPrimary M) from by
    exact ⟨hp.1,hp.2.1,hp.2.2.1,by
      obtain ⟨d0,d1,d2,hs,he,h0,h1,h2,hm⟩ := hp.2.2.2
      exact ⟨d0,d1,d2,hs,he,by omega,by omega,by omega,hm⟩⟩)
  rcases hi : tIter S (15,39,tertiaryPrimary M) with ⟨a1,b1,cs1⟩
  rw [hi] at hprim hiter
  simp only at hprim hiter ⊢
  rw [tertiaryEventSeed] at hiter
  rw [iterateExact S 15 ⟨16*M-1,3⟩ ⟨32*M-1,38*M-3⟩ ⟨24*M-17,20*M-5⟩ [⟨5,15⟩]
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) rfl] at hiter
  change ⟨16*M-1-3*S,3⟩::⟨32*M-1-6*S,38*M-3+2*S⟩::⟨24*M-17-12*S,20*M-5+4*S⟩::mark (epochHead S) = crossDirect b1 4 cs1 at hiter
  have hl := congrArg List.length hiter
  rw [crossDirect_length] at hl
  simp only [List.length_cons,mark,List.length_map] at hl
  have ha : a1=8*2^(epochHead S).length-1 := by
    rw [hprim.1,show cs1.length=(epochHead S).length+2 by omega]
    simp [Nat.pow_add]; omega
  have hnon : (drain 0 0 (crossDirect b1 4 cs1)).1 ≠ [] := by
    rw [←hiter,F421HeadProjection.drainThree _ _ _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
    rcases h : drain 7 0 (mark (epochHead S)) with ⟨ds,H,r⟩
    simp
  have hz := tZeroNext_eventStep a1 b1 cs1 hnon
  rcases hz' : tZeroNext a1 b1 cs1 with ⟨a2,b2,ds⟩
  rw [hz'] at hz
  simp only at hz ⊢
  intro hpds
  have hproj := nextPRuns_cross b2 4 ds hpds
  change zeroStep a1 (crossDirect b1 4 cs1) = (a2,crossDirect b2 4 ds) at hz
  rw [←hiter] at hz
  have hzero := zeroExact a1 ⟨16*M-1-3*S,3⟩ ⟨32*M-1-6*S,38*M-3+2*S⟩ ⟨24*M-17-12*S,20*M-5+4*S⟩ (epochHead S)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  rcases hd : pDrain 2 0 (epochHead S) with ⟨as,A,rA⟩
  rw [hd] at hzero
  simp only at hzero
  rw [hz] at hzero
  have hrows := congrArg Prod.snd hzero
  simp only at hrows
  rw [hrows] at hproj
  rw [←hproj]
  simp only [epochPRuns,epochZeroHead,zeroHead,hd,←ha,nextPRuns,List.tail_cons,List.cons_append,List.map_cons,List.map_append,mark,List.map_map,Function.comp_def,List.map_nil]
  simp only [List.nil_append,List.cons.injEq,and_true]
  omega

#print axioms tertiaryZeroPRuns
end BB6Coverage.Agent41F421.EpochWords

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed
open F421TertiaryGuard (Cell QBudget)
set_option maxRecDepth 10000
set_option maxHeartbeats 0
attribute [local irreducible] fBound tertiaryV tIter tZeroNext epochPRuns

/-- Authentic blank-run seed with the complete P-projection, without
assuming a next-secondary guard for the paired recurrence. -/
theorem blankNextSecondaryPaired (m : Machine) (hm : compatible table m) :
    ∃ (M S a b : Nat) (ds : List PC) (ys : List TC) (x y n : Nat) (pos : Int),
      M=2^8215 ∧ S+1=2^8214 ∧ ds.map Cell.p=epochPRuns M S ∧
      a=2*2^ds.length-1 ∧ 3*2^ds.length-1≤b ∧ pLower 3 ds ∧ QBudget 1 1 ds ∧ 3≤ds.length ∧
      counter ys+1=M ∧ stailGood ys ∧ counter ys+3≤x ∧ counter ys+2≤y ∧
      fBound+24*M+4*M+12*M+(1+(4*M-9))+5+14+17+S+1≤n ∧
      run m n blank=some (embed ⟨3,pos,sbody a b x y ds ys (Regular.Q++rep Regular.P 229369++Regular.R++tertiaryV),[true]⟩) := by
  obtain ⟨M,S,a,b,ds,ys,x,y,n,pos,hM,hS,he,ha,hb,hpl,hq,hlen,hcount,hgood,hx,hy,hn,hrun⟩ := blankNextSecondarySeed m hm
  have hpow : 2≤2^8214 := Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤8214 by decide)
  have hMe : M=2^8214*2 := by rw [hM]; exact Nat.pow_succ 2 8214
  have hm4 : 4≤M := by omega
  have hS' : S+1=M/2 := by rw [hMe,Nat.mul_div_cancel _ (by decide)]; exact hS
  have h := tertiaryZeroPRuns M S hm4 hS'
  rcases hi : tIter S (15,39,tertiaryPrimary M) with ⟨a1,b1,cs1⟩
  rw [hi] at h he
  simp only at h he
  rw [←he] at h
  have hp1 : pLower 1 ds := fun c hc => Nat.le_trans (by decide) (hpl c hc)
  exact ⟨M,S,a,b,ds,ys,x,y,n,pos,hM,hS,h hp1,ha,hb,hpl,hq,hlen,hcount,hgood,hx,hy,hn,hrun⟩

#print axioms blankNextSecondaryPaired
end BB6Coverage.Agent41F421.Compressed
