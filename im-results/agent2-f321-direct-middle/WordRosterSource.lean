import WordGeneralRoster
import WordDyadicSource
namespace BB6.Agent2F321WordAffine
open BB6.Agent31F321ArbitraryFar
open BB6.Agent31F321Density

theorem guarded_leading {w a d A D} (hs : Guarded w a d A D) :
    ∃ h b e v, HighBlock h a d b e ∧ Guarded v b e A D ∧
      (v=[] ∨ ∃ u, v=.far::u) := by
  induction hs with
  | nil a d =>
    exact ⟨0,a,d,[],HighBlock.nil a d,Guarded.nil a d,Or.inl rfl⟩
  | @high w a d A D hg hs ih =>
    obtain ⟨h,b,e,v,hh,hv,hfirst⟩ := ih
    exact ⟨h+1,b,e,v,HighBlock.cons hg hh,hv,hfirst⟩
  | @far w a d A D hg hs ih =>
    exact ⟨0,a,d,.far::w,HighBlock.nil a d,Guarded.far hg hs,Or.inr ⟨w,rfl⟩⟩

theorem guarded_rank {w a d A D} (hs : Guarded w a d A D) :
    a+d≤A+D := by
  induction hs <;> omega

/-- All feasible leading High lengths, including the exponential
Far-count alternative, satisfy the same upper scale. -/
theorem leading_scale_bound {m h r c a d A D : Nat} {w : List Letter}
    (hc : c=1∨c=2) (h0 : HighBlock h r c a d) (hs : Guarded w a d A D)
    (hcap : 7*(A+D+5)<64*2^m) :
    h≤m+1 ∧ d+3≤8*2^m := by
  have hw := (highBalance h0).2
  have hr := guarded_rank hs
  have hWcap : 7*(d+3)<64*2^m := by omega
  have hh : h≤m+1 := by
    by_cases hle : h≤m+1
    · exact hle
    have hp := Nat.pow_le_pow_right (by decide : 0<2) (show m+2≤h by omega)
    rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hp
    rcases hc with h1 | h2 <;> (first | rw [h1] at hw | rw [h2] at hw) <;> omega
  refine ⟨hh,?_⟩
  by_cases hm : h≤m
  · have hp := Nat.pow_le_pow_right (by decide : 0<2) hm
    rcases hc with h1 | h2 <;> (first | rw [h1] at hw | rw [h2] at hw) <;> omega
  · have hm' : h=m+1 := by omega
    rw [hm',Nat.pow_succ] at hw
    rcases hc with h1 | h2 <;> (first | rw [h1] at hw | rw [h2] at hw) <;> omega

/-- Enumerate all leading High lengths rather than assuming one of
the three large-scale labels. Return shifted anchors r+2. -/
def sourceAnchorRoster (k c : Nat) : List Int :=
  let m := 24*k+21
  (List.range (m+2)).flatMap fun (h : Nat) =>
    (generalFeederSums m ((2:Int)^h*((c:Int)+3)) (42*(k:Int)+44)).map
      (fun B => B-((c:Int)+3+(h:Int)))

theorem source_guarded_roster {w : List Letter} {k r c A D : Nat}
    (hc : c=1∨c=2) (hs : Guarded w r c A D)
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hcap : 7*(A+D+5)<64*2^(24*k+21))
    (hsmall : 42*k+44<2^(24*k+21)) :
    (r:Int)+2∈sourceAnchorRoster k c := by
  obtain ⟨h,a,d,v,h0,hv,hfirst⟩ := guarded_leading hs
  obtain ⟨hh,hW⟩ := leading_scale_bound hc h0 hv hcap
  have ⟨hrank,hw⟩ := highBalance h0
  let m := 24*k+21
  let W : Int := (d:Int)+3
  let L : Int := 42*(k:Int)+44
  have hW' : 0≤W ∧ W≤8*(2:Int)^m := by
    constructor
    · dsimp [W]; omega
    · dsimp [W,m]; exact_mod_cast hW
  have hL : 0<L ∧ L<(2:Int)^m := by
    constructor
    · dsimp [L]; omega
    · dsimp [L,m]; exact_mod_cast hsmall
  have ht' : 7*((A:Int)+2)+L=16*(2:Int)^m := by
    have hz : (7:Int)*(A:Int)+42*(k:Int)+58=16*(2:Int)^m := by dsimp [m]; exact_mod_cast ht
    dsimp [L]; omega
  have hrun := guarded_eval hv
  change run v ((a:Int)+2,W)=((A:Int)+2,(D:Int)+3) at hrun
  have hmem : (a:Int)+2+W∈generalFeederSums m W L := by
    rcases hfirst with hnil | ⟨u,hu⟩
    · subst v
      unfold generalFeederSums
      rw [List.mem_flatMap]
      refine ⟨[],boundedWords_complete _ _ (by simp [wordWeight]),?_⟩
      exact List.mem_cons.mpr (Or.inl (general_exact_candidate hrun ht'))
    · subst v
      exact general_feeder_roster hW' hL hrun ht'
  have hW'' : W=(2:Int)^h*((c:Int)+3) := by
    dsimp [W]; exact_mod_cast hw
  unfold sourceAnchorRoster
  dsimp only
  rw [List.mem_flatMap]
  refine ⟨h,List.mem_range.mpr (by omega),?_⟩
  rw [List.mem_map]
  refine ⟨(a:Int)+2+W,?_,?_⟩
  · rw [←hW'']; exact hmem
  · dsimp [W]; omega

/-- Covers the whole literal source-interior feeder, including pure
High, any number of Far letters, and every leading High length. -/
theorem source_interior_roster {k r c A D R : Nat}
    (hc : c=1∨c=2) (hs : SourceInterior r c A D)
    (hf : CounterMove A D R 1) (hne : A≠D)
    (hd : 7*R+168*k+190=2^(24*k+27)) :
    (r:Int)+2∈sourceAnchorRoster k c := by
  have boundary {R' C' : Nat} (hm : CounterMove A D R' C') (hc' : C'=1) :
      R'=4*A+6 ∧ D≤3*A+1 := by cases hm <;> omega
  have hb := boundary hf rfl
  rw [show 24*k+27=(24*k+21)+6 by omega,Nat.pow_add,
      show (2:Nat)^6=64 by decide,Nat.mul_comm] at hd
  obtain ⟨w,hw⟩ := source_guarded hs
  apply source_guarded_roster hc hw
  · omega
  · omega
  · exact small_target k

#print axioms source_guarded_roster
#print axioms source_interior_roster
end BB6.Agent2F321WordAffine
