import Raw44Cross163P0
import Raw44Cross163P1
import Raw44Cross163P2
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent38Crossing.Raw44Cross163
open BB6Coverage Agent50Zipper Agent38Crossing
noncomputable def good (c : Config) : Prop :=
  ∃ i : Int, ∃ w : W, c = embed (frontier i w) ∧ (d0.accepts w ∨ d1.accepts w ∨ d2.accepts w)
theorem closed (m : Machine) (hm : compatible table m) (c : Config) (hc : good c) :
    ∃ n d, 0 < n ∧ good d ∧ run m n c = some d := by
  obtain ⟨i,w,rfl,hw⟩ := hc
  rcases hw with h0 | h1 | h2
  · obtain ⟨n,v,hn,hv,hr⟩ := cert0.next hm i w h0
    exact ⟨n,_,hn,⟨i-1,v,rfl,Or.inr (Or.inl hv)⟩,hr⟩
  · obtain ⟨n,v,hn,hv,hr⟩ := cert1.next hm i w h1
    exact ⟨n,_,hn,⟨i-1,v,rfl,Or.inr (Or.inr (hv))⟩,hr⟩
  · obtain ⟨n,v,hn,hv,hr⟩ := cert2.next hm i w h2
    exact ⟨n,_,hn,⟨i-1,v,rfl,Or.inl hv⟩,hr⟩

noncomputable def startZ : Z := ⟨0,0,[],[]⟩
noncomputable def entryZ : Z := ⟨1,-1,[],[false,true,true,true]⟩
noncomputable def rootWord : W := [false,false,true,true,true]
theorem entryTrace : zrun table 7 startZ = some entryZ := by decide +kernel
theorem entryBlank : embed startZ = blank := by
  unfold embed startZ blank
  congr 1
  funext j
  simp [atCell]
theorem entryFrontier : embed entryZ = embed (frontier (-1) rootWord) := by
  unfold embed entryZ frontier rootWord
  congr 1
  funext j
  simp only [atCell]
  split
  · cases ((-1 : Int)-j).toNat <;> rfl
  · rfl
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have hfirst := zrun_sound table m hm 7 startZ entryZ entryTrace
  rw [entryBlank,entryFrontier] at hfirst
  exact never_of_returns m good 7 _ hfirst ⟨-1,rootWord,rfl,Or.inl (by unfold DFA.accepts; decide +kernel)⟩ (closed m hm)
#print axioms never
end BB6Coverage.Agent38Crossing.Raw44Cross163
