import H1142RightDriver

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

/-- A rightward excursion, with the entire untouched left context universal.
The right list includes the initially scanned cell; on return the head is
back on the left half. This permits even an empty outer context. -/
def RExc (a z : Q) (u v : List Bool) (n : Nat) : Prop :=
  0 < n ∧ ∀ l : List Bool,
    run0 p n (cfg a (u.headD false :: l) u.tail) = some (cfg z l v)

inductive RScript : List Pair → List Bool → List Bool → Prop where
  | nil (u) : RScript [] u u
  | cons {a z : Q} {w : List Pair} {u v x : List Bool} {n : Nat} :
      RExc a z u v n → RScript w v x → RScript ((a,z)::w) u x

/-- Mirrored cell-local crossing histories. The near script is to the
left, the far script to the right. No bounded crossing-count assumption. -/
inductive RCellPlan : Bool → List Pair → List Pair → Bool → Nat → Prop where
  | nil (b) : RCellPlan b [] [] b 0
  | near {b c : Bool} {a z : Q} {near far : List Pair} {n : Nat} :
      act a b = some (false,z) → RCellPlan (!b) near far c n →
      RCellPlan b ((a,z)::near) far c (n+1)
  | far {b c : Bool} {a z x y : Q} {near far : List Pair} {n : Nat} :
      act a b = some (true,x) → RCellPlan (!b) ((y,z)::near) far c n →
      RCellPlan b ((a,z)::near) ((x,y)::far) c (n+1)

theorem rplan_sound {b c : Bool} {near far : List Pair} {v : Nat}
    (h : RCellPlan b near far c v) {u w : List Bool}
    (s : RScript far u w) : RScript near (b::u) (c::w) := by
  induction h generalizing u w with
  | nil b => cases s; exact RScript.nil _
  | @near b c a z near far m ha hp ih =>
    have hs := ih s
    have he : RExc a z (b::u) ((!b)::u) 1 :=
      ⟨by decide, fun l => step_far ha l u⟩
    exact RScript.cons he hs
  | @far b c a z x y near far m ha hp ih =>
    cases s with
    | @cons _ _ _ _ mid _ nf he ht =>
      have hs := ih ht
      cases hs with
      | @cons _ _ _ _ mid2 _ ni hi hr =>
        have ex : RExc a z (b::u) mid2 (1+nf+ni) := by
          refine ⟨by omega, ?_⟩
          intro l
          exact join0 (join0 (step_right_pad ha l u) (he.2 ((!b)::l))) (hi.2 l)
        exact RScript.cons ex hr

def rightCheckCell : Nat → Bool → List Pair → List Pair → Bool → Bool
  | 0,b,near,far,c => near.isEmpty && far.isEmpty && b == c
  | _n+1,b,[],far,c => far.isEmpty && b == c
  | n+1,b,(a,z)::near,far,c =>
    match act a b with
    | none => false
    | some (false,q) => q == z && rightCheckCell n (!b) near far c
    | some (true,q) => match far with
      | [] => false
      | (x,y)::rest => q == x && rightCheckCell n (!b) ((y,z)::near) rest c

theorem rightCheck_sound (fuel : Nat) (b c : Bool) (near far : List Pair)
    (h : rightCheckCell fuel b near far c = true) : ∃ v, RCellPlan b near far c v := by
  induction fuel generalizing b c near far with
  | zero =>
    cases near <;> cases far <;> simp [rightCheckCell] at h
    subst c
    exact ⟨0,RCellPlan.nil _⟩
  | succ n ih =>
    cases near with
    | nil =>
      cases far <;> simp [rightCheckCell] at h
      subst c
      exact ⟨0,RCellPlan.nil _⟩
    | cons az near =>
      rcases az with ⟨a,z⟩
      cases ha : act a b with
      | none => simp [rightCheckCell,ha] at h
      | some move =>
        rcases move with ⟨d,q⟩
        cases d with
        | false =>
          simp [rightCheckCell,ha] at h
          rcases h with ⟨rfl,h⟩
          obtain ⟨v,hv⟩ := ih (!b) c near far h
          exact ⟨v+1,RCellPlan.near ha hv⟩
        | true =>
          cases far with
          | nil => simp [rightCheckCell,ha] at h
          | cons xy rest =>
            rcases xy with ⟨x,y⟩
            simp [rightCheckCell,ha] at h
            rcases h with ⟨rfl,h⟩
            obtain ⟨v,hv⟩ := ih (!b) c ((y,z)::near) rest h
            exact ⟨v+1,RCellPlan.far ha hv⟩

def rightChainCheck (fuel : Nat) : List Pair → List Row → List Pair → Bool
  | far,[],near => far == near
  | far,r::rs,near =>
    rightCheckCell fuel r.before r.near far r.after && rightChainCheck fuel r.near rs near

/-- The same row representation as the left-side proof, now traversed
from the outermost right cell toward the boundary. -/
theorem rightChain_sound (fuel : Nat) (rows : List Row) (far near : List Pair)
    (h : rightChainCheck fuel far rows near = true) {u v : List Bool} (s : RScript far u v) :
    RScript near (beforeRows rows u) (afterRows rows v) := by
  induction rows generalizing far u v with
  | nil => simp [rightChainCheck] at h; subst near; exact s
  | cons r rs ih =>
    simp only [rightChainCheck,Bool.and_eq_true] at h
    obtain ⟨m,hm⟩ := rightCheck_sound fuel r.before r.after r.near far h.1
    exact ih r.near h.2 (rplan_sound hm s)

/-- The zipper's explicitly represented tape length never decreases:
    crossing an implicit blank extends it rather than deleting a cell. -/
theorem move0_size_mono (mv : Move) (s : Z0) :
    s.l.length + s.r.length ≤ (move0 mv s).l.length + (move0 mv s).r.length := by
  rcases s with ⟨q,l,r⟩
  cases hd : mv.right <;> cases l <;> cases r <;> simp [move0,hd] <;> omega

theorem run0_size_mono {n : Nat} {s t : Z0} (h : run0 p n s = some t) :
    s.l.length + s.r.length ≤ t.l.length + t.r.length := by
  induction n generalizing s with
  | zero => simp [run0] at h; subst t; omega
  | succ n ih =>
    change (((p (s.q,s.l.headD false)).bind id).map (fun mv => move0 mv s)).bind (run0 p n) = some t at h
    cases ha : (p (s.q,s.l.headD false)).bind id with
    | none => rw [ha] at h; contradiction
    | some mv =>
      rw [ha] at h
      have hr : run0 p n (move0 mv s) = some t := h
      exact Nat.le_trans (move0_size_mono mv s) (ih hr)

/-- Even an excursion from an implicitly blank right half explicitly
    represents at least one right cell upon its return. -/
theorem RExc.output_nonempty {a z : Q} {u v : List Bool} {n : Nat}
    (h : RExc a z u v n) : v ≠ [] := by
  intro hv
  have hm := run0_size_mono (h.2 [])
  simp [hv] at hm

def rightFuture : Nat → Phase → Q → List Pair
  | 0,_,_ => []
  | n+1,i,q => (q,(pairAt i).1) :: rightFuture n (nextPhase i) (pairAt i).2

/-- Interleave independent certified half-tape scripts. Each round executes
at least two original steps. Unlike the driver-survival reduction, this
interface lets the right side be proved cell by cell across a whole block
of boundary crossings, without a separate time trace. -/
theorem interleave_scripts (n : Nat) (i : Phase) (q : Q) {l l' r r' : List Bool}
    (hl : Script (future n i) l l') (hr : RScript (rightFuture n i q) r r') :
    ∃ k z, 2*n ≤ k ∧ run0 p k (cfg q (r.headD false::l) r.tail) = some z := by
  induction n generalizing i q l l' r r' with
  | zero => exact ⟨0,_,by omega,rfl⟩
  | succ n ih =>
    change Script (pairAt i :: future n (nextPhase i)) l l' at hl
    change RScript ((q,(pairAt i).1) :: rightFuture n (nextPhase i) (pairAt i).2) r r' at hr
    cases hpair : pairAt i with
    | mk a c =>
      rw [hpair] at hl hr
      cases hl with
      | @cons _ _ _ _ midL _ kl hL hLs =>
        cases hr with
        | @cons _ _ _ _ midR _ kr hR hRs =>
          obtain ⟨k,z,hk,hRun⟩ := ih (nextPhase i) c hLs hRs
          refine ⟨kr+kl+k,z,by have := hL.1; have := hR.1; omega,?_⟩
          have hn := hR.output_nonempty
          cases midR with
          | nil => exact False.elim (hn rfl)
          | cons b r => exact join0 (join0 (hR.2 l) (hL.2 b r)) hRun

def rightEnd : Nat → Phase → Q → Q
  | 0,_,q => q
  | n+1,i,_ => rightEnd n (nextPhase i) (pairAt i).2

/-- Interleave independent certified half-tape scripts. Each round executes
at least two original steps. Unlike the driver-survival reduction, this
interface lets the right side be proved cell by cell across a whole block
of boundary crossings, without a separate time trace. -/
theorem interleave_scripts_endpoint (n : Nat) (i : Phase) (q : Q) {l l' r r' : List Bool}
    (hl : Script (future n i) l l') (hr : RScript (rightFuture n i q) r r') :
    ∃ k, 2*n ≤ k ∧ run0 p k (cfg q (r.headD false::l) r.tail) =
      some (cfg (rightEnd n i q) (r'.headD false::l') r'.tail) := by
  induction n generalizing i q l l' r r' with
  | zero => cases hl; cases hr; exact ⟨0,by omega,rfl⟩
  | succ n ih =>
    change Script (pairAt i :: future n (nextPhase i)) l l' at hl
    change RScript ((q,(pairAt i).1) :: rightFuture n (nextPhase i) (pairAt i).2) r r' at hr
    cases hpair : pairAt i with
    | mk a c =>
      rw [hpair] at hl hr
      cases hl with
      | @cons _ _ _ _ midL _ kl hL hLs =>
        cases hr with
        | @cons _ _ _ _ midR _ kr hR hRs =>
          obtain ⟨k,hk,hRun⟩ := ih (nextPhase i) c hLs hRs
          refine ⟨kr+kl+k,by have := hL.1; have := hR.1; omega,?_⟩
          have hn := hR.output_nonempty
          cases midR with
          | nil => exact False.elim (hn rfl)
          | cons b r =>
            simpa [rightEnd,hpair] using join0 (join0 (hR.2 l) (hL.2 b r)) hRun

#print axioms RExc.output_nonempty
#print axioms rightChain_sound
#print axioms interleave_scripts
#print axioms interleave_scripts_endpoint
end BB6.Agent6H1142.Interaction
