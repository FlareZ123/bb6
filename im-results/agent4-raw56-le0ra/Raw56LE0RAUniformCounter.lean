import Raw56LE0RACounter

set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56LE0RA.UniformCounter
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent4Raw56LE0RA.Counter

/-- A carry sweep retains an arbitrary fixed left frame. This permits a
carry macro to inspect that frame while treating both outer tails parametrically. -/
theorem scanFrame (p : PartialMachine) (q : Fin 6) (frame : List Bool)
    (b : Bool) (I O : List Bool) (k : Nat)
    (one : ∀ L R, run0 p k ⟨q,b::(frame++L),I++R⟩ =
      some ⟨q,R.headD false::(frame++(O++L)),R.tail⟩)
    (n : Nat) (L R : List Bool) :
    run0 p (k*n) ⟨q,(rep (b::I) n++R).headD false::(frame++L),(rep (b::I) n++R).tail⟩ =
      some ⟨q,R.headD false::(frame++(rep O n++L)),R.tail⟩ := by
  induction n generalizing L with
  | zero => simp [rep,run0]
  | succ n ih =>
    have h := one L (rep (b::I) n++R)
    have g := join0 h (ih (O++L))
    have he : rep O n ++ (O++L) = O ++ (rep O n++L) := by
      simpa only [List.append_assoc] using congrArg (fun x => x ++ L) (rep_snoc O n)
    rw [he] at g
    rw [Nat.mul_succ,Nat.add_comm (k*n) k]
    simpa only [rep,List.cons_append,List.headD_cons,List.tail_cons,List.append_assoc] using g

/-- A parameterized certificate for an exact, all-time counter section.
The digit language permits a shorter terminal word to model the implicit
blank tail. Each local computation preserves arbitrary untouched tails;
the sweep lemma handles an unbounded carry chain. -/
structure Certificate (p : PartialMachine) where
  D : List (List Bool)
  T : List (List Bool)
  zero : List Bool
  O : List Bool
  I : List Bool
  b : Bool
  q : Fin 6
  frame : List Bool
  rightFrame : List Bool
  enterCost : Nat
  carryCost : Nat
  eraseCost : Nat
  finishCost : Nat
  positive : 0 < enterCost + finishCost
  zero_mem : zero ∈ D
  enter : ∀ r, run0 p enterCost ⟨4,[false],rightFrame++r⟩ =
    some ⟨q,r.headD false::(frame++[false]),r.tail⟩
  carry : ∀ L R, run0 p carryCost ⟨q,b::(frame++L),I++R⟩ =
    some ⟨q,R.headD false::(frame++(O++L)),R.tail⟩
  erase : ∀ L R, run0 p eraseCost ⟨4,frame++(O++L),R⟩ =
    some ⟨4,frame++L,zero++R⟩
  finish : ∀ R, run0 p finishCost ⟨4,frame++[false],R⟩ =
    some ⟨4,[false],rightFrame++R⟩
  middle : ∀ a ∈ D, a ≠ b::I → ∃ k d, d ∈ D ∧
    ∀ L R, run0 p k ⟨q,(a++R).headD false::(frame++L),(a++R).tail⟩ =
      some ⟨4,frame++L,d++R⟩
  terminal : ∀ s ∈ T, ∃ k r', Code D T r' ∧
    ∀ L, run0 p k ⟨q,s.headD false::(frame++L),s.tail⟩ =
      some ⟨4,frame++L,r'⟩

theorem closed {p : PartialMachine} (c : Certificate p) {r : List Bool}
    (hr : Code c.D c.T r) :
    ∃ k r', 0 < k ∧ Code c.D c.T r' ∧
      run0 p k ⟨4,[false],c.rightFrame++r⟩ = some ⟨4,[false],c.rightFrame++r'⟩ := by
  obtain ⟨n,s,he,hs⟩ := split (d:=c.b::c.I) hr
  subst r
  have pre := join0 (c.enter (rep (c.b::c.I) n++s))
    (scanFrame p c.q c.frame c.b c.I c.O c.carryCost c.carry n [false] s)
  have post (R : List Bool) :
      run0 p (c.eraseCost*n+c.finishCost) ⟨4,c.frame++(rep c.O n++[false]),R⟩ =
        some ⟨4,[false],c.rightFrame++(rep c.zero n++R)⟩ := by
    have h := sweepL p 4 c.frame [] c.O c.zero c.eraseCost (by simpa only [List.append_assoc,List.nil_append] using c.erase) n [false] R
    exact join0 (by simpa only [List.append_assoc,List.nil_append] using h) (c.finish _)
  have hpos := c.positive
  rcases hs with ht | ⟨a,R,ha,hn,hR,rfl⟩
  · obtain ⟨k,r',hc,hm⟩ := c.terminal s ht
    exact ⟨c.enterCost+c.carryCost*n+k+(c.eraseCost*n+c.finishCost),rep c.zero n++r',
      by omega,code_prefix c.zero_mem hc n,join0 (join0 pre (hm _)) (post _)⟩
  · obtain ⟨k,d,hd,hm⟩ := c.middle a ha hn
    exact ⟨c.enterCost+c.carryCost*n+k+(c.eraseCost*n+c.finishCost),rep c.zero n++(d++R),
      by omega,code_prefix c.zero_mem (Code.cons hd hR) n,
      join0 (join0 pre (hm _ _)) (post _)⟩

/-- Exact blank entry and the uniform positive return close every compatible
completion, even when the partial machine has unassigned rows. -/
theorem never {p : PartialMachine} (c : Certificate p)
    (entry : ∃ k r, Code c.D c.T r ∧
      run0 p k ⟨0,[],[]⟩ = some ⟨4,[false],c.rightFrame++r⟩)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  let Inv : Z0 → Prop := fun z => ∃ r, Code c.D c.T r ∧ z = ⟨4,[false],c.rightFrame++r⟩
  apply never_of_closed p Inv _ _ m hm
  · obtain ⟨k,r,hr,hk⟩ := entry
    exact ⟨k,_,⟨r,hr,rfl⟩,hk⟩
  · intro z hz
    obtain ⟨r,hr,rfl⟩ := hz
    obtain ⟨k,r',hk,hr',he⟩ := closed c hr
    exact ⟨k,_,hk,⟨r',hr',rfl⟩,he⟩

#print axioms scanFrame
#print axioms closed
#print axioms never
end BB6.Agent4Raw56LE0RA.UniformCounter
