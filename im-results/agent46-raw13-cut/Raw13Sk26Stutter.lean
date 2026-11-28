import Raw13Sk26Invariant
import RootShift
namespace BB6.Agent46Raw13Sk26Stutter
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46Raw13Coupled6Quotient

def p : PartialMachine := FAR.fromCodes [7,14,11,5,2,19,22,0,16,11,10,24]
def Rel (c r : Config) : Prop := mergeC c = r ∧ (c.state = 4 → c.tape (c.head-1) = true)
private theorem fin_cases6 (q : Fin 6) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
private theorem rows (q : Fin 6) (a : Bool) (v : Move)
    (h : sk26 (mergeQ q,a) = some v) (he : (q,a) ≠ (4,false)) :
    ∃ w : Move, p (q,a) = some (some w) ∧ mergeMove w = v ∧
      (w.next = 4 → w.write = true ∧ w.right = true) := by
  rcases fin_cases6 q with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a
  · change some (⟨true,true,1⟩ : Move) = some v at h
    cases h
    exact ⟨⟨true,true,1⟩,rfl,rfl,by decide⟩
  · change some (⟨true,false,3⟩ : Move) = some v at h
    cases h
    exact ⟨⟨true,false,3⟩,rfl,rfl,by decide⟩
  · change some (⟨true,true,2⟩ : Move) = some v at h
    cases h
    exact ⟨⟨true,true,2⟩,rfl,rfl,by decide⟩
  · change some (⟨false,true,1⟩ : Move) = some v at h
    cases h
    exact ⟨⟨false,true,1⟩,rfl,rfl,by decide⟩
  · change some (⟨true,false,0⟩ : Move) = some v at h
    cases h
    exact ⟨⟨true,false,0⟩,rfl,rfl,by decide⟩
  · change some (⟨true,true,2⟩ : Move) = some v at h
    cases h
    exact ⟨⟨true,true,4⟩,rfl,rfl,by decide⟩
  · change some (⟨true,false,5⟩ : Move) = some v at h
    cases h
    exact ⟨⟨true,false,5⟩,rfl,rfl,by decide⟩
  · change some (⟨false,false,0⟩ : Move) = some v at h
    cases h
    exact ⟨⟨false,false,0⟩,rfl,rfl,by decide⟩
  · exact False.elim (he rfl)
  · change some (⟨true,true,2⟩ : Move) = some v at h
    cases h
    exact ⟨⟨true,true,2⟩,rfl,rfl,by decide⟩
  · change some (⟨true,false,2⟩ : Move) = some v at h
    cases h
    exact ⟨⟨true,false,2⟩,rfl,rfl,by decide⟩
  · contradiction

private theorem same_write (c : Config) (v : Move) (h : v.write = c.tape c.head) :
    applyMove c v = {c with state := v.next, head := c.head + (if v.right then 1 else -1)} := by
  unfold applyMove
  congr
  funext x
  by_cases hx : x=c.head <;> simp [hx,h]

private theorem inv_apply (c : Config) (w : Move)
    (h : w.next = 4 → w.write = true ∧ w.right = true) :
    (applyMove c w).state = 4 → (applyMove c w).tape ((applyMove c w).head-1) = true := by
  intro he
  have h' := h he
  simp [applyMove,h'.1,h'.2]

private theorem special (m : Machine) (hm : compatible p m) (c : Config)
    (hq : c.state=4) (ha : c.tape c.head=false) (hi : c.tape (c.head-1)=true) :
    ∃ d, run m 3 c = some d ∧ Rel d (applyMove (mergeC c) ⟨true,false,0⟩) := by
  let c1 := applyMove c ⟨false,false,4⟩
  let c2 := applyMove c1 ⟨true,true,2⟩
  let c3 := applyMove c2 ⟨true,false,0⟩
  have h1 : c1 = {c with state := 4, head := c.head-1} := by
    exact same_write c ⟨false,false,4⟩ ha.symm
  have h2 : c2 = {c with state := 2} := by
    have h : c1.tape c1.head = true := by rw [h1]; exact hi
    rw [show c2 = applyMove c1 ⟨true,true,2⟩ by rfl, same_write _ _ h.symm, h1]
    simp
  have hstep1 : rawStep m c = some c1 := by
    unfold rawStep readSlot
    rw [hq,ha,hm (4,false) _ (by rfl)]
    rfl
  have hstep2 : rawStep m c1 = some c2 := by
    have h : readSlot c1 = (4,true) := by rw [h1]; exact congrArg (fun b => (4,b)) hi
    rw [rawStep,h,hm (4,true) _ (by rfl)]
    rfl
  have hstep3 : rawStep m c2 = some c3 := by
    have h : readSlot c2 = (2,false) := by rw [h2]; exact congrArg (fun b => (2,b)) ha
    rw [rawStep,h,hm (2,false) _ (by rfl)]
    rfl
  refine ⟨c3,?_,?_,?_⟩
  · simp [run,hstep1,hstep2,hstep3]
  · rw [show c3 = applyMove c2 ⟨true,false,0⟩ by rfl,h2]
    rfl
  · simp [c3,applyMove]

private theorem step_sim (m : Machine) (hm : compatible p m) (c r r' : Config)
    (hr : Rel c r) (hs : rawStep sk26 r = some r') :
    ∃ k d, 1 ≤ k ∧ run m k c = some d ∧ Rel d r' := by
  rcases hr with ⟨rfl,hi⟩
  by_cases he : readSlot c = (4,false)
  · have hq : c.state=4 := congrArg Prod.fst he
    have ha : c.tape c.head=false := congrArg Prod.snd he
    have hr' : r' = applyMove (mergeC c) ⟨true,false,0⟩ := by
      simp [rawStep,readSlot,mergeC,mergeQ,hq,ha,sk26,quotient,complete,mergeMove] at hs
      exact hs.symm
    obtain ⟨d,hd,hrel⟩ := special m hm c hq ha (hi hq)
    exact ⟨3,d,by decide,hd,hr' ▸ hrel⟩
  · cases hv : sk26 (mergeQ c.state,c.tape c.head) with
    | none => simp [rawStep,readSlot,mergeC,hv] at hs
    | some v =>
      have hr' : r' = applyMove (mergeC c) v := by simpa [rawStep,readSlot,mergeC,hv] using hs.symm
      obtain ⟨w,hw,hwv,hwi⟩ := rows c.state (c.tape c.head) v hv he
      refine ⟨1,applyMove c w,by decide,?_,?_,inv_apply c w hwi⟩
      · simp [run,rawStep,readSlot,hm _ _ hw]
      · rw [hr',← hwv]; rfl

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have sim : ∀ n r, run sk26 n blank = some r → ∃ k d, n ≤ k ∧ run m k blank=some d ∧ Rel d r := by
    intro n
    induction n with
    | zero => intro r hr; simp [run] at hr; subst r; exact ⟨0,blank,by omega,rfl,rfl,by decide⟩
    | succ n ih =>
      intro r hr
      cases h : run sk26 n blank with
      | none => simp [run,h] at hr
      | some r0 =>
        obtain ⟨k,d,hk,hd,hrel⟩ := ih r0 h
        have hs : rawStep sk26 r0 = some r := by simpa [run,h] using hr
        obtain ⟨l,e,hl,he,her⟩ := step_sim m hm d r0 r hrel hs
        refine ⟨k+l,e,by omega,?_,her⟩
        rw [run_append,hd]; exact he
  intro n
  cases h : run sk26 n blank with
  | none => have hn := BB6.Agent46Raw13Sk26.sk26_never n; simp [h] at hn
  | some r =>
    obtain ⟨k,d,hk,hd,_⟩ := sim n r h
    cases hn : run m n blank with
    | some d => rfl
    | none =>
      have hz := run_none_add m blank n (k-n) hn
      rw [show n+(k-n)=k by omega,hd] at hz
      contradiction

theorem bound (N : Nat) : Cover (WeightedBound N) p := by
  apply Cover.leaf
  intro m hm k d hk hd
  have hz := never m hm (k+1)
  rw [hk.2] at hz
  contradiction
#print axioms never
#print axioms bound
end BB6.Agent46Raw13Sk26Stutter
