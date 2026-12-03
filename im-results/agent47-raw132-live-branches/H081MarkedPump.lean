import H081Conditional

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump Agent50Zipper

/-- Compose the exact whole-section transitions, keeping primitive cost. -/
def markedSectionRun : Nat → Section → Option (Nat × Section)
  | 0, s => some (0,s)
  | k+1, s =>
    match wholeStep s with
    | none => none
    | some (d,mid) =>
      match markedSectionRun k mid with
      | none => none
      | some (e,last) => some (d+e,last)

theorem markedSectionRun_live {k : Nat} {s s' : Section} {t : Nat}
    (h : markedSectionRun k s = some (t,s')) :
    LiveAt t s.encode s'.encode := by
  induction k generalizing s s' t with
  | zero =>
    change some (0,s) = some (t,s') at h
    obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj h)
    subst t; subst s'
    exact live_exact rfl
  | succ k ih =>
    cases he : wholeStep s with
    | none => simp [markedSectionRun,he] at h
    | some x =>
      rcases x with ⟨d,mid⟩
      cases hf : markedSectionRun k mid with
      | none => simp [markedSectionRun,he,hf] at h
      | some y =>
        rcases y with ⟨e,last⟩
        have h' : some (d+e,last) = some (t,s') := by
          simpa only [markedSectionRun,he,hf] using h
        obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj h')
        subst t; subst s'
        exact live_join (wholeStep_live s he).2 (ih hf)

def markedPumpStart (L : List Nat) : Section := ⟨1::L,1,[6,24,6]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem markedPump_run (L : List Nat) :
    markedSectionRun 23 (markedPumpStart L) =
      some (421,markedPumpStart (1::2::L)) := by
  simp [markedSectionRun, markedPumpStart, wholeStep, sweep1, mkGap, resetOut,
    List.replicate_succ]

theorem markedPump_live (L : List Nat) :
    LiveAt 421 (markedPumpStart L).encode
      (markedPumpStart (1::2::L)).encode :=
  markedSectionRun_live (markedPump_run L)

def markedPumpTail : Nat → List Nat → List Nat
  | 0,L => L
  | k+1,L => 1::2::markedPumpTail k L

theorem markedPump_iter (k : Nat) (L : List Nat) :
    LiveAt (421*k) (markedPumpStart L).encode
      (markedPumpStart (markedPumpTail k L)).encode := by
  induction k with
  | zero =>
    change LiveAt 0 (markedPumpStart L).encode (markedPumpStart L).encode
    exact live_exact rfl
  | succ k ih =>
    simpa only [Nat.mul_succ,markedPumpTail] using
      live_join ih (markedPump_live (markedPumpTail k L))

/-- An authentic blank-start entry to this exact cylinder suffices to prove
    NeverHalts for every compatible total machine. No entry is assumed. -/
theorem never_of_markedPump_reached (t : Nat) (L : List Nat)
    (hr : LiveAt t ⟨0,[],[]⟩ (markedPumpStart L).encode)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_long_prefixes _ m hm
  intro k
  obtain ⟨z,hz,_⟩ := live_join hr (markedPump_iter k L)
  exact ⟨t+421*k,z,by omega,hz⟩

#print axioms markedSectionRun_live
#print axioms markedPump_run
#print axioms markedPump_iter
#print axioms never_of_markedPump_reached
end BB6Coverage.Agent47H081
