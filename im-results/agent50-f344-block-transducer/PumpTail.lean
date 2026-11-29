import FiniteCertificateCore
namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller

/-- Check every read stays within the explicit left stack. The right stack
may be exhausted, because its implicit continuation is genuinely blank. -/
def guardLeft (p : PartialMachine) : Nat → Z0 → Option Z0
  | 0,z => some z
  | n+1,z => if z.l = [] then none else (step0 p z).bind (guardLeft p n)

def appendL (z : Z0) (L : List Bool) : Z0 := {z with l := z.l ++ L}

theorem stepL (p : PartialMachine) (z : Z0) (L : List Bool) (h : z.l ≠ []) :
    step0 p (appendL z L) = (step0 p z).map (fun t => appendL t L) := by
  cases z with
  | mk q l r =>
    cases l with
    | nil => exact False.elim (h rfl)
    | cons b l =>
      change ((p (q,b)).bind id).map _ = (((p (q,b)).bind id).map _).map _
      cases hv : (p (q,b)).bind id with
      | none => rfl
      | some mv => cases hd : mv.right <;> simp [appendL,move0,hd]

theorem guardLeft_lift (p : PartialMachine) (n : Nat) (a b : Z0) (L : List Bool)
    (h : guardLeft p n a = some b) :
    run0 p n (appendL a L) = some (appendL b L) := by
  induction n generalizing a with
  | zero => have he : a = b := Option.some.inj h; subst b; rfl
  | succ n ih =>
    by_cases he : a.l = []
    · simp [guardLeft,he] at h
    · cases hs : step0 p a with
      | none => simp [guardLeft,he,hs] at h
      | some t =>
        have ht : guardLeft p n t = some b := by simpa [guardLeft,he,hs] using h
        rw [run0,stepL p a L he,hs]
        exact ih t ht

def pumpTail (u L : List Bool) : Nat → List Bool
  | 0 => L
  | n+1 => u ++ pumpTail u L n

def pumpFamily (q : Fin 6) (w u L : List Bool) (k : Nat) : Z0 :=
  ⟨q,w ++ pumpTail u L k,[]⟩

theorem pumpStep (p : PartialMachine) (q : Fin 6) (w u L : List Bool) (period k : Nat)
    (cert : guardLeft p period ⟨q,w,[]⟩ = some ⟨q,w++u,[]⟩) :
    run0 p period (pumpFamily q w u L k) = some (pumpFamily q w u L (k+1)) := by
  have h := guardLeft_lift p period ⟨q,w,[]⟩ ⟨q,w++u,[]⟩ (pumpTail u L k) cert
  simpa only [appendL,pumpFamily,pumpTail,List.append_assoc] using h

/-- An exact guarded local period plus a finite entry proves all completions
nonhalting. Does not assert those finite certificate hypotheses. -/
theorem never_of_guarded_pump (p : PartialMachine) (q : Fin 6) (w u L : List Bool)
    (entry period : Nat) (hp : 0 < period)
    (first : run0 p entry ⟨0,[],[]⟩ = some ⟨q,w++L,[]⟩)
    (cert : guardLeft p period ⟨q,w,[]⟩ = some ⟨q,w++u,[]⟩)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  exact never_of_growth p (pumpFamily q w u L) entry (fun _ => period)
    first (fun _ => hp) (fun k => pumpStep p q w u L period k cert) m hm

#print axioms guardLeft_lift
#print axioms pumpStep
#print axioms never_of_guarded_pump
end BB6.Agent50F344Finite
