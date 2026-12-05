import H013BinaryCarry

namespace H013Separator
open Mode

/-- All five nonterminal replies of an open normalization. -/
inductive Reply where
  | c | e | f | c0 | f2
  deriving DecidableEq, Repr

def Reply.state (r : Reply) (L : List Nat) : State :=
  match r with
  | .c => ⟨C,L,[]⟩
  | .e => ⟨E,L,[]⟩
  | .f => ⟨F,L,[]⟩
  | .c0 => ⟨C,L,[0]⟩
  | .f2 => ⟨F,L,[2]⟩

/-- Exact, ordered calls to the arbitrary far tail. Each reply may change
that tail. The primitive cost is not part of the context's own clock. -/
inductive TailRun : List Reply → Nat → List Nat → List Nat → Prop where
  | nil (L) : TailRun [] 0 L L
  | cons {r rs k m L M N} :
      OpenRun k ⟨D,L,[]⟩ (r.state M) → TailRun rs m M N →
      TailRun (r::rs) (k+m) L N

def leftReady (s : State) : Prop :=
  match s.q with
  | B | D => s.l ≠ []
  | _ => True

instance frontierDecidable (s : State) : Decidable (Frontier s) := by
  rcases s with ⟨q,l,u⟩
  cases q <;> unfold Frontier <;> infer_instance

instance leftReadyDecidable (s : State) : Decidable (leftReady s) := by
  rcases s with ⟨q,l,u⟩
  cases q <;> unfold leftReady <;> infer_instance

theorem frontier_frame_left (s : State) (L : List Nat) :
    Frontier (frame s L []) ↔ Frontier s := by
  rcases s with ⟨q,l,u⟩
  cases q <;> simp [Frontier,frame]

theorem leftReady_ready {s : State} (h : leftReady s) (L : List Nat) :
    Ready s L [] := by
  rcases s with ⟨q,l,u⟩
  cases q <;> simp_all [leftReady,Ready]

theorem not_leftReady {s : State} (h : ¬ leftReady s) :
    (s.q = B ∨ s.q = D) ∧ s.l = [] := by
  rcases s with ⟨q,l,u⟩
  cases q <;> simp_all [leftReady]

theorem D_or_B {k L t q} (h : OpenRun k ⟨D,L,[]⟩ t)
    (hq : q = B ∨ q = D) : OpenRun k ⟨q,L,[]⟩ t := by
  rcases hq with rfl|rfl
  · cases h with
    | stop h =>
      rcases h with hf|hn
      · simp [Frontier] at hf
      · cases L with
        | nil => simp [next] at hn
        | cons d ds =>
          simp only [next] at hn
          repeat' first | split at hn | (simp at hn; done)
    | step hf hn hr => exact .step (by simp [Frontier]) hn hr
  · exact h

/-- Context execution is a finite control proof over an unknown farther
word. It is allowed to query that word only at an empty-prefix D/B scan,
and a query consumes the next specified reply. No assumption about
unrelated calls or about termination is made. -/
inductive CtxRun : Nat → State → List Reply → State → Prop where
  | stop {s} : Frontier s → CtxRun 0 s [] s
  | step {k n s t v rs} :
      ¬ Frontier s → leftReady s → next s = some (k,t) →
      CtxRun n t rs v → CtxRun (k+n) s rs v
  | call {n q U r rs t} :
      q = B ∨ q = D →
      CtxRun n (offer (r.state []) U) rs t →
      CtxRun n ⟨q,[],U⟩ (r::rs) t

/-- Soundness of arbitrary-tail oracle context execution. The exact
primitive clock is context overhead plus the sum of the tail calls. -/
theorem CtxRun.sound {n s rs t} (h : CtxRun n s rs t)
    (hi : Inv s) {m L M} (ht : TailRun rs m L M) (hL : GoodWord L) :
    OpenRun (n+m) (frame s L []) (frame t M []) := by
  induction h generalizing m L M with
  | stop hf =>
    cases ht
    simpa using (OpenRun.stop (Or.inl ((frontier_frame_left _ _).mpr hf)) :
      OpenRun 0 (frame _ L []) (frame _ L []))
  | @step k n s t v rs hf hready hn hr ih =>
    have H := ih (inv_step s t k hi hn) ht hL
    rw [Nat.add_assoc]
    exact .step (fun g => hf ((frontier_frame_left _ _).mp g))
      (next_frame s t k L [] hi (leftReady_ready hready L) hn) H
  | @call n q U r rs t hq hr ih =>
    cases ht with
    | @cons _ _ k m _ X _ hk hm =>
      have hX : GoodWord X := by
        cases r <;> exact (hk.sound (inv_D L hL) []).1.2
      have hi' : Inv (offer (r.state []) U) := by
        cases r <;> simp [offer,Reply.state,Inv]
      have H := ih hi' hm hX
      have hframe : OpenRun (n+m) (offer (r.state X) U) (frame t M []) := by
        cases r <;> simpa [frame,offer,Reply.state] using H
      have hb := D_or_B hk hq
      have hqb : q ≠ A := by rcases hq with rfl|rfl <;> decide
      have hbI : Inv ⟨q,L,[]⟩ := ⟨by simp,hL⟩
      have H' := hb.then_offer hbI U hframe
      rw [show k+(n+m) = n+(k+m) by omega] at H'
      simpa [frame,offer] using H'

/-- Kernel-evaluable context checker. A success consumes exactly the given
reply word and finishes at a frontier. Fuel bounds the checker only. -/
def ctxEval : Nat → State → List Reply → Option (Nat × State)
  | 0,_,_ => none
  | fuel+1,s,rs =>
    if Frontier s then
      match rs with
      | [] => some (0,s)
      | _::_ => none
    else if leftReady s then do
      let (k,t) ← next s
      let (n,v) ← ctxEval fuel t rs
      pure (k+n,v)
    else
      match rs with
      | [] => none
      | r::rs => ctxEval fuel (offer (r.state []) s.u) rs

theorem ctxEval_sound {fuel s rs n t} (h : ctxEval fuel s rs = some (n,t)) :
    CtxRun n s rs t := by
  induction fuel generalizing s rs n t with
  | zero => simp [ctxEval] at h
  | succ f ih =>
    simp only [ctxEval] at h
    split at h
    · rename_i hf
      cases rs with
      | nil =>
        simp at h
        rcases h with ⟨rfl,rfl⟩
        exact .stop hf
      | cons => simp at h
    · rename_i hf
      split at h
      · rename_i hr
        cases e : next s with
        | none => simp [e] at h
        | some x =>
          obtain ⟨k,v⟩ := x
          simp only [e,Option.bind_some] at h
          cases e' : ctxEval f v rs with
          | none => simp [e'] at h
          | some y =>
            obtain ⟨m,w⟩ := y
            simp [e'] at h
            rcases h with ⟨rfl,rfl⟩
            exact .step hf hr e (ih e')
      · rename_i hready
        obtain ⟨hq,hl⟩ := not_leftReady hready
        rcases s with ⟨q,l,U⟩
        simp only at hl hq
        subst l
        cases rs with
        | nil => simp at h
        | cons r rs => exact .call hq (ih h)

/-- A single oracle invocation can be supplied by any genuine open run. -/
theorem one_tail {r k L M} (h : OpenRun k ⟨D,L,[]⟩ (r.state M)) :
    TailRun [r] k L M := by
  have H := TailRun.cons h (TailRun.nil M)
  rw [Nat.add_zero] at H
  exact H

/-- Example: the 10140144 single-carry marker, proved by a tiny context
certificate instead of an explicit trace of an actual binary counter. -/
theorem ctx_unary_C {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨C,M,[]⟩)
    (hi : GoodWord L) :
    OpenRun (156+k) ⟨D,[1,0,1,4,0,1,4,4]++L,[]⟩
      ⟨F,[1,0,1,4,0,1,4,4]++M,[]⟩ := by
  have hc : CtxRun 156 ⟨D,[1,0,1,4,0,1,4,4],[]⟩ [Reply.c]
      ⟨F,[1,0,1,4,0,1,4,4],[]⟩ :=
    ctxEval_sound (fuel := 60) (by decide +kernel)
  exact hc.sound (by simp [Inv,allowed]) (one_tail (r := .c) h) hi

#print axioms CtxRun.sound
#print axioms ctxEval_sound
#print axioms ctx_unary_C
end H013Separator
