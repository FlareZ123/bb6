import H013Frames

namespace H013Separator
open Mode

/-- A frontier is a request for the next right digit (or for end of input).
A is included as a closed-return sentinel; it is not reached by an open scan. -/
def Frontier (s : State) : Prop :=
  match s.q with
  | A => True
  | B | D => False
  | C => s.u = [] ∨ s.u = [0]
  | E => s.u = []
  | F => s.u = [] ∨ s.u = [2]

@[simp] def offer (s : State) (V : List Nat) : State := ⟨s.q,s.l,s.u++V⟩

@[simp] theorem offer_nil (s : State) : offer s [] = s := by cases s <;> simp
@[simp] theorem offer_append (s : State) (U V : List Nat) :
    offer (offer s U) V = offer s (U++V) := by cases s <;> simp [List.append_assoc]

theorem ready_open (s : State) (V : List Nat) (h : ¬ Frontier s) : Ready s [] V := by
  rcases s with ⟨q,l,u⟩
  cases q <;> simp_all [Frontier,Ready]

theorem frontier_offer_false (s : State) (V : List Nat) (h : ¬ Frontier s) :
    ¬ Frontier (offer s V) := by
  rcases s with ⟨q,l,u⟩
  cases q <;> simp_all [Frontier]
  all_goals
    cases u with
    | nil => simp_all
    | cons x xs => cases xs <;> simp_all

theorem next_offer (s t : State) (k : Nat) (V : List Nat)
    (hi : Inv s) (h : ¬ Frontier s) (hn : next s = some (k,t)) :
    next (offer s V) = some (k,offer t V) := by
  simpa [frame] using next_frame s t k [] V hi (ready_open s V h) hn

theorem none_offer (s : State) (V : List Nat) (h : next s = none) :
    next (offer s V) = none := by
  rcases s with ⟨q,l,u⟩
  cases q <;> simp only [next] at h
  all_goals
    repeat' first | split at h | (simp at h; done)
    all_goals simp_all [next]

theorem offer_inv (s : State) (V : List Nat) (hi : Inv s) (hq : s.q ≠ A) :
    Inv (offer s V) := by
  refine ⟨?_,hi.2⟩
  intro h
  exact False.elim (hq h)

theorem next_not_A (s t : State) (k : Nat) (hf : ¬ Frontier s)
    (hn : next s = some (k,t)) : t.q ≠ A := by
  rcases s with ⟨q,l,u⟩
  cases q <;> simp only [next] at hn
  all_goals
    repeat' first | split at hn | (simp at hn; done)
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at hn
      rcases hn with ⟨rfl,rfl⟩
      simp_all [Frontier]

/-- Open evaluation stops *before* inspecting any unknown external digit.
A terminal F0 also stops, retaining all unconsumed digits. -/
inductive OpenRun : Nat → State → State → Prop where
  | stop {s} : Frontier s ∨ next s = none → OpenRun 0 s s
  | step {s t v k n} : ¬ Frontier s → next s = some (k,t) →
      OpenRun n t v → OpenRun (k+n) s v

theorem OpenRun.stop_at {n s t} (h : OpenRun n s t) : Frontier t ∨ next t = none := by
  induction h with
  | stop h => exact h
  | step _ _ _ ih => exact ih

theorem OpenRun.not_A {n s t} (h : OpenRun n s t) (hq : s.q ≠ A) : t.q ≠ A := by
  induction h with
  | stop _ => exact hq
  | step hf hn _ ih => exact ih (next_not_A _ _ _ hf hn)

theorem OpenRun.sound {n s t} (h : OpenRun n s t) (hi : Inv s) (V : List Nat) :
    Inv t ∧ Path n (offer s V) (offer t V) := by
  induction h with
  | stop _ => exact ⟨hi,.nil _⟩
  | @step s t v k n hb hn _ ih =>
    obtain ⟨hv,hp⟩ := ih (inv_step s t k hi hn)
    exact ⟨hv,.cons (next_offer s t k V hi hb hn) hp⟩

theorem OpenRun.then_offer {n m s t v} (h : OpenRun n s t) (hi : Inv s) (V : List Nat)
    (g : OpenRun m (offer t V) v) : OpenRun (n+m) (offer s V) v := by
  induction h with
  | stop _ => simpa using g
  | @step s t w k n hb hn _ ih =>
    rw [Nat.add_assoc]
    exact .step (frontier_offer_false s V hb) (next_offer s t k V hi hb hn)
      (ih (inv_step s t k hi hn) g)

/-- Completeness of the split: every finite open run on a longer stream
first reaches a frontier (or halt) on its prefix, then runs the suffix.
No bound or termination assumption on unrelated calls is needed. -/
theorem OpenRun.split_aux {n a t} (h : OpenRun n a t) :
    ∀ s V, a = offer s V → Inv s →
      ∃ k m b, n = k+m ∧ OpenRun k s b ∧ OpenRun m (offer b V) t := by
  induction h with
  | @stop a ha =>
    intro s V he hi
    subst a
    by_cases hb : Frontier s
    · exact ⟨0,0,s,rfl,.stop (Or.inl hb),.stop ha⟩
    cases hn : next s with
    | none => exact ⟨0,0,s,rfl,.stop (Or.inr hn),.stop ha⟩
    | some x =>
      obtain ⟨k,b⟩ := x
      rcases ha with hf | hf
      · exact False.elim (frontier_offer_false s V hb hf)
      · rw [next_offer s b k V hi hb hn] at hf
        contradiction
  | @step a a' t j n hfront hnext hrest ih =>
    intro s V he hi
    by_cases hb : Frontier s
    · refine ⟨0,j+n,s,by simp,.stop (Or.inl hb),?_⟩
      rw [← he]
      exact .step hfront hnext hrest
    cases hn : next s with
    | none =>
      rw [he,none_offer s V hn] at hnext
      contradiction
    | some x =>
      obtain ⟨k,b⟩ := x
      have H := next_offer s b k V hi hb hn
      rw [he,H] at hnext
      have hEq := Option.some.inj hnext
      have hj : k = j := congrArg Prod.fst hEq
      have ha' : a' = offer b V := (congrArg Prod.snd hEq).symm
      subst j
      obtain ⟨p,m,c,hm,hp,hc⟩ := ih b V ha' (inv_step s b k hi hn)
      exact ⟨k+p,m,c,by omega,.step hb hn hp,hc⟩

theorem OpenRun.split {n s t} (hi : Inv s) (V : List Nat) :
    OpenRun n (offer s V) t ↔
    ∃ k m b, n = k+m ∧ OpenRun k s b ∧ OpenRun m (offer b V) t := by
  constructor
  · intro h
    exact h.split_aux s V rfl hi
  · rintro ⟨k,m,b,rfl,h,g⟩
    exact h.then_offer hi V g

/-- Sequential digit feed, after the initial left normalization.
The zero-length feed leaves a frontier untouched. -/
inductive Feed : Nat → State → List Nat → State → Prop where
  | nil (s) : Feed 0 s [] s
  | cons {s t v d ds k n} : OpenRun k (offer s [d]) t → Feed n t ds v →
      Feed (k+n) s (d::ds) v

theorem Feed.sound {n s W t} (h : Feed n s W t) (hi : Inv s)
    (hq : s.q ≠ A) (hf : Frontier s ∨ next s = none) : OpenRun n (offer s W) t := by
  induction h with
  | nil s => simpa using (OpenRun.stop hf : OpenRun 0 s s)
  | @cons s t v d ds k n hk _ ih =>
    have hI := offer_inv s [d] hi hq
    have g := ih (hk.sound hI []).1 (hk.not_A hq) hk.stop_at
    simpa using hk.then_offer hI ds g

theorem Feed.complete {n s W t} (h : OpenRun n (offer s W) t) (hi : Inv s)
    (hq : s.q ≠ A) (hf : Frontier s ∨ next s = none) : Feed n s W t := by
  induction W generalizing n s t with
  | nil =>
    rw [offer_nil] at h
    cases h with
    | stop _ => exact .nil _
    | step hb hn _ => rcases hf with he|he
                      · exact False.elim (hb he)
                      · rw [he] at hn; contradiction
  | cons d ds ih =>
    have hh : OpenRun n (offer (offer s [d]) ds) t := by simpa using h
    have hI := offer_inv s [d] hi hq
    obtain ⟨k,m,b,rfl,hk,hm⟩ := (OpenRun.split hI ds).mp hh
    exact .cons hk (ih hm (hk.sound hI []).1 (hk.not_A hq) hk.stop_at)

/-- The streamed normalizer is exactly equivalent to the original finite
open execution, with the same clock, including terminal states. -/
theorem stream_factor (n : Nat) (L W : List Nat) (t : State)
    (hi : Inv ⟨D,L,[]⟩) :
    OpenRun n ⟨D,L,W⟩ t ↔
    ∃ k m b, n = k+m ∧ OpenRun k ⟨D,L,[]⟩ b ∧ Feed m b W t := by
  change OpenRun n (offer ⟨D,L,[]⟩ W) t ↔ _
  constructor
  · intro h
    obtain ⟨k,m,b,rfl,hk,hm⟩ := (OpenRun.split hi W).mp h
    exact ⟨k,m,b,rfl,hk,Feed.complete hm (hk.sound hi []).1 (hk.not_A (by intro h; cases h)) hk.stop_at⟩
  · rintro ⟨k,m,b,rfl,hk,hm⟩
    exact hk.then_offer hi W (hm.sound (hk.sound hi []).1 (hk.not_A (by intro h; cases h)) hk.stop_at)

/-- A finite halting computation necessarily admits a finite open prefix.
Divergence of unrelated normalizer calls is not an assumption. -/
theorem halt_open_factor {n s} (h : MacroHalt n s) :
    ∃ k m b, n = k+m ∧ OpenRun k s b ∧ MacroHalt m b := by
  induction h with
  | stop h => exact ⟨0,0,_,rfl,.stop (Or.inr h),.stop h⟩
  | @step s t k n hn hr ih =>
    by_cases hf : Frontier s
    · exact ⟨0,k+n,s,by simp,.stop (Or.inl hf),.step hn hr⟩
    · obtain ⟨j,m,b,he,hj,hm⟩ := ih
      exact ⟨k+j,m,b,by omega,.step hf hn hj,hm⟩

theorem open_halt_join {n m s b} (h : OpenRun n s b) (g : MacroHalt m b) : MacroHalt (n+m) s := by
  induction h with
  | stop _ => simpa using g
  | step _ hn _ ih => rw [Nat.add_assoc]; exact .step hn (ih g)

/-- Exact reduction of arbitrary finite halting of a D-state to the initial
normalization, streamed right word and residual closed computation. -/
theorem halt_stream_factor (n : Nat) (L W : List Nat) (hi : Inv ⟨D,L,[]⟩) :
    MacroHalt n ⟨D,L,W⟩ ↔
    ∃ k m j b t, n = k+m+j ∧ OpenRun k ⟨D,L,[]⟩ b ∧ Feed m b W t ∧ MacroHalt j t := by
  constructor
  · intro h
    obtain ⟨p,j,t,he,hp,hj⟩ := halt_open_factor h
    obtain ⟨k,m,b,hkm,hk,hm⟩ := (stream_factor p L W t hi).mp hp
    exact ⟨k,m,j,b,t,by omega,hk,hm,hj⟩
  · rintro ⟨k,m,j,b,t,rfl,hk,hm,hj⟩
    exact open_halt_join ((stream_factor (k+m) L W t hi).mpr ⟨k,m,b,rfl,hk,hm⟩) hj

/-- Inverting a known non-frontier transition preserves its exact cost. -/
theorem open_step_iff {n s t v k} (hf : ¬ Frontier s) (hn : next s = some (k,t)) :
    OpenRun n s v ↔ ∃ m, n = k+m ∧ OpenRun m t v := by
  constructor
  · intro h
    cases h with
    | stop h =>
      rcases h with h|h
      · exact False.elim (hf h)
      · rw [hn] at h; contradiction
    | @step _ t' _ k' n' _ h' hr =>
      rw [hn] at h'
      have he := Option.some.inj h'
      have hk : k = k' := congrArg Prod.fst he
      have ht : t = t' := congrArg Prod.snd he
      subst k'; subst t'
      exact ⟨n',rfl,hr⟩
  · rintro ⟨m,rfl,hm⟩
    exact .step hf hn hm

theorem Feed.append {n m s b t U V} (h : Feed n s U b) (g : Feed m b V t) :
    Feed (n+m) s (U++V) t := by
  induction h with
  | nil _ => simpa using g
  | cons hk _ ih => rw [Nat.add_assoc]; exact .cons hk (ih g)

theorem Feed.split {n s t U V} (h : Feed n s (U++V) t) :
    ∃ k m b, n=k+m ∧ Feed k s U b ∧ Feed m b V t := by
  induction U generalizing n s t with
  | nil => exact ⟨0,n,s,by simp,.nil _,h⟩
  | cons d ds ih =>
    cases h with
    | @cons _ b _ _ _ k n' hk hr =>
      obtain ⟨j,m,c,he,hj,hm⟩ := ih hr
      exact ⟨k+j,m,c,by omega,.cons hk hj,hm⟩

/-- One pair of right digits can be processed without the pending stream.
At an F boundary this reduces to the single left normalization and a 110
feed, not a resimulation of all previous right digits. -/
theorem F12_pair_factor (n : Nat) (L : List Nat) (t : State)
    (hi : Inv ⟨D,L,[]⟩) :
    Feed n ⟨F,L,[]⟩ [1,2] t ↔
    ∃ k m b, n=9+k+m ∧ OpenRun k ⟨D,L,[]⟩ b ∧ Feed m b [1,1,0] t := by
  have hI : Inv ⟨F,L,[]⟩ := ⟨by simp,hi.2⟩
  have he : Feed n ⟨F,L,[]⟩ [1,2] t ↔ OpenRun n ⟨F,L,[1,2]⟩ t :=
    ⟨fun h => h.sound hI (by simp) (Or.inl (by simp [Frontier])),
      fun h => Feed.complete h hI (by simp) (Or.inl (by simp [Frontier]))⟩
  rw [he]
  constructor
  · intro h
    obtain ⟨p,hp,h⟩ := (open_step_iff (s := ⟨F,L,[1,2]⟩) (t := ⟨C,0::L,[2]⟩)
      (k := 2) (by simp [Frontier]) rfl).mp h
    obtain ⟨q,hq,h⟩ := (open_step_iff (s := ⟨C,0::L,[2]⟩) (t := ⟨D,0::L,[1,0]⟩)
      (k := 5) (by simp [Frontier]) rfl).mp h
    obtain ⟨r,hr,h⟩ := (open_step_iff (s := ⟨D,0::L,[1,0]⟩) (t := ⟨D,L,[1,1,0]⟩)
      (k := 2) (by simp [Frontier]) rfl).mp h
    obtain ⟨k,m,b,hkm,hk,hm⟩ := (stream_factor r L [1,1,0] t hi).mp h
    exact ⟨k,m,b,by omega,hk,hm⟩
  · rintro ⟨k,m,b,rfl,hk,hm⟩
    have h := (stream_factor (k+m) L [1,1,0] t hi).mpr ⟨k,m,b,rfl,hk,hm⟩
    have h2 : OpenRun (2+(k+m)) ⟨D,0::L,[1,0]⟩ t := .step (by simp [Frontier]) rfl h
    have h5 : OpenRun (5+(2+(k+m))) ⟨C,0::L,[2]⟩ t := .step (by simp [Frontier]) rfl h2
    have h7 : OpenRun (2+(5+(2+(k+m)))) ⟨F,L,[1,2]⟩ t := .step (by simp [Frontier]) rfl h5
    have hc : 9+k+m = 2+(5+(2+(k+m))) := by omega
    rw [hc]
    exact h7

/-- Exactly the same pair operation occurs recursively inside a left scan:
10 on the left contributes a 12 feed after normalizing the remaining tail. -/
theorem D10_pair_factor (n : Nat) (L : List Nat) (t : State)
    (hi : Inv ⟨D,L,[]⟩) :
    OpenRun n ⟨D,1::0::L,[]⟩ t ↔
    ∃ k m b, n=5+k+m ∧ OpenRun k ⟨D,L,[]⟩ b ∧ Feed m b [1,2] t := by
  constructor
  · intro h
    obtain ⟨p,hp,h⟩ := (open_step_iff (s := ⟨D,1::0::L,[]⟩) (t := ⟨B,0::L,[2]⟩)
      (k := 3) (by simp [Frontier]) rfl).mp h
    obtain ⟨q,hq,h⟩ := (open_step_iff (s := ⟨B,0::L,[2]⟩) (t := ⟨D,L,[1,2]⟩)
      (k := 2) (by simp [Frontier]) rfl).mp h
    obtain ⟨k,m,b,hkm,hk,hm⟩ := (stream_factor q L [1,2] t hi).mp h
    exact ⟨k,m,b,by omega,hk,hm⟩
  · rintro ⟨k,m,b,rfl,hk,hm⟩
    have h := (stream_factor (k+m) L [1,2] t hi).mpr ⟨k,m,b,rfl,hk,hm⟩
    have h2 : OpenRun (2+(k+m)) ⟨B,0::L,[2]⟩ t := .step (by simp [Frontier]) rfl h
    have h3 : OpenRun (3+(2+(k+m))) ⟨D,1::0::L,[]⟩ t := .step (by simp [Frontier]) rfl h2
    have hc : 5+k+m = 3+(2+(k+m)) := by omega
    rw [hc]
    exact h3

#print axioms stream_factor
#print axioms halt_stream_factor
#print axioms F12_pair_factor
#print axioms D10_pair_factor
end H013Separator
