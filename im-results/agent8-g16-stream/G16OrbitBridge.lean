import G16CountedOrbit

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace G16OrbitBridge
open BB6Coverage G16TapeKernel G16CountedFamily G16CountedOrbit G16Bridge

theorem noPower_odd {p : Nat} (hp : p%2≠0) : noPower p := by
  intro h
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero => simp at hk
  | succ k => rw [Nat.pow_succ] at hk; omega

theorem noPower_half_iff {p : Nat} (he : p%2=0) (hp : 4≤p) :
    noPower p ↔ noPower (p/2-1) := by
  constructor
  · exact noPower_even he
  · intro h hbad
    obtain ⟨k,hk⟩ := hbad
    apply h
    cases k with
    | zero => simp at hk
    | succ k =>
      refine ⟨k,?_⟩
      rw [Nat.pow_succ] at hk
      omega

theorem topNext (c : Clock) (fam : Bool) (fuel p : Nat) (rr : List Nat)
    (hf : p≤fuel) (hp : 1≤p) :
    (noPower p → (clockTop c fam fuel p rr).next =
      some (rr.reverse ++ top fuel p)) ∧
    (¬noPower p → (clockTop c fam fuel p rr).next=none) := by
  induction fuel generalizing p rr with
  | zero => omega
  | succ fuel ih =>
    by_cases h2 : p=2
    · subst p
      have hb : ¬noPower 2 := fun h => h ⟨2,by decide⟩
      exact ⟨fun hn => False.elim (hb hn),fun _ => by simp [clockTop]⟩
    · by_cases he : p%2=0
      · have hmin : 4≤p := by omega
        have hrec := ih (p/2-1) ((p/2+1)::rr) (by omega) (by omega)
        constructor
        · intro hn
          have h := hrec.1 ((noPower_half_iff he hmin).1 hn)
          simpa [clockTop,h2,he,addCost,top,List.reverse_cons,List.append_assoc] using h
        · intro hn
          have h := hrec.2 (fun hgood => hn ((noPower_half_iff he hmin).2 hgood))
          simpa [clockTop,h2,he,addCost] using h
      · constructor
        · intro _
          simp [clockTop,h2,he,top]
        · intro hn
          exact False.elim (hn (noPower_odd he))

theorem valid_cons {x : Nat} {s : List Nat} (hx : 3≤x) (hs : Valid s) :
    Valid (x::s) := by
  cases s with
  | nil => exact False.elim hs
  | cons a t => exact ⟨hx,hs⟩

theorem topValid (fuel p : Nat) (hf : p≤fuel) (hp : 1≤p) (hs : noPower p) :
    Valid (top fuel p) ∧ 2≤(top fuel p).length := by
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    rw [top]
    by_cases he : p%2=0
    · rw [if_pos he]
      have h2 : p≠2 := by intro h; subst p; exact hs ⟨2,by decide⟩
      have hmin : 4≤p := by omega
      have hrec := ih (p/2-1) (by omega) (by omega) (noPower_even he hs)
      exact ⟨valid_cons (by omega) hrec.1,by simp; omega⟩
    · rw [if_neg he]
      exact ⟨⟨by omega,by change 1≤(p+1)/2; omega⟩,by simp⟩

theorem valid_bump (x b : Nat) (t : List Nat) (hv : Valid (x::t)) :
    Valid ((x+b)::t) := by
  cases t with
  | nil => change 1≤x at hv; change 1≤x+b; omega
  | cons q ll => exact ⟨by have h := hv.1; omega,hv.2⟩

theorem carryNext (c : Clock) (fam : Bool) (r x : Nat) (t rr : List Nat)
    (hr : 2≤r) (hv : Valid (x::t)) :
    (safe (specCarry r (x::t)).2 →
      (clockCarry c fam r (x::t) rr).next =
        some (rr.reverse ++ (specCarry r (x::t)).1)) ∧
    (¬safe (specCarry r (x::t)).2 →
      (clockCarry c fam r (x::t) rr).next=none) := by
  induction t generalizing r x rr with
  | nil =>
    by_cases he : r%2=0
    · have h := topNext c fam (x+r/2) (x+r/2) ((r/2+2)::rr)
        (by omega) (by omega)
      constructor
      · intro hs
        have hn : noPower (x+r/2) := by simpa [specCarry,he,safe] using hs
        simpa [clockCarry,specCarry,he,addCost,List.reverse_cons,List.append_assoc] using h.1 hn
      · intro hs
        have hn : ¬noPower (x+r/2) := by simpa [specCarry,he,safe] using hs
        simpa [clockCarry,he,addCost] using h.2 hn
    · simp [clockCarry,specCarry,he,safe]
  | cons q ll ih =>
    by_cases he : r%2=0
    · have hx : 3≤x := hv.1
      have h := ih (x+r/2-2) q ((r/2+2)::rr) (by omega) hv.2
      constructor
      · intro hs
        have hn : safe (specCarry (x+r/2-2) (q::ll)).2 := by
          simpa [specCarry,he] using hs
        simpa [clockCarry,specCarry,he,addCost,List.reverse_cons,List.append_assoc] using h.1 hn
      · intro hs
        have hn : ¬safe (specCarry (x+r/2-2) (q::ll)).2 := by
          simpa [specCarry,he] using hs
        simpa [clockCarry,he,addCost] using h.2 hn
    · simp [clockCarry,specCarry,he,safe]

theorem carryValid (r x : Nat) (t : List Nat) (hr : 2≤r)
    (hv : Valid (x::t)) (hs : safe (specCarry r (x::t)).2) :
    Valid (specCarry r (x::t)).1 ∧ 2≤(specCarry r (x::t)).1.length := by
  induction t generalizing r x with
  | nil =>
    by_cases he : r%2=0
    · have hn : noPower (x+r/2) := by simpa [specCarry,he,safe] using hs
      have h := topValid (x+r/2) (x+r/2) (by omega) (by omega) hn
      simp only [specCarry,he,ite_true]
      exact ⟨valid_cons (by omega) h.1,by simpa only [List.length_cons] using Nat.le_trans h.2 (Nat.le_succ _)⟩
    · simp only [specCarry,he,ite_false,List.append_nil]
      change 1≤x at hv
      exact ⟨⟨by omega,by change 1≤x+(r+3)/2; omega⟩,by simp⟩
  | cons q ll ih =>
    by_cases he : r%2=0
    · have hx : 3≤x := hv.1
      have hn : safe (specCarry (x+r/2-2) (q::ll)).2 := by
        simpa [specCarry,he] using hs
      have h := ih (x+r/2-2) q (by omega) hv.2 hn
      simp only [specCarry,he,ite_true]
      change Valid ((r/2+2)::(specCarry (x+r/2-2) (q::ll)).1) ∧
        2≤((r/2+2)::(specCarry (x+r/2-2) (q::ll)).1).length
      exact ⟨valid_cons (by omega) h.1,by simpa only [List.length_cons] using Nat.le_trans h.2 (Nat.le_succ _)⟩
    · simp only [specCarry,he,ite_false,List.cons_append,List.nil_append]
      exact ⟨valid_cons (by omega) (valid_bump x ((r+3)/2) (q::ll) hv),by simp⟩

theorem stepNext (c : Clock) (fam : Bool) (s : List Nat)
    (hv : Valid s) (hl : 2≤s.length) :
    (safe (specStep s).2 → (clockStep c fam s).next=some (specStep s).1) ∧
    (¬safe (specStep s).2 → (clockStep c fam s).next=none) := by
  cases s with
  | nil => simp at hl
  | cons x t =>
    cases t with
    | nil => simp at hl
    | cons q ll =>
      simpa [clockStep,specStep,addCost] using
        carryNext c fam (x+2) q ll [] (by omega) hv.2

theorem stepValid (s : List Nat) (hv : Valid s) (hl : 2≤s.length)
    (hs : safe (specStep s).2) :
    Valid (specStep s).1 ∧ 2≤(specStep s).1.length := by
  cases s with
  | nil => simp at hl
  | cons x t =>
    cases t with
    | nil => simp at hl
    | cons q ll =>
      exact carryValid (x+2) q ll (by omega) hv.2 hs

def sAt : Nat → List Nat
  | 0 => [9,10]
  | n+1 => (specStep (sAt n)).1
def PrefixSafe (n : Nat) : Prop := ∀ i, i<n → safe (specStep (sAt i)).2
def timeAt (c : Clock) (fam : Bool) : Nat → Nat
  | 0 => c.start
  | n+1 => timeAt c fam n + (clockStep c fam (sAt n)).cost

theorem atValid (n : Nat) (hs : PrefixSafe n) :
    Valid (sAt n) ∧ 2≤(sAt n).length := by
  induction n with
  | zero => exact ⟨⟨by decide,by change 1≤10; decide⟩,by decide⟩
  | succ n ih =>
    have h := ih (fun i hi => hs i (by omega))
    exact stepValid _ h.1 h.2 (hs n (by omega))

theorem atRun {m fam f a c} (H : RawRules m fam f a c)
    (n : Nat) (hs : PrefixSafe n) :
    zrun m (timeAt c fam n) ⟨0,zero,zero⟩ = some (Cc a fam (sAt n)) := by
  induction n with
  | zero => exact H.start
  | succ n ih =>
    have hpre : PrefixSafe n := fun i hi => hs i (by omega)
    have hv := atValid n hpre
    have h := stepRealizes H (sAt n) hv.1 hv.2
    have hn := (stepNext c fam (sAt n) hv.1 hv.2).1 (hs n (by omega))
    unfold Realizes at h
    rw [hn] at h
    exact join (ih hpre) h

theorem haltAtFirstHit {m fam f a c} (H : RawRules m fam f a c)
    (n : Nat) (hs : PrefixSafe n) (hh : ¬safe (specStep (sAt n)).2) :
    HaltsAfter m (timeAt c fam (n+1)) := by
  have hv := atValid n hs
  have h := stepRealizes H (sAt n) hv.1 hv.2
  have hn := (stepNext c fam (sAt n) hv.1 hv.2).2 hh
  unfold Realizes at h
  rw [hn] at h
  obtain ⟨w,hw,hhw⟩ := h
  have hr := join (atRun H n hs) hw
  have hsource := source_halt m (timeAt c fam (n+1)) ⟨0,zero,zero⟩ w hr hhw 0
  simpa [HaltsAfter,embed_blank] using hsource

theorem timeLower (c : Clock) (fam : Bool) (ht : 1≤c.tail)
    (n : Nat) (hs : PrefixSafe n) : n≤timeAt c fam n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hpre : PrefixSafe n := fun i hi => hs i (by omega)
    have h := ih hpre
    have hv := atValid n hpre
    cases he : sAt n with
    | nil => simp [he] at hv
    | cons x t =>
      rw [timeAt,he,clockStep]
      simp only [addCost,tailCost]
      omega

theorem neverOfAllSafe {m fam f a c} (H : RawRules m fam f a c)
    (ht : 1≤c.tail) (hs : ∀ n, safe (specStep (sAt n)).2) :
    NeverHalts m := by
  intro n
  have hpre : PrefixSafe n := fun i _ => hs i
  have hl := timeLower c fam ht n hpre
  obtain ⟨h,hr⟩ := source_sound m (timeAt c fam n) ⟨0,zero,zero⟩
    (Cc a fam (sAt n)) (atRun H n hpre) 0
  rw [embed_blank] at hr
  cases he : run m n blank with
  | some z => simp
  | none =>
    have heq : timeAt c fam n = n+(timeAt c fam n-n) := by omega
    have hnone := run_none_add m blank n (timeAt c fam n-n) he
    rw [← heq,hr] at hnone
    contradiction


/-- A finite unsafe witness has a first unsafe index, without deciding the
    entire (infinite) orbit. -/
theorem firstHitThrough (n : Nat)
    (h : ∃ i, i≤n ∧ ¬safe (specStep (sAt i)).2) :
    ∃ i, PrefixSafe i ∧ ¬safe (specStep (sAt i)).2 := by
  classical
  induction n with
  | zero =>
    obtain ⟨i,hi,hb⟩ := h
    have h0 : i=0 := by omega
    subst i
    exact ⟨0,fun _ hi => False.elim (by omega),hb⟩
  | succ n ih =>
    by_cases he : ∃ i, i≤n ∧ ¬safe (specStep (sAt i)).2
    · exact ih he
    · obtain ⟨i,hi,hb⟩ := h
      have hie : i=n+1 := by
        apply Classical.byContradiction
        intro hne
        exact he ⟨i,by omega,hb⟩
      subst i
      refine ⟨n+1,?_,hb⟩
      intro j hj
      apply Classical.byContradiction
      intro hbad
      exact he ⟨j,by omega,hbad⟩

theorem halts_iff_firstHit {m fam f a c} (H : RawRules m fam f a c)
    (ht : 1≤c.tail) (k : Nat) :
    HaltsAfter m k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt c fam (n+1) := by
  classical
  constructor
  · intro hk
    have hb : ∃ n, ¬safe (specStep (sAt n)).2 := by
      apply Classical.byContradiction
      intro hh
      have hs : ∀ n, safe (specStep (sAt n)).2 := by
        intro n
        apply Classical.byContradiction
        intro hn
        exact hh ⟨n,hn⟩
      have hn := neverOfAllSafe H ht hs (k+1)
      rw [hk.2] at hn
      contradiction
    obtain ⟨n,hn⟩ := hb
    obtain ⟨i,hi,hh⟩ := firstHitThrough n ⟨n,Nat.le_refl n,hn⟩
    exact ⟨i,hi,hh,halting_time_unique m k _ hk (haltAtFirstHit H i hi hh)⟩
  · intro h
    obtain ⟨n,hs,hh,rfl⟩ := h
    exact haltAtFirstHit H n hs hh

def AllSafe : Prop := ∀ n, safe (specStep (sAt n)).2

theorem never_iff_allSafe {m fam f a c} (H : RawRules m fam f a c)
    (ht : 1≤c.tail) : NeverHalts m ↔ AllSafe := by
  classical
  constructor
  · intro hn n
    apply Classical.byContradiction
    intro h
    obtain ⟨i,hi,hh⟩ := firstHitThrough n ⟨n,Nat.le_refl n,h⟩
    have hz := haltAtFirstHit H i hi hh
    have hn' := hn (timeAt c fam (i+1)+1)
    rw [hz.2] at hn'
    contradiction
  · exact neverOfAllSafe H ht

#print axioms halts_iff_firstHit
#print axioms never_iff_allSafe

#print axioms haltAtFirstHit
#print axioms neverOfAllSafe
end G16OrbitBridge
