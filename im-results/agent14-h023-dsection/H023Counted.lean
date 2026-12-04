import H023Source

set_option linter.unusedSimpArgs false
namespace H023.Source
open BB6Coverage

theorem scan_first_failure (l r : List Bool) (hh : (scan l r).2 = none) :
    (H023.run ((scan l r).1-1) (E (bits l) (bits r))).isSome = true := by
  induction l using twoStep generalizing r with
  | empty => simp [scan] at hh
  | single a => cases a <;> simp [scan] at hh
  | step a b l ih1 ih2 =>
    cases a <;> cases b
    · cases l with
      | nil => simp [scan] at hh
      | cons c l =>
        cases c
        · simp [scan] at hh
        · rfl
    · have h := ih2 (true::true::r) (by simpa [scan] using hh)
      simp only [scan,Prod.fst]
      have hp := (scan_sound l (true::true::r)).1
      rw [show (scan l (true::true::r)).1+2-1 =
           2+((scan l (true::true::r)).1-1) by omega,H023.run_add]
      simp only [bits_cons,e01,Option.bind_some]
      exact h
    · simp [scan] at hh
    · simp [scan] at hh

theorem next_first_failure (c : DCfg) (hh : (next c).2 = none) :
    (H023.run ((next c).1-1) (embed c)).isSome = true := by
  rcases c with ⟨l,a,r⟩
  cases a <;> cases hr : get r
  · have hs : (scan l (true::true::r.tail)).2 = none := by simpa [next,hr] using hh
    have hp : 0 < (scan l (true::true::r.tail)).1 := (scan_sound _ _).1
    have h := scan_first_failure l (true::true::r.tail) hs
    simp only [next,hr,Prod.fst,embed]
    rw [show 3+(scan l (true::true::r.tail)).1-1 =
      3+((scan l (true::true::r.tail)).1-1) by omega,H023.run_add,bits_split r,hr,d00]
    simpa using h
  · simp [next,hr] at hh
  · simp [next,hr] at hh
  · simp [next,hr] at hh

/-- Count successful moves, not the failed query. A live result is a
    finite positive number of D-section segments; halted includes the
    first failing query but records only the ordinary moves. -/
inductive Counted where
  | live (moves : Nat) (c : DCfg)
  | halted (moves : Nat)
  deriving Repr, DecidableEq

def Counted.add (a : Nat) : Counted → Counted
  | .live b c => .live (a+b) c
  | .halted b => .halted (a+b)

def iterate : Nat → DCfg → Counted
  | 0,c => .live 0 c
  | k+1,c =>
    match next c with
    | (n,none) => .halted (n-1)
    | (n,some d) => (iterate k d).add n

def Counted.sound (c : DCfg) : Counted → Prop
  | .live n d => H023.run n (embed c) = some (embed d)
  | .halted n =>
    (H023.run n (embed c)).isSome = true ∧ H023.run (n+1) (embed c) = none

theorem counted_sound (k : Nat) (c : DCfg) : (iterate k c).sound c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have hs := next_sound c
    cases hn : next c with
    | mk n o =>
      rw [hn] at hs
      cases o with
      | none =>
        have hp := next_first_failure c (by rw [hn])
        rw [hn] at hp
        simp only [iterate,hn,Counted.sound]
        exact ⟨hp,by rw [show n-1+1=n by omega]; exact hs.2⟩
      | some d =>
        have ht := ih d
        cases hi : iterate k d with
        | live b e =>
          rw [hi] at ht
          simp only [iterate,hn,hi,Counted.add,Counted.sound,H023.run_add,hs.2,
            Option.map_some,Option.bind_some]
          exact ht
        | halted b =>
          rw [hi] at ht
          simp only [iterate,hn,hi,Counted.add,Counted.sound] at *
          rw [H023.run_add,hs.2,Nat.add_assoc,H023.run_add,hs.2]
          exact ht

theorem counted_live_length (k n : Nat) (c d : DCfg)
    (h : iterate k c = .live n d) : k ≤ n := by
  induction k generalizing n c d with
  | zero => omega
  | succ k ih =>
    have hp := (next_sound c).1
    cases hn : next c with
    | mk a o =>
      rw [hn] at hp
      cases o with
      | none => simp [iterate,hn] at h
      | some e =>
        cases hi : iterate k e with
        | halted b => simp [iterate,hn,hi,Counted.add] at h
        | live b f =>
          simp [iterate,hn,hi,Counted.add] at h
          have hb := ih b e f hi
          omega

theorem counted_root_halt (k n : Nat)
    (h : iterate k start = .halted n) : SeedHaltsAfter n := by
  have hs := counted_sound k start
  rw [h] at hs
  simpa only [Counted.sound,embed_start,SeedHaltsAfter] using hs

theorem seed_none_add (n k : Nat) (c : Cfg)
    (h : H023.run n c = none) : H023.run (n+k) c = none := by
  rw [H023.run_add,h]; rfl

theorem seed_never_iff :
    (∀ n, (H023.run n H023.seed).isSome = true) ↔
      ∀ k, ∃ n d, iterate k start = .live n d := by
  constructor
  · intro hn k
    cases he : iterate k start with
    | live n d => exact ⟨n,d,rfl⟩
    | halted n =>
      have hh := counted_root_halt k n he
      have hh' := hn (n+1)
      rw [hh.2] at hh'
      contradiction
  · intro h n
    obtain ⟨t,d,ht⟩ := h n
    have hs := counted_sound n start
    rw [ht] at hs
    have hl := counted_live_length n t start d ht
    change H023.run t (embed start) = some (embed d) at hs
    rw [embed_start] at hs
    cases he : H023.run n H023.seed with
    | some c => rfl
    | none =>
      have hh := seed_none_add n (t-n) H023.seed he
      rw [show n+(t-n)=t by omega,hs] at hh
      contradiction

theorem seed_halt_iff_counted (n : Nat) :
    SeedHaltsAfter n ↔ ∃ k, iterate k start = .halted n := by
  constructor
  · intro h
    cases hi : iterate (n+1) start with
    | live t d =>
      have hl := counted_live_length (n+1) t start d hi
      have hs := counted_sound (n+1) start
      rw [hi] at hs
      change H023.run t (embed start) = some (embed d) at hs
      rw [embed_start] at hs
      have hh := seed_none_add (n+1) (t-(n+1)) H023.seed h.2
      rw [show n+1+(t-(n+1))=t by omega,hs] at hh
      contradiction
    | halted t =>
      have hh := counted_root_halt (n+1) t hi
      have he : n=t := by
        have h1 := (sel_halt n).mpr h
        have h2 := (sel_halt t).mpr hh
        have hu := halting_time_unique selected (6+n) (6+t) h1 h2
        omega
      exact ⟨n+1,he ▸ hi⟩
  · rintro ⟨k,hk⟩
    exact counted_root_halt k n hk

/-- Exact weighted-bound criterion on the finite-stack orbit:
    if it halts, the selected literal's query score is n+7. -/
theorem counted_selected_bound_iff (B : Nat) :
    BB6.Agent13BlankDelay.WeightedBound B selected ↔
      ∀ k n, iterate k start = .halted n → n+7 ≤ B := by
  rw [selected_bound_iff]
  constructor
  · intro h k n hn
    exact h n (counted_root_halt k n hn)
  · intro h n hn
    obtain ⟨k,hk⟩ := (seed_halt_iff_counted n).mp hn
    exact h k n hk

#print axioms scan_first_failure
#print axioms next_first_failure
#print axioms counted_sound
#print axioms counted_live_length
#print axioms seed_never_iff
#print axioms seed_halt_iff_counted
#print axioms counted_selected_bound_iff
end H023.Source
