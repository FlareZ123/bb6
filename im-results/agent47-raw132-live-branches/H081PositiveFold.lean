import H081PairReturn

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- False denotes a 1 digit and true denotes a 2 digit. -/
def flagDigit (b : Bool) : Nat := if b then 2 else 1

/-- Exact normalization of a positive left word a :: flags.map flagDigit.
The output is a blank-left phase-one section and its primitive cost. -/
def positiveFold (a : Nat) (R : List Nat) : List Bool → Nat × List Nat
  | [] => (8+a,a::boostRuns 1 R)
  | [false] => (17+7*a,a::boostRuns 2 R)
  | [true] => (44+7*a,(a+3)::boostRuns 2 R)
  | false::c::T =>
    let z := positiveFold (a+flagDigit c) (boostRuns 1 R) T
    (9+6*a+z.1,z.2)
  | true::c::T =>
    let z := positiveFold (flagDigit c) (a::boostRuns 1 R) T
    (10+a+z.1,z.2)

theorem reset_two (a : Nat) (L R : List Nat) (ha : 0<a) :
    LiveAt (10+a) (sect (a::2::L) 3 R)
      (sect L 3 (a::boostRuns 1 R)) := by
  have h := reset_out_live a 2 L R
  have he : a≠0 := by omega
  have hh : (resetOut a 2 L R).encode=sect L 3 (a::boostRuns 1 R) := by
    cases R <;> simp only [resetOut,he,ite_false,Section.encode,boostRuns,Nat.mul_one,Nat.reduceAdd,Nat.one_ne_zero]
  rw [hh,show 8+a+2=10+a by omega] at h
  exact h

theorem finish_two (a : Nat) (R : List Nat) (ha : 0<a) :
    LiveAt (44+7*a) (sect [a,2] 3 R)
      (sect [] 1 ((a+3)::boostRuns 2 R)) := by
  have h1 := reset_two a [] R ha
  have h2 := sect_reset_zero 0 a [] (boostRuns 1 R)
  have h2' : LiveAt 8 (sect [] 3 (a::boostRuns 1 R)) (sect [] 2 ((a+3)::boostRuns 1 R)) := by
    have hp : ZEq (sect [] 3 (a::boostRuns 1 R)) (sect [0,0] 3 (a::boostRuns 1 R)) :=
      sect_pad_left [] (a::boostRuns 1 R) 3 2
    exact live_adjust (zeq_symm hp) (zeq_refl _) h2
  have h3 := sect_gap2 0 (a+3) [] (boostRuns 1 R)
  have h3' := live_adjust (zeq_symm (sect_pad_left [] ((a+3)::boostRuns 1 R) 2 1))
    (zeq_refl _) h3
  rw [Nat.zero_add] at h3'
  have h4 := finish_single (a+3) (boostRuns 1 R) (by omega)
  have h := live_join (live_join (live_join h1 h2') h3') h4
  rw [boostRuns_succ,show 1+1=2 by decide,
      show 10+a+8+5*(a+3)+(8+(a+3))=44+7*a by omega] at h
  exact h

theorem positiveFold_live (a : Nat) (R : List Nat) (F : List Bool) (ha : 0<a) :
    0<(positiveFold a R F).1 ∧
    LiveAt (positiveFold a R F).1 (sect (a::F.map flagDigit) 3 R)
      (sect [] 1 (positiveFold a R F).2) := by
  cases F with
  | nil =>
    simp only [positiveFold,List.map_nil]
    exact ⟨by omega,finish_single a R ha⟩
  | cons b F =>
    cases F with
    | nil =>
      cases b
      · simp only [positiveFold,List.map_cons,List.map_nil,flagDigit,Bool.false_eq_true,ite_false]
        have h := finish_odd a 0 R ha
        have h' : LiveAt (17+7*a) (sect [a,1] 3 R) (sect [] 1 (a::boostRuns 2 R)) := by
          simpa only [pairCost,Nat.zero_add,Nat.add_zero,List.replicate_succ,List.replicate_zero,Nat.mul_zero,
            show 9+6*a+(8+a)=17+7*a by omega] using h
        exact ⟨by omega,h'⟩
      · simp only [positiveFold,List.map_cons,List.map_nil,flagDigit,ite_true]
        exact ⟨by omega,finish_two a R ha⟩
    | cons c T =>
      have hc : 0<flagDigit c := by cases c <;> decide
      cases b
      · simp only [positiveFold,List.map_cons,flagDigit,Bool.false_eq_true,ite_false] at *
        have h1 := sect_reset_pair_any a (flagDigit c) (T.map flagDigit) R
        obtain ⟨ht,h2⟩ := positiveFold_live (a+flagDigit c) (boostRuns 1 R) T (by omega)
        exact ⟨by omega,live_join h1 h2⟩
      · simp only [positiveFold,List.map_cons,flagDigit,ite_true] at *
        have h1 := reset_two a (flagDigit c::T.map flagDigit) R ha
        obtain ⟨ht,h2⟩ := positiveFold_live (flagDigit c) (a::boostRuns 1 R) T hc
        exact ⟨by omega,live_join h1 h2⟩
termination_by F.length

#print axioms positiveFold_live
end BB6Coverage.Agent47H081
