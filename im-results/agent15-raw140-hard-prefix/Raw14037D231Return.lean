import Raw14037D231
import Raw140ERSuffixClosed

namespace Raw14037D231Return
open BB6BlockFAR Raw140Orbit Raw140Extra
open Raw140Double (Reach)
open Raw140ERSuffix Raw140ERExit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

/-- A whole one-bank reversal; the suffix Y is arbitrary. -/
theorem onesToBR (a : Nat) (Y : List Sym) :
    run base (9*a+26) (boundary 4 false [S 2] (U 1 a ++ S 5::Y)) =
      some (boundary 1 true (U 5 (a+3)) Y) := by
  have h0 := stepL base 4 1 false (S 2) (S 1) 3 [] (U 1 a ++ S 5::Y) (by rfl)
  have h1 := stepL base 1 2 true (S 0) (S 4) 1 [] (U 1 (a+1) ++ S 5::Y) (by rfl)
  have h2 := sweepR base 2 (S 1) (S 6) 3 (a+1) [S 4] (S 5::Y) (by rfl)
  have h3 := stepR base 2 1 false (S 5) (S 2) 5 (U 6 (a+1) ++ [S 4]) Y (by rfl)
  have h4 := sweepL base 1 (S 6) (S 2) 3 (a+1) [S 4] (S 2::Y) (by rfl)
  have h5 := stepL base 1 1 true (S 4) (S 5) 5 [] (U 2 (a+2) ++ Y) (by rfl)
  have h6 := sweepR base 1 (S 2) (S 5) 3 (a+2) [S 5] Y (by rfl)
  simp only [U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,
    Bool.false_eq_true,ite_false,ite_true,rep_cons,Szero,left_zero] at h0 h1 h2 h3 h4 h5 h6
  have h := join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6
  simpa only [U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,
    show 3+1+(a+1)*3+5+(a+1)*3+5+(a+2)*3=9*a+26 by omega] using h

theorem dlToAR (a : Nat) (Y : List Sym) :
    run base (6*a+3) (boundary 3 false (U 5 a) Y) =
      some (boundary 0 true (U 3 a ++ [S 2]) Y) := by
  have h0 := sweepL base 3 (S 5) (S 4) 3 a [] Y (by rfl)
  have h1 := stepL base 3 0 true (S 0) (S 2) 3 [] (U 4 a ++ Y) (by rfl)
  have h2 := sweepR base 0 (S 4) (S 3) 3 a [S 2] Y (by rfl)
  simp only [List.nil_append,Bool.false_eq_true,ite_false,ite_true,Szero,left_zero] at h0 h1 h2
  simpa only [List.append_nil,show a*3+3+a*3=6*a+3 by omega] using join (join h0 h1) h2

/-- Two 115 triplets become a 55 marker while growing the one-bank by six. -/
theorem firstRound (a : Nat) (Y : List Sym) :
    run base (18*a+108)
      (boundary 4 false [S 2] (U 1 a ++ [S 1,S 1,S 5,S 1,S 1,S 5] ++ Y)) =
      some (boundary 4 false [S 2] (U 1 (a+6) ++ S 5::S 5::Y)) := by
  let L := U 3 (a+5) ++ [S 2]
  have h0 := onesToBR (a+2) (S 1::S 1::S 5::Y)
  have h1 := stepR base 1 3 false (S 1) (S 0) 1 (U 5 (a+5)) (S 1::S 5::Y) (by rfl)
  have h2 := dlToAR (a+5) (S 0::S 1::S 5::Y)
  have h3 := stepR base 0 3 true (S 0) (S 7) 3 L (S 1::S 5::Y) (by rfl)
  have h4 := stepR base 3 4 false (S 1) (S 1) 1 (S 7::L) (S 5::Y) (by rfl)
  have h5 := stepL base 4 4 true (S 7) (S 3) 1 L (S 1::S 5::Y) (by rfl)
  have h6 := stepR base 4 4 false (S 1) (S 5) 7 (S 3::L) (S 5::Y) (by rfl)
  have h7 := sweepL base 4 (S 3) (S 1) 3 (a+6) [S 2] (S 5::S 5::Y) (by rfl)
  simp only [L,U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,
    Bool.false_eq_true,ite_false,ite_true,rep_cons] at h0 h1 h2 h3 h4 h5 h6 h7
  have h := join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7
  simpa only [U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,
    rep_cons,show 9*(a+2)+26+1+(6*(a+5)+3)+3+1+1+7+(a+6)*3=18*a+108 by omega] using h

/-- The only variant-specific transition is AR1; all other exits are common. -/
theorem secondRound (M : Table) (ext : Extends M) (c : Nat)
    (hAR : blockExit M 0 true (S 1) = some ⟨c,3,true,S 6⟩)
    (a : Nat) (Y : List Sym) :
    run M (15*a+60+c)
      (boundary 4 false [S 2] (U 1 a ++ [S 5,S 5,S 1,S 1,S 5] ++ Y)) =
      some (boundary 4 false (S 2::(U 3 (a+4) ++ [S 2])) (S 5::S 5::Y)) := by
  let L := U 3 (a+4) ++ [S 2]
  have h0 := onesToBR a (S 5::S 1::S 1::S 5::Y)
  have h1 := stepR base 1 3 false (S 5) (S 4) 1 (U 5 (a+3)) (S 1::S 1::S 5::Y) (by rfl)
  have h2 := dlToAR (a+3) (S 4::S 1::S 1::S 5::Y)
  have h3 := stepR base 0 0 true (S 4) (S 3) 3 (U 3 (a+3) ++ [S 2]) (S 1::S 1::S 5::Y) (by rfl)
  have h4 := stepR M 0 3 true (S 1) (S 6) c L (S 1::S 5::Y) hAR
  have h5 := stepR base 3 4 false (S 1) (S 1) 1 (S 6::L) (S 5::Y) (by rfl)
  have h6 := stepL base 4 4 true (S 6) (S 2) 1 L (S 1::S 5::Y) (by rfl)
  have h7 := stepR base 4 4 false (S 1) (S 5) 7 (S 2::L) (S 5::Y) (by rfl)
  simp only [L,U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,
    Bool.false_eq_true,ite_false,ite_true] at h0 h1 h2 h3 h4 h5 h6 h7
  have h := join (join (join (join (join (join (join
    (run_ext M ext _ _ _ h0) (run_ext M ext _ _ _ h1))
    (run_ext M ext _ _ _ h2)) (run_ext M ext _ _ _ h3)) h4)
    (run_ext M ext _ _ _ h5)) (run_ext M ext _ _ _ h6)) (run_ext M ext _ _ _ h7)
  simpa only [U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,
    show 9*a+26+1+(6*(a+3)+3)+3+c+1+1+7=15*a+60+c by omega] using h

/-- Framed terminal seed: consumes precisely the two right 5s and two left 3s. -/
theorem seed55 (X Y : List Sym) :
    run base 69 (boundary 4 false (S 2::S 3::S 3::X) (S 5::S 5::Y)) =
      some (boundary 4 true (S 1::S 2::S 2::S 6::S 7::X) Y) := by
  simpa only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append] using
    Raw140Framed.execute_sound base true true 23 69
      ⟨4,false,[S 2,S 3,S 3],[S 5,S 5]⟩ ⟨4,true,[S 1,S 2,S 2,S 6,S 7],[]⟩ X Y (by decide +kernel)

/-- Uniform feedback from the marker-two EL section into the six-bank drain. -/
theorem front (M : Table) (ext : Extends M) (c : Nat)
    (hAR : blockExit M 0 true (S 1) = some ⟨c,3,true,S 6⟩)
    (a k : Nat) (s : Tail) :
    run M (33*a+327+c+45*k)
      (boundary 4 false [S 2] (U 1 a ++ trip115 (k+3) ++ tailWord s)) =
      some (Raw14037SixBank.F k 1 (a+8) s [S 2]) := by
  let Y := trip115 k ++ tailWord s
  let X := U 3 (a+8) ++ [S 2]
  have h0 := firstRound a (S 1::S 1::S 5::Y)
  have h1 := secondRound M ext c hAR (a+6) Y
  have h2 := seed55 X Y
  have h3 := Raw14037SixBank.erMany k (S 2::S 2::S 6::S 7::X) (tailWord s)
  simp only [Y,X,U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil,List.nil_append] at h0 h1 h2 h3
  have h := join (join (join (run_ext M ext _ _ _ h0) h1) (run_ext M ext _ _ _ h2)) (run_ext M ext _ _ _ h3)
  simpa only [Raw14037SixBank.F,trip115,U,List.replicate_succ,List.replicate_zero,List.cons_append,
    List.append_assoc,List.append_nil,List.nil_append,
    show 18*a+108+(15*(a+6)+60+c)+69+45*k=33*a+327+c+45*k by omega] using h

/-- The exceptional D231 return is not a new unbounded tape grammar.
    It feeds the existing F bank directly, for every sufficiently long A bank. -/
theorem feedback (M : Table) (ext : Extends M) (c : Nat)
    (hAR : blockExit M 0 true (S 1) = some ⟨c,3,true,S 6⟩)
    (a k q : Nat)
    (hq : (Raw14037DOdd.turn (a+3) .t542).1 +
      extra (Raw14037DOdd.turn (a+3) .t542).2 = q+3) :
    Reach M (boundary 3 false (U 6 (k+2) ++ [S 4]) (U 4 (a+1) ++ [S 2,S 3,S 1]))
      (Raw14037SixBank.F q 1 (a+k+15) (rho (Raw14037DOdd.turn (a+3) .t542).2) [S 2]) := by
  let t := Raw14037DOdd.turn (a+3) .t542
  let Y := trip115 t.1 ++ tailWord t.2
  have h0 := Raw14037D231.convert a k
  have h1 := Raw14037D231.exitOnes k (a+4) Y
  have h2 := Raw14037D231.collect k (a+4) t.1 t.2
  have h3 := Raw14037WordReturn.rotateSweep t.1 (a+k+6) t.2 [S 2]
  have he : a+4+k+2=a+k+6 := by omega
  rw [he] at h2
  have h4 := front M ext c hAR (a+k+7) q (rho t.2)
  have h3' : Reach base
      (boundary 4 true (S 1::(trip133 t.1 ++ U 3 (a+k+6) ++ [S 2])) (tailWord t.2))
      (boundary 4 false [S 2] (U 1 (a+k+7) ++ trip115 (q+3) ++ tailWord (rho t.2))) := by
    change t.1 + extra t.2 = q+3 at hq
    rw [hq] at h3
    simpa only [List.append_assoc,show a+k+6+1=a+k+7 by omega] using h3
  have h0' : Reach base
      (boundary 3 false (U 6 (k+2) ++ [S 4]) (U 4 (a+1) ++ [S 2,S 3,S 1]))
      (boundary 4 false (U 6 (k+1) ++ [S 4]) (U 1 (a+5) ++ Y)) := by
    simpa only [Y,t,List.append_assoc] using h0
  have h2' : Reach base
      (boundary 0 true (U 3 (k+1) ++ [S 2]) (S 0::S 5::(U 1 (a+4) ++ Y)))
      (boundary 4 true (S 1::(trip133 t.1 ++ U 3 (a+k+6) ++ [S 2])) (tailWord t.2)) := by
    simpa only [Y,List.append_assoc] using h2
  have h := Reach.trans (Reach.trans (Reach.trans h0' h1) h2') h3'
  simpa only [t,show a+k+7+8=a+k+15 by omega] using
    Reach.trans (Reach.ext ext h) ⟨_,h4⟩

#print axioms onesToBR
#print axioms dlToAR
#print axioms firstRound
#print axioms secondRound
#print axioms seed55
#print axioms front
#print axioms feedback
end Raw14037D231Return
