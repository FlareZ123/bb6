import Raw14042Counter
import Raw140Framed
import Raw140BLCD
namespace Raw140MixedCD
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double Raw140VariantTransfer Raw14042Counter
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] run boundary

def P (m : Nat) (X : List Sym) (W : List Bool) (s : Tail) : Prim :=
  boundary 4 true (S 2::S 7::X) (S 3::(U 2 m ++ S 5::S 4::(word W ++ tailWord s)))
def Q (m : Nat) (X : List Sym) (W : List Bool) (s : Tail) : Prim :=
  boundary 4 true (S 2::S 7::X) (S 3::(U 2 m ++ S 4::S 6::(word W ++ tailWord s)))

theorem prep54 (X Y : List Sym) : Reach base
    (boundary 4 true (S 2::X) (S 3::S 5::S 4::Y))
    (boundary 1 false X (S 2::S 2::S 4::S 6::Y)) := by
  refine ⟨34,?_⟩
  simpa only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append] using
    Raw140Framed.execute_sound base true true 12 34 ⟨4,true,[S 2],[S 3,S 5,S 4]⟩ ⟨1,false,[],[S 2,S 2,S 4,S 6]⟩ X Y (by decide +kernel)

theorem seed46 (X Y : List Sym) (hY : EvenStart Y) : Reach base
    (boundary 4 true (S 2::X) (S 3::S 4::S 6::Y))
    (boundary 2 true (S 4::S 5::S 2::S 6::X) Y) := by
  rcases hY with ⟨Z,h|h⟩ <;> subst Y
  · refine ⟨35,?_⟩
    simpa only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append] using
      Raw140Framed.execute_sound base true true 13 35 ⟨4,true,[S 2],[S 3,S 4,S 6,S 4]⟩ ⟨2,true,[S 4,S 5,S 2,S 6],[S 4]⟩ X Z (by decide +kernel)
  · refine ⟨35,?_⟩
    simpa only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append] using
      Raw140Framed.execute_sound base true true 13 35 ⟨4,true,[S 2],[S 3,S 4,S 6,S 6]⟩ ⟨2,true,[S 4,S 5,S 2,S 6],[S 6]⟩ X Z (by decide +kernel)

theorem end46 (X Y : List Sym) : Reach base
    (boundary 3 false (S 5::S 5::S 2::S 6::X) Y)
    (boundary 1 false X (S 2::S 5::S 4::S 4::Y)) := by
  refine ⟨12,?_⟩
  simpa only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append] using
    Raw140Framed.execute_sound base true true 4 12 ⟨3,false,[S 5,S 5,S 2,S 6],[]⟩ ⟨1,false,[],[S 2,S 5,S 4,S 4]⟩ X Y (by decide +kernel)

theorem prep46 (X : List Sym) (W : List Bool) (s : Tail) : Reach base
    (boundary 4 true (S 2::X) (S 3::S 4::S 6::(word W ++ tailWord s)))
    (boundary 1 false X (S 2::S 5::S 4::S 4::(word W ++ word (trips (carry s)) ++ tailWord (rho s)))) := by
  have h0 := seed46 X (word W ++ tailWord s) (word_tail_even W s)
  have h1 := bounce W s (S 5::S 2::S 6::X)
  have h2 := end46 X (word W ++ word (trips (carry s)) ++ tailWord (rho s))
  exact Reach.trans (Reach.trans h0 h1) h2

theorem stepP (m : Nat) (X : List Sym) (W : List Bool) (s : Tail) :
    Reach base (P m (S 3::X) W s) (Q (m+1) X W s) := by
  let Y := word W ++ tailWord s
  let Z := S 7::S 3::X
  have h0 := scanTwo m Z (S 5::S 4::Y)
  have h1 := prep54 (U 6 m ++ Z) Y
  have h2 := sweepL base 1 (S 6) (S 2) 3 m Z (S 2::S 2::S 4::S 6::Y) (by rfl)
  have h3 := Raw14042CounterLocal.finishStep X (U 2 m ++ S 4::S 6::Y)
  have h := Reach.trans (Reach.trans h0 h1) ⟨_,h2⟩
  rw [two_shift] at h
  simpa only [P,Q,Y,Z,U,List.replicate_succ,List.cons_append,List.append_assoc] using Reach.trans h ⟨_,h3⟩

theorem stepQ (m : Nat) (X : List Sym) (W : List Bool) (s : Tail) :
    Reach base (Q (m+1) (S 3::X) W s) (P (m+1) X (false::(W ++ trips (carry s))) (rho s)) := by
  let Y := word W ++ word (trips (carry s)) ++ tailWord (rho s)
  let Z := S 7::S 3::X
  have h0 := scanTwo (m+1) Z (S 4::S 6::(word W ++ tailWord s))
  have h1 := prep46 (U 6 (m+1) ++ Z) W s
  have h2 := sweepL base 1 (S 6) (S 2) 3 (m+1) Z (S 2::S 5::S 4::S 4::Y) (by rfl)
  have h3 := Raw14042CounterLocal.finishStep X (U 2 m ++ S 5::S 4::S 4::Y)
  have h := Reach.trans (Reach.trans h0 h1) ⟨_,h2⟩
  have hshift : U 2 (m+1) ++ S 2::S 5::S 4::S 4::Y = S 2::S 2::(U 2 m ++ S 5::S 4::S 4::Y) := by
    simp only [U,List.replicate_succ,List.cons_append,rep_cons]
  rw [hshift] at h
  simpa only [P,Q,Y,Z,U,List.replicate_succ,List.cons_append,List.append_assoc,word,word_append,ite_false,Bool.false_eq_true] using Reach.trans h ⟨_,h3⟩

theorem pair (m : Nat) (X : List Sym) (W : List Bool) (s : Tail) :
    Reach base (P m (S 3::S 3::X) W s) (P (m+1) X (false::(W ++ trips (carry s))) (rho s)) :=
  Reach.trans (stepP m (S 3::X) W s) (stepQ m X W s)

theorem iterate (k m : Nat) (X : List Sym) (W : List Bool) (s : Tail) :
    Reach base (P m (U 3 (2*k) ++ X) W s)
      (P (m+k) X (List.replicate k false ++ W ++ trips (Raw140Double.turn k s).1) (Raw140Double.turn k s).2) := by
  induction k generalizing m W s with
  | zero => simpa [U,Raw140Double.turn,trips] using Reach.refl base (P m X W s)
  | succ k ih =>
    have h0 := pair m (U 3 (2*k) ++ X) W s
    have h1 := ih (m+1) (false::(W ++ trips (carry s))) (rho s)
    have h := Reach.trans h0 h1
    rw [iter_word] at h
    simpa only [Raw140Double.turn,U,show 2*(k+1)=2*k+1+1 by omega,List.replicate_succ,List.cons_append,show m+1+k=m+(k+1) by omega] using h

/-- The exceptional 55 tail produces a standard D-bank seed after a fixed
    prefix. Only one old 6-block is inspected; the left frame is arbitrary. -/
theorem seed55 (X : List Sym) : Reach base
    (boundary 4 true (S 2::S 6::X) [S 3,S 5,S 5])
    (boundary 3 false X (U 4 8 ++ tailWord .s62)) := by
  refine ⟨673,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil,U,tailWord,List.replicate_succ,List.replicate_zero] using
    Raw140Framed.execute_sound base true false 241 673 ⟨4,true,[S 2,S 6],[S 3,S 5,S 5]⟩
      ⟨3,false,[],[S 4,S 4,S 4,S 4,S 4,S 4,S 4,S 4,S 6,S 2]⟩ X [] (by decide +kernel)

theorem scanThree (X Y : List Sym) : Reach base
    (boundary 4 true (S 2::X) (S 3::S 3::Y))
    (boundary 4 true (S 2::S 2::X) (S 3::Y)) := by
  refine ⟨7,?_⟩
  simpa only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append] using
    Raw140Framed.execute_sound base true true 3 7 ⟨4,true,[S 2],[S 3,S 3]⟩ ⟨4,true,[S 2,S 2],[S 3]⟩ X Y (by decide +kernel)

/-- The 55 exceptional exit turns a single-marked C word into the mixed
    alternating counter. Both runs may be arbitrarily large. -/
theorem enter55 (a b : Nat) (X : List Sym) : Reach base
    (boundary 4 true (S 2::S 7::S 3::X) (S 3::(U 2 (a+2)++S 3::(U 2 (b+1)++[S 5,S 5]))))
    (P (a+1) X (List.replicate (b+7) false ++ trips (Raw140Double.turn b .s62).1) (Raw140Double.turn b .s62).2) := by
  let Z := S 7::S 3::X
  have h0 := scanTwo (a+2) Z (S 3::(U 2 (b+1)++[S 5,S 5]))
  have h1 := scanThree (U 6 (a+2)++Z) (U 2 (b+1)++[S 5,S 5])
  have h2 := scanTwo (b+1) (S 2::(U 6 (a+2)++Z)) [S 5,S 5]
  have h3 := seed55 (U 6 b++S 2::(U 6 (a+2)++Z))
  have h4 := dIter b (S 2::(U 6 (a+2)++Z)) (List.replicate 8 false) .s62
  simp only [word_append,word_four,List.append_assoc,List.replicate_append_replicate,U] at h4
  let W := trips (Raw140Double.turn b .s62).1
  let s := (Raw140Double.turn b .s62).2
  let Y := U 4 (b+8)++word W++tailWord s
  have h5 := stepL base 3 1 false (S 2) (S 5) 3 (U 6 (a+2)++Z) Y (by rfl)
  have h6 := sweepL base 1 (S 6) (S 2) 3 (a+2) Z (S 5::Y) (by rfl)
  have h7 := Raw14042CounterLocal.finishStep X (U 2 a++S 5::Y)
  have h23 : Reach base _ _ := Reach.trans h2 (by simpa only [U,List.replicate_succ,List.cons_append] using h3)
  have h4' : Reach base (boundary 3 false (U 6 b++S 2::(U 6 (a+2)++Z)) (U 4 8++tailWord .s62))
      (boundary 3 false (S 2::(U 6 (a+2)++Z)) Y) := by
    simpa only [Y,W,s,U,List.append_assoc] using h4
  have h67 : Reach base (boundary 1 false (U 6 (a+2)++Z) (S 5::Y))
      (boundary 4 true (S 2::S 7::X) (S 3::S 2::(U 2 a++S 5::Y))) := by
    exact Reach.trans ⟨_,by simpa only [U,List.replicate_succ,List.cons_append] using h6⟩ ⟨_,h7⟩
  have h := Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans h0 h1) h23) h4') ⟨_,h5⟩) h67
  unfold P
  rw [word_append,word_four]
  simpa only [Z,Y,W,s,U,List.replicate_succ,List.cons_append,List.append_assoc] using h

/-- Raw P-return with arbitrary left frame. -/
theorem returnP (m : Nat) (X Y : List Sym) : Reach base
    (boundary 4 true (S 2::X) (S 3::(U 2 m++S 5::S 4::Y)))
    (boundary 1 false X (U 2 (m+2)++S 4::S 6::Y)) := by
  have h0 := scanTwo m X (S 5::S 4::Y)
  have h1 := prep54 (U 6 m++X) Y
  have h2 := sweepL base 1 (S 6) (S 2) 3 m X (S 2::S 2::S 4::S 6::Y) (by rfl)
  have h := Reach.trans (Reach.trans h0 h1) ⟨_,h2⟩
  simpa only [U,List.replicate_succ,List.cons_append,rep_cons] using h

/-- Raw Q-return with arbitrary left frame. -/
theorem returnQ (m : Nat) (X : List Sym) (W : List Bool) (s : Tail) : Reach base
    (boundary 4 true (S 2::X) (S 3::(U 2 m++S 4::S 6::(word W++tailWord s))))
    (boundary 1 false X (U 2 (m+1)++S 5::S 4::S 4::(word W++word (trips (carry s))++tailWord (rho s)))) := by
  have h0 := scanTwo m X (S 4::S 6::(word W++tailWord s))
  have h1 := prep46 (U 6 m++X) W s
  have h2 := sweepL base 1 (S 6) (S 2) 3 m X (S 2::S 5::S 4::S 4::(word W++word (trips (carry s))++tailWord (rho s))) (by rfl)
  simpa only [U,List.replicate_succ,List.cons_append,rep_cons] using Reach.trans (Reach.trans h0 h1) ⟨_,h2⟩

/-- At the blank delimiter an exhausted P-bank returns to BL, rotating
    the D suffix one final time. -/
theorem depleteP (m : Nat) (W : List Bool) (s : Tail) : Reach base
    (P m [S 2] W s)
    (boundary 1 false [] (U 2 (m+3)++S 5::S 4::S 4::(word W++word (trips (carry s))++tailWord (rho s)))) := by
  let Y := word W++tailWord s
  let Z := word W++word (trips (carry s))++tailWord (rho s)
  have h0 := returnP m [S 7,S 2] Y
  have h1 := Raw14042CounterLocal.finishZero (U 2 m++S 4::S 6::Y)
  have h01 : Reach base (P m [S 2] W s) (boundary 4 true [S 2,S 6] (S 3::(U 2 (m+1)++S 4::S 6::Y))) := by
    exact Reach.trans h0 ⟨_,by simpa only [Raw140VariantTransfer.Mbase,U,List.replicate_succ,List.cons_append] using h1⟩
  have h2 := returnQ (m+1) [S 6] W s
  have h3 := stepL base 1 1 false (S 6) (S 2) 3 [] (U 2 (m+2)++S 5::S 4::S 4::Z) (by rfl)
  simpa only [U,List.replicate_succ,List.cons_append,Bool.false_eq_true,ite_false,Z] using Reach.trans (Reach.trans h01 h2) ⟨_,h3⟩

/-- The other parity exits through BL with the 46 marker. -/
theorem depleteQ (m : Nat) (W : List Bool) (s : Tail) : Reach base
    (Q (m+1) [S 2] W s)
    (boundary 1 false [] (U 2 (m+4)++S 4::S 6::(word (false::(W++trips (carry s)))++tailWord (rho s)))) := by
  let Z := word W++word (trips (carry s))++tailWord (rho s)
  have h0 := returnQ (m+1) [S 7,S 2] W s
  have h1 := Raw14042CounterLocal.finishZero (U 2 m++S 5::S 4::S 4::Z)
  have h01 : Reach base (Q (m+1) [S 2] W s) (boundary 4 true [S 2,S 6] (S 3::(U 2 (m+1)++S 5::S 4::S 4::Z))) := by
    exact Reach.trans h0 ⟨_,by simpa only [Raw140VariantTransfer.Mbase,U,List.replicate_succ,List.cons_append] using h1⟩
  have h2 := returnP (m+1) [S 6] (S 4::Z)
  have h3 := stepL base 1 1 false (S 6) (S 2) 3 [] (U 2 (m+3)++S 4::S 6::S 4::Z) (by rfl)
  simpa only [U,List.replicate_succ,List.cons_append,Bool.false_eq_true,ite_false,Z,word,word_append,List.append_assoc] using Reach.trans (Reach.trans h01 h2) ⟨_,h3⟩

/-- The 46 exit with an odd two-bank admits a direct D-seed conversion. -/
theorem odd46 (m : Nat) (Y : List Sym) : Reach base
    (boundary 1 false [] (U 1 m++S 2::S 4::Y))
    (boundary 3 false [] (U 4 (m+3)++Y)) := by
  have h0 := stepL base 1 2 true (S 0) (S 4) 1 [] (U 1 m++S 2::S 4::Y) (by rfl)
  have h1 := sweepR base 2 (S 1) (S 6) 3 m [S 4] (S 2::S 4::Y) (by rfl)
  have h2 := stepR base 2 3 true (S 2) (S 6) 7 (U 6 m++[S 4]) (S 4::Y) (by rfl)
  have h3 := stepR base 3 1 false (S 4) (S 5) 1 (U 6 (m+1)++[S 4]) Y (by rfl)
  have h4 := sweepL base 1 (S 6) (S 2) 3 (m+1) [S 4] (S 5::Y) (by rfl)
  have h5 := stepL base 1 1 true (S 4) (S 5) 5 [] (U 2 (m+1)++S 5::Y) (by rfl)
  have h6 := sweepR base 1 (S 2) (S 5) 3 (m+1) [S 5] (S 5::Y) (by rfl)
  have h7 := stepR base 1 3 false (S 5) (S 4) 1 (U 5 (m+2)) Y (by rfl)
  have h8 := sweepL base 3 (S 5) (S 4) 3 (m+2) [] (S 4::Y) (by rfl)
  simp only [Szero,left_zero,ite_true,ite_false,Bool.false_eq_true] at h0 h2 h3 h5 h7
  have h23 := join (by simpa only [U,List.replicate_succ,List.cons_append] using h2) h3
  have h67 : run base ((m+1)*3+1) (boundary 1 true [S 5] (U 2 (m+1)++S 5::Y)) = some (boundary 3 false (U 5 (m+2)) (S 4::Y)) := join (by simpa only [U,List.replicate_succ',List.replicate_append_replicate,List.singleton_append] using h6) h7
  simp only [List.append_nil] at h8
  have h := join (join h0 h1) (join h23 (join h4 (join h5 (join h67 h8))))
  exact ⟨_,by simpa only [U,List.replicate_succ,List.cons_append,rep_cons,List.append_nil] using h⟩

/-- Exact second exceptional seed along the observed blank trajectory. The
    source connection through the preceding B/A high phases is separate. -/
def second55 : Prim := boundary 4 true (S 2::S 7::(U 3 502++[S 2]))
  (S 3::(U 2 68++S 3::(U 2 249++[S 5,S 5])))
def secondBR : Prim := boundary 1 true (U 5 1658) (word (trips 83)++tailWord .s64)

theorem second55_BR : Reach base second55 secondBR := by
  have h0 := enter55 66 248 (U 3 501++[S 2])
  have h0' : Reach base second55 (P 67 (U 3 501++[S 2]) (List.replicate 255 false++trips 41) .s6221) := h0
  have h1 := iterate 250 67 (S 3::[S 2]) (List.replicate 255 false++trips 41) .s6221
  have h1' : Reach base (P 67 (U 3 501++[S 2]) (List.replicate 255 false++trips 41) .s6221)
      (P 317 [S 3,S 2] (List.replicate 505 false++trips 83) .s62) := h1
  have h2 := stepP 317 [S 2] (List.replicate 505 false++trips 83) .s62
  have h3 := depleteQ 317 (List.replicate 505 false++trips 83) .s62
  have h3' : Reach base (Q 318 [S 2] (List.replicate 505 false++trips 83) .s62)
      (boundary 1 false [] (U 2 321++S 4::S 6::(U 4 506++word (trips 83)++tailWord .s64))) := h3
  let Y := word (trips 83)++tailWord .s64
  have h4 := Raw140BLConversion.convertTwos 160 0 (S 2::S 4::S 6::(U 4 506++Y))
  have h4' : Reach base (boundary 1 false [] (U 2 321++S 4::S 6::(U 4 506++Y)))
      (boundary 1 false [] (U 1 640++S 2::S 4::S 6::(U 4 506++Y))) := h4
  have h5 := odd46 640 (S 6::(U 4 506++Y))
  have h6 := eEven 253 643 Y
  exact Reach.trans h0' (Reach.trans h1' (Reach.trans h2 (Reach.trans h3' (Reach.trans h4' (Reach.trans h5 h6)))))

#print axioms second55_BR

#print axioms depleteP
#print axioms depleteQ
#print axioms odd46

#print axioms enter55
#print axioms prep54
#print axioms prep46
#print axioms iterate
end Raw140MixedCD
