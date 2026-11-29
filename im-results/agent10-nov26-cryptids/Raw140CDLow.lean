import Raw140BLCD
namespace Raw140CDLow
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double Raw140CDConversion
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] run boundary

theorem stepShift (k : Nat) (W V A : List Bool) {Y Z : List Sym}
    (hs : Start (word V++Y)) (h : Prepared (word V++Y) (word A++Z)) :
    Reach base (D (k+1) (W++V) Y) (D k (false::W++A) Z) := by
  rw [show (false::W++A) = (false::W)++A by rfl, shiftD (k+1) W V Y, shiftD k (false::W) A Z]
  exact stepD k W hs h

theorem p22232 : Prepared [S 2,S 2,S 2,S 3,S 2] [S 4,S 2,S 2,S 3,S 2] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 2,S 3,S 2]⟩ ⟨3,false,[S 5],[S 4,S 2,S 2,S 3,S 2]⟩ X [] (by decide +kernel)

theorem p2232 : Prepared [S 2,S 2,S 3,S 2] [S 4,S 2,S 3,S 2] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 3,S 2]⟩ ⟨3,false,[S 5],[S 4,S 2,S 3,S 2]⟩ X [] (by decide +kernel)

theorem p232 : Prepared [S 2,S 3,S 2] [S 4,S 4,S 0,S 5] := by
  intro X
  refine ⟨81,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 27 81 ⟨2,true,[S 4],[S 2,S 3,S 2]⟩ ⟨3,false,[S 5],[S 4,S 4,S 0,S 5]⟩ X [] (by decide +kernel)

theorem p405 : Prepared [S 4,S 0,S 5] [S 2,S 5,S 4,S 2] := by
  intro X
  refine ⟨61,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 21 61 ⟨2,true,[S 4],[S 4,S 0,S 5]⟩ ⟨3,false,[S 5],[S 2,S 5,S 4,S 2]⟩ X [] (by decide +kernel)

theorem p2542 : Prepared [S 2,S 5,S 4,S 2] [S 4,S 4,S 6,S 2] := by
  intro X
  refine ⟨33,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 11 33 ⟨2,true,[S 4],[S 2,S 5,S 4,S 2]⟩ ⟨3,false,[S 5],[S 4,S 4,S 6,S 2]⟩ X [] (by decide +kernel)

theorem p222315 : Prepared [S 2,S 2,S 2,S 3,S 1,S 5] [S 4,S 2,S 2,S 3,S 1,S 5] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 2,S 3,S 1,S 5]⟩ ⟨3,false,[S 5],[S 4,S 2,S 2,S 3,S 1,S 5]⟩ X [] (by decide +kernel)

theorem p22315 : Prepared [S 2,S 2,S 3,S 1,S 5] [S 4,S 2,S 3,S 1,S 5] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 3,S 1,S 5]⟩ ⟨3,false,[S 5],[S 4,S 2,S 3,S 1,S 5]⟩ X [] (by decide +kernel)

theorem p2315 : Prepared [S 2,S 3,S 1,S 5] [S 4,S 4,S 4,S 4] := by
  intro X
  refine ⟨65,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 21 65 ⟨2,true,[S 4],[S 2,S 3,S 1,S 5]⟩ ⟨3,false,[S 5],[S 4,S 4,S 4,S 4]⟩ X [] (by decide +kernel)

theorem p4 : Prepared [S 4] [S 2,S 2,S 1] := by
  intro X
  refine ⟨45,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 15 45 ⟨2,true,[S 4],[S 4]⟩ ⟨3,false,[S 5],[S 2,S 2,S 1]⟩ X [] (by decide +kernel)

theorem p221 : Prepared [S 2,S 2,S 1] [S 4,S 2,S 1] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 1]⟩ ⟨3,false,[S 5],[S 4,S 2,S 1]⟩ X [] (by decide +kernel)

theorem p21 : Prepared [S 2,S 1] [S 0,S 5] := by
  intro X
  refine ⟨25,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 25 ⟨2,true,[S 4],[S 2,S 1]⟩ ⟨3,false,[S 5],[S 0,S 5]⟩ X [] (by decide +kernel)

theorem p222325 : Prepared [S 2,S 2,S 2,S 3,S 2,S 5] [S 4,S 2,S 2,S 3,S 2,S 5] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 2,S 3,S 2,S 5]⟩ ⟨3,false,[S 5],[S 4,S 2,S 2,S 3,S 2,S 5]⟩ X [] (by decide +kernel)

theorem p22325 : Prepared [S 2,S 2,S 3,S 2,S 5] [S 4,S 2,S 3,S 2,S 5] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 3,S 2,S 5]⟩ ⟨3,false,[S 5],[S 4,S 2,S 3,S 2,S 5]⟩ X [] (by decide +kernel)

theorem p2325 : Prepared [S 2,S 3,S 2,S 5] [S 4,S 4,S 4,S 2,S 2,S 1] := by
  intro X
  refine ⟨109,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 37 109 ⟨2,true,[S 4],[S 2,S 3,S 2,S 5]⟩ ⟨3,false,[S 5],[S 4,S 4,S 4,S 2,S 2,S 1]⟩ X [] (by decide +kernel)

theorem p2223242 : Prepared [S 2,S 2,S 2,S 3,S 2,S 4,S 2] [S 4,S 2,S 2,S 3,S 2,S 4,S 2] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 2,S 3,S 2,S 4,S 2]⟩ ⟨3,false,[S 5],[S 4,S 2,S 2,S 3,S 2,S 4,S 2]⟩ X [] (by decide +kernel)

theorem p223242 : Prepared [S 2,S 2,S 3,S 2,S 4,S 2] [S 4,S 2,S 3,S 2,S 4,S 2] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 3,S 2,S 4,S 2]⟩ ⟨3,false,[S 5],[S 4,S 2,S 3,S 2,S 4,S 2]⟩ X [] (by decide +kernel)

theorem p23242 : Prepared [S 2,S 3,S 2,S 4,S 2] [S 4,S 4,S 4,S 2,S 2,S 1] := by
  intro X
  refine ⟨97,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 33 97 ⟨2,true,[S 4],[S 2,S 3,S 2,S 4,S 2]⟩ ⟨3,false,[S 5],[S 4,S 4,S 4,S 2,S 2,S 1]⟩ X [] (by decide +kernel)

theorem p22235221 : Prepared [S 2,S 2,S 2,S 3,S 5,S 2,S 2,S 1] [S 4,S 2,S 2,S 3,S 5,S 2,S 2,S 1] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 2,S 3,S 5,S 2,S 2,S 1]⟩ ⟨3,false,[S 5],[S 4,S 2,S 2,S 3,S 5,S 2,S 2,S 1]⟩ X [] (by decide +kernel)

theorem p2235221 : Prepared [S 2,S 2,S 3,S 5,S 2,S 2,S 1] [S 4,S 2,S 3,S 5,S 2,S 2,S 1] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 3,S 5,S 2,S 2,S 1]⟩ ⟨3,false,[S 5],[S 4,S 2,S 3,S 5,S 2,S 2,S 1]⟩ X [] (by decide +kernel)

theorem p235221 : Prepared [S 2,S 3,S 5,S 2,S 2,S 1] [S 4,S 4,S 4,S 4,S 2,S 1] := by
  intro X
  refine ⟨81,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 27 81 ⟨2,true,[S 4],[S 2,S 3,S 5,S 2,S 2,S 1]⟩ ⟨3,false,[S 5],[S 4,S 4,S 4,S 4,S 2,S 1]⟩ X [] (by decide +kernel)

theorem p22232231 : Prepared [S 2,S 2,S 2,S 3,S 2,S 2,S 3,S 1] [S 4,S 2,S 2,S 3,S 2,S 2,S 3,S 1] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 2,S 3,S 2,S 2,S 3,S 1]⟩ ⟨3,false,[S 5],[S 4,S 2,S 2,S 3,S 2,S 2,S 3,S 1]⟩ X [] (by decide +kernel)

theorem p2232231 : Prepared [S 2,S 2,S 3,S 2,S 2,S 3,S 1] [S 4,S 2,S 3,S 2,S 2,S 3,S 1] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 3,S 2,S 2,S 3,S 1]⟩ ⟨3,false,[S 5],[S 4,S 2,S 3,S 2,S 2,S 3,S 1]⟩ X [] (by decide +kernel)

theorem p232231 : Prepared [S 2,S 3,S 2,S 2,S 3,S 1] [S 4,S 4,S 4,S 4,S 2,S 2] := by
  intro X
  refine ⟨137,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 47 137 ⟨2,true,[S 4],[S 2,S 3,S 2,S 2,S 3,S 1]⟩ ⟨3,false,[S 5],[S 4,S 4,S 4,S 4,S 2,S 2]⟩ X [] (by decide +kernel)

theorem p22 : Prepared [S 2,S 2] [S 4,S 2] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2]⟩ ⟨3,false,[S 5],[S 4,S 2]⟩ X [] (by decide +kernel)

theorem p2 : Prepared [S 2] [S 4] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2]⟩ ⟨3,false,[S 5],[S 4]⟩ X [] (by decide +kernel)

theorem p222322315 : Prepared [S 2,S 2,S 2,S 3,S 2,S 2,S 3,S 1,S 5] [S 4,S 2,S 2,S 3,S 2,S 2,S 3,S 1,S 5] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 2,S 3,S 2,S 2,S 3,S 1,S 5]⟩ ⟨3,false,[S 5],[S 4,S 2,S 2,S 3,S 2,S 2,S 3,S 1,S 5]⟩ X [] (by decide +kernel)

theorem p22322315 : Prepared [S 2,S 2,S 3,S 2,S 2,S 3,S 1,S 5] [S 4,S 2,S 3,S 2,S 2,S 3,S 1,S 5] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 3,S 2,S 2,S 3,S 1,S 5]⟩ ⟨3,false,[S 5],[S 4,S 2,S 3,S 2,S 2,S 3,S 1,S 5]⟩ X [] (by decide +kernel)

theorem p2322315 : Prepared [S 2,S 3,S 2,S 2,S 3,S 1,S 5] [S 4,S 4,S 4,S 4,S 2,S 2,S 5] := by
  intro X
  refine ⟨137,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 47 137 ⟨2,true,[S 4],[S 2,S 3,S 2,S 2,S 3,S 1,S 5]⟩ ⟨3,false,[S 5],[S 4,S 4,S 4,S 4,S 2,S 2,S 5]⟩ X [] (by decide +kernel)

theorem p225 : Prepared [S 2,S 2,S 5] [S 4,S 2,S 5] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 5]⟩ ⟨3,false,[S 5],[S 4,S 2,S 5]⟩ X [] (by decide +kernel)

theorem p25 : Prepared [S 2,S 5] [S 4,S 4,S 2] := by
  intro X
  refine ⟨33,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 11 33 ⟨2,true,[S 4],[S 2,S 5]⟩ ⟨3,false,[S 5],[S 4,S 4,S 2]⟩ X [] (by decide +kernel)

theorem p222322325 : Prepared [S 2,S 2,S 2,S 3,S 2,S 2,S 3,S 2,S 5] [S 4,S 2,S 2,S 3,S 2,S 2,S 3,S 2,S 5] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 2,S 3,S 2,S 2,S 3,S 2,S 5]⟩ ⟨3,false,[S 5],[S 4,S 2,S 2,S 3,S 2,S 2,S 3,S 2,S 5]⟩ X [] (by decide +kernel)

theorem p22322325 : Prepared [S 2,S 2,S 3,S 2,S 2,S 3,S 2,S 5] [S 4,S 2,S 3,S 2,S 2,S 3,S 2,S 5] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 3,S 2,S 2,S 3,S 2,S 5]⟩ ⟨3,false,[S 5],[S 4,S 2,S 3,S 2,S 2,S 3,S 2,S 5]⟩ X [] (by decide +kernel)

theorem p2322325 : Prepared [S 2,S 3,S 2,S 2,S 3,S 2,S 5] [S 4,S 4,S 4,S 4,S 2,S 2,S 4,S 2] := by
  intro X
  refine ⟨161,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 57 161 ⟨2,true,[S 4],[S 2,S 3,S 2,S 2,S 3,S 2,S 5]⟩ ⟨3,false,[S 5],[S 4,S 4,S 4,S 4,S 2,S 2,S 4,S 2]⟩ X [] (by decide +kernel)

theorem p2242 : Prepared [S 2,S 2,S 4,S 2] [S 4,S 2,S 4,S 2] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 2,S 4,S 2]⟩ ⟨3,false,[S 5],[S 4,S 2,S 4,S 2]⟩ X [] (by decide +kernel)

theorem p242 : Prepared [S 2,S 4,S 2] [S 4,S 4,S 2] := by
  intro X
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 7 23 ⟨2,true,[S 4],[S 2,S 4,S 2]⟩ ⟨3,false,[S 5],[S 4,S 4,S 2]⟩ X [] (by decide +kernel)

theorem low0_32 (k : Nat) (W : List Bool) :
    Reach base (D (k+5) W [S 2,S 2,S 2,S 3,S 2]) (D k (false::false::false::false::false::(W++[false,false,false,false,false])) (tailWord .s62)) := by
  have h0 : Reach base (D (k+5) ((W++[])) [S 2,S 2,S 2,S 3,S 2]) (D (k+4) (false::(W++[false])) [S 2,S 2,S 3,S 2]) := by
    have e := stepShift (k+4) ((W++[])) [] [false] (Y:=[S 2,S 2,S 2,S 3,S 2]) (Z:=[S 2,S 2,S 3,S 2]) (by exact ⟨_,Or.inl rfl⟩) p22232
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+4)+1=(k+5) by omega] using e
  have h1 : Reach base (D (k+4) (false::(W++[false])) [S 2,S 2,S 3,S 2]) (D (k+3) (false::false::(W++[false,false])) [S 2,S 3,S 2]) := by
    have e := stepShift (k+3) (false::(W++[false])) [] [false] (Y:=[S 2,S 2,S 3,S 2]) (Z:=[S 2,S 3,S 2]) (by exact ⟨_,Or.inl rfl⟩) p2232
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+3)+1=(k+4) by omega] using e
  have h2 : Reach base (D (k+3) (false::false::(W++[false,false])) [S 2,S 3,S 2]) (D (k+2) (false::false::false::(W++[false,false,false,false])) [S 0,S 5]) := by
    have e := stepShift (k+2) (false::false::(W++[false,false])) [] [false,false] (Y:=[S 2,S 3,S 2]) (Z:=[S 0,S 5]) (by exact ⟨_,Or.inl rfl⟩) p232
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+2)+1=(k+3) by omega] using e
  have h3 : Reach base (D (k+2) (false::false::false::(W++[false,false,false,false])) [S 0,S 5]) (D (k+1) (false::false::false::false::(W++[false,false,false])) [S 2,S 5,S 4,S 2]) := by
    have e := stepShift (k+1) (false::false::false::(W++[false,false,false])) [false] [] (Y:=[S 0,S 5]) (Z:=[S 2,S 5,S 4,S 2]) (by exact ⟨_,Or.inr (Or.inl rfl)⟩) p405
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+1)+1=(k+2) by omega] using e
  have h4 : Reach base (D (k+1) (false::false::false::false::(W++[false,false,false])) [S 2,S 5,S 4,S 2]) (D k (false::false::false::false::false::(W++[false,false,false,false,false])) [S 6,S 2]) := by
    have e := stepShift k (false::false::false::false::(W++[false,false,false])) [] [false,false] (Y:=[S 2,S 5,S 4,S 2]) (Z:=[S 6,S 2]) (by exact ⟨_,Or.inl rfl⟩) p2542
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show k+1=(k+1) by omega] using e
  simpa only [List.append_nil,tailWord] using (Reach.trans h0 (Reach.trans h1 (Reach.trans h2 (Reach.trans h3 (h4)))))
#print axioms low0_32

theorem low0_315 (k : Nat) (W : List Bool) :
    Reach base (D (k+8) W [S 2,S 2,S 2,S 3,S 1,S 5]) (D k (false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false])) (tailWord .s62)) := by
  have h0 : Reach base (D (k+8) ((W++[])) [S 2,S 2,S 2,S 3,S 1,S 5]) (D (k+7) (false::(W++[false])) [S 2,S 2,S 3,S 1,S 5]) := by
    have e := stepShift (k+7) ((W++[])) [] [false] (Y:=[S 2,S 2,S 2,S 3,S 1,S 5]) (Z:=[S 2,S 2,S 3,S 1,S 5]) (by exact ⟨_,Or.inl rfl⟩) p222315
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+7)+1=(k+8) by omega] using e
  have h1 : Reach base (D (k+7) (false::(W++[false])) [S 2,S 2,S 3,S 1,S 5]) (D (k+6) (false::false::(W++[false,false])) [S 2,S 3,S 1,S 5]) := by
    have e := stepShift (k+6) (false::(W++[false])) [] [false] (Y:=[S 2,S 2,S 3,S 1,S 5]) (Z:=[S 2,S 3,S 1,S 5]) (by exact ⟨_,Or.inl rfl⟩) p22315
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+6)+1=(k+7) by omega] using e
  have h2 : Reach base (D (k+6) (false::false::(W++[false,false])) [S 2,S 3,S 1,S 5]) (D (k+5) (false::false::false::(W++[false,false,false,false,false,false])) []) := by
    have e := stepShift (k+5) (false::false::(W++[false,false])) [] [false,false,false,false] (Y:=[S 2,S 3,S 1,S 5]) (Z:=[]) (by exact ⟨_,Or.inl rfl⟩) p2315
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+5)+1=(k+6) by omega] using e
  have h3 : Reach base (D (k+5) (false::false::false::(W++[false,false,false,false,false,false])) []) (D (k+4) (false::false::false::false::(W++[false,false,false,false,false])) [S 2,S 2,S 1]) := by
    have e := stepShift (k+4) (false::false::false::(W++[false,false,false,false,false])) [false] [] (Y:=[]) (Z:=[S 2,S 2,S 1]) (by exact ⟨_,Or.inr (Or.inl rfl)⟩) p4
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+4)+1=(k+5) by omega] using e
  have h4 : Reach base (D (k+4) (false::false::false::false::(W++[false,false,false,false,false])) [S 2,S 2,S 1]) (D (k+3) (false::false::false::false::false::(W++[false,false,false,false,false,false])) [S 2,S 1]) := by
    have e := stepShift (k+3) (false::false::false::false::(W++[false,false,false,false,false])) [] [false] (Y:=[S 2,S 2,S 1]) (Z:=[S 2,S 1]) (by exact ⟨_,Or.inl rfl⟩) p221
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+3)+1=(k+4) by omega] using e
  have h5 : Reach base (D (k+3) (false::false::false::false::false::(W++[false,false,false,false,false,false])) [S 2,S 1]) (D (k+2) (false::false::false::false::false::false::(W++[false,false,false,false,false,false])) [S 0,S 5]) := by
    have e := stepShift (k+2) (false::false::false::false::false::(W++[false,false,false,false,false,false])) [] [] (Y:=[S 2,S 1]) (Z:=[S 0,S 5]) (by exact ⟨_,Or.inl rfl⟩) p21
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+2)+1=(k+3) by omega] using e
  have h6 : Reach base (D (k+2) (false::false::false::false::false::false::(W++[false,false,false,false,false,false])) [S 0,S 5]) (D (k+1) (false::false::false::false::false::false::false::(W++[false,false,false,false,false])) [S 2,S 5,S 4,S 2]) := by
    have e := stepShift (k+1) (false::false::false::false::false::false::(W++[false,false,false,false,false])) [false] [] (Y:=[S 0,S 5]) (Z:=[S 2,S 5,S 4,S 2]) (by exact ⟨_,Or.inr (Or.inl rfl)⟩) p405
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+1)+1=(k+2) by omega] using e
  have h7 : Reach base (D (k+1) (false::false::false::false::false::false::false::(W++[false,false,false,false,false])) [S 2,S 5,S 4,S 2]) (D k (false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false])) [S 6,S 2]) := by
    have e := stepShift k (false::false::false::false::false::false::false::(W++[false,false,false,false,false])) [] [false,false] (Y:=[S 2,S 5,S 4,S 2]) (Z:=[S 6,S 2]) (by exact ⟨_,Or.inl rfl⟩) p2542
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show k+1=(k+1) by omega] using e
  simpa only [List.append_nil,tailWord] using (Reach.trans h0 (Reach.trans h1 (Reach.trans h2 (Reach.trans h3 (Reach.trans h4 (Reach.trans h5 (Reach.trans h6 (h7))))))))
#print axioms low0_315

theorem low0_325 (k : Nat) (W : List Bool) :
    Reach base (D (k+7) W [S 2,S 2,S 2,S 3,S 2,S 5]) (D k (false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false])) (tailWord .s62)) := by
  have h0 : Reach base (D (k+7) ((W++[])) [S 2,S 2,S 2,S 3,S 2,S 5]) (D (k+6) (false::(W++[false])) [S 2,S 2,S 3,S 2,S 5]) := by
    have e := stepShift (k+6) ((W++[])) [] [false] (Y:=[S 2,S 2,S 2,S 3,S 2,S 5]) (Z:=[S 2,S 2,S 3,S 2,S 5]) (by exact ⟨_,Or.inl rfl⟩) p222325
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+6)+1=(k+7) by omega] using e
  have h1 : Reach base (D (k+6) (false::(W++[false])) [S 2,S 2,S 3,S 2,S 5]) (D (k+5) (false::false::(W++[false,false])) [S 2,S 3,S 2,S 5]) := by
    have e := stepShift (k+5) (false::(W++[false])) [] [false] (Y:=[S 2,S 2,S 3,S 2,S 5]) (Z:=[S 2,S 3,S 2,S 5]) (by exact ⟨_,Or.inl rfl⟩) p22325
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+5)+1=(k+6) by omega] using e
  have h2 : Reach base (D (k+5) (false::false::(W++[false,false])) [S 2,S 3,S 2,S 5]) (D (k+4) (false::false::false::(W++[false,false,false,false,false])) [S 2,S 2,S 1]) := by
    have e := stepShift (k+4) (false::false::(W++[false,false])) [] [false,false,false] (Y:=[S 2,S 3,S 2,S 5]) (Z:=[S 2,S 2,S 1]) (by exact ⟨_,Or.inl rfl⟩) p2325
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+4)+1=(k+5) by omega] using e
  have h3 : Reach base (D (k+4) (false::false::false::(W++[false,false,false,false,false])) [S 2,S 2,S 1]) (D (k+3) (false::false::false::false::(W++[false,false,false,false,false,false])) [S 2,S 1]) := by
    have e := stepShift (k+3) (false::false::false::(W++[false,false,false,false,false])) [] [false] (Y:=[S 2,S 2,S 1]) (Z:=[S 2,S 1]) (by exact ⟨_,Or.inl rfl⟩) p221
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+3)+1=(k+4) by omega] using e
  have h4 : Reach base (D (k+3) (false::false::false::false::(W++[false,false,false,false,false,false])) [S 2,S 1]) (D (k+2) (false::false::false::false::false::(W++[false,false,false,false,false,false])) [S 0,S 5]) := by
    have e := stepShift (k+2) (false::false::false::false::(W++[false,false,false,false,false,false])) [] [] (Y:=[S 2,S 1]) (Z:=[S 0,S 5]) (by exact ⟨_,Or.inl rfl⟩) p21
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+2)+1=(k+3) by omega] using e
  have h5 : Reach base (D (k+2) (false::false::false::false::false::(W++[false,false,false,false,false,false])) [S 0,S 5]) (D (k+1) (false::false::false::false::false::false::(W++[false,false,false,false,false])) [S 2,S 5,S 4,S 2]) := by
    have e := stepShift (k+1) (false::false::false::false::false::(W++[false,false,false,false,false])) [false] [] (Y:=[S 0,S 5]) (Z:=[S 2,S 5,S 4,S 2]) (by exact ⟨_,Or.inr (Or.inl rfl)⟩) p405
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+1)+1=(k+2) by omega] using e
  have h6 : Reach base (D (k+1) (false::false::false::false::false::false::(W++[false,false,false,false,false])) [S 2,S 5,S 4,S 2]) (D k (false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false])) [S 6,S 2]) := by
    have e := stepShift k (false::false::false::false::false::false::(W++[false,false,false,false,false])) [] [false,false] (Y:=[S 2,S 5,S 4,S 2]) (Z:=[S 6,S 2]) (by exact ⟨_,Or.inl rfl⟩) p2542
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show k+1=(k+1) by omega] using e
  simpa only [List.append_nil,tailWord] using (Reach.trans h0 (Reach.trans h1 (Reach.trans h2 (Reach.trans h3 (Reach.trans h4 (Reach.trans h5 (h6)))))))
#print axioms low0_325

theorem low0_3242 (k : Nat) (W : List Bool) :
    Reach base (D (k+7) W [S 2,S 2,S 2,S 3,S 2,S 4,S 2]) (D k (false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false])) (tailWord .s62)) := by
  have h0 : Reach base (D (k+7) ((W++[])) [S 2,S 2,S 2,S 3,S 2,S 4,S 2]) (D (k+6) (false::(W++[false])) [S 2,S 2,S 3,S 2,S 4,S 2]) := by
    have e := stepShift (k+6) ((W++[])) [] [false] (Y:=[S 2,S 2,S 2,S 3,S 2,S 4,S 2]) (Z:=[S 2,S 2,S 3,S 2,S 4,S 2]) (by exact ⟨_,Or.inl rfl⟩) p2223242
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+6)+1=(k+7) by omega] using e
  have h1 : Reach base (D (k+6) (false::(W++[false])) [S 2,S 2,S 3,S 2,S 4,S 2]) (D (k+5) (false::false::(W++[false,false])) [S 2,S 3,S 2,S 4,S 2]) := by
    have e := stepShift (k+5) (false::(W++[false])) [] [false] (Y:=[S 2,S 2,S 3,S 2,S 4,S 2]) (Z:=[S 2,S 3,S 2,S 4,S 2]) (by exact ⟨_,Or.inl rfl⟩) p223242
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+5)+1=(k+6) by omega] using e
  have h2 : Reach base (D (k+5) (false::false::(W++[false,false])) [S 2,S 3,S 2,S 4,S 2]) (D (k+4) (false::false::false::(W++[false,false,false,false,false])) [S 2,S 2,S 1]) := by
    have e := stepShift (k+4) (false::false::(W++[false,false])) [] [false,false,false] (Y:=[S 2,S 3,S 2,S 4,S 2]) (Z:=[S 2,S 2,S 1]) (by exact ⟨_,Or.inl rfl⟩) p23242
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+4)+1=(k+5) by omega] using e
  have h3 : Reach base (D (k+4) (false::false::false::(W++[false,false,false,false,false])) [S 2,S 2,S 1]) (D (k+3) (false::false::false::false::(W++[false,false,false,false,false,false])) [S 2,S 1]) := by
    have e := stepShift (k+3) (false::false::false::(W++[false,false,false,false,false])) [] [false] (Y:=[S 2,S 2,S 1]) (Z:=[S 2,S 1]) (by exact ⟨_,Or.inl rfl⟩) p221
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+3)+1=(k+4) by omega] using e
  have h4 : Reach base (D (k+3) (false::false::false::false::(W++[false,false,false,false,false,false])) [S 2,S 1]) (D (k+2) (false::false::false::false::false::(W++[false,false,false,false,false,false])) [S 0,S 5]) := by
    have e := stepShift (k+2) (false::false::false::false::(W++[false,false,false,false,false,false])) [] [] (Y:=[S 2,S 1]) (Z:=[S 0,S 5]) (by exact ⟨_,Or.inl rfl⟩) p21
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+2)+1=(k+3) by omega] using e
  have h5 : Reach base (D (k+2) (false::false::false::false::false::(W++[false,false,false,false,false,false])) [S 0,S 5]) (D (k+1) (false::false::false::false::false::false::(W++[false,false,false,false,false])) [S 2,S 5,S 4,S 2]) := by
    have e := stepShift (k+1) (false::false::false::false::false::(W++[false,false,false,false,false])) [false] [] (Y:=[S 0,S 5]) (Z:=[S 2,S 5,S 4,S 2]) (by exact ⟨_,Or.inr (Or.inl rfl)⟩) p405
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+1)+1=(k+2) by omega] using e
  have h6 : Reach base (D (k+1) (false::false::false::false::false::false::(W++[false,false,false,false,false])) [S 2,S 5,S 4,S 2]) (D k (false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false])) [S 6,S 2]) := by
    have e := stepShift k (false::false::false::false::false::false::(W++[false,false,false,false,false])) [] [false,false] (Y:=[S 2,S 5,S 4,S 2]) (Z:=[S 6,S 2]) (by exact ⟨_,Or.inl rfl⟩) p2542
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show k+1=(k+1) by omega] using e
  simpa only [List.append_nil,tailWord] using (Reach.trans h0 (Reach.trans h1 (Reach.trans h2 (Reach.trans h3 (Reach.trans h4 (Reach.trans h5 (h6)))))))
#print axioms low0_3242

theorem low0_35221 (k : Nat) (W : List Bool) :
    Reach base (D (k+6) W [S 2,S 2,S 2,S 3,S 5,S 2,S 2,S 1]) (D k (false::false::false::false::false::false::(W++[false,false,false,false,false,false,false])) (tailWord .s62)) := by
  have h0 : Reach base (D (k+6) ((W++[])) [S 2,S 2,S 2,S 3,S 5,S 2,S 2,S 1]) (D (k+5) (false::(W++[false])) [S 2,S 2,S 3,S 5,S 2,S 2,S 1]) := by
    have e := stepShift (k+5) ((W++[])) [] [false] (Y:=[S 2,S 2,S 2,S 3,S 5,S 2,S 2,S 1]) (Z:=[S 2,S 2,S 3,S 5,S 2,S 2,S 1]) (by exact ⟨_,Or.inl rfl⟩) p22235221
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+5)+1=(k+6) by omega] using e
  have h1 : Reach base (D (k+5) (false::(W++[false])) [S 2,S 2,S 3,S 5,S 2,S 2,S 1]) (D (k+4) (false::false::(W++[false,false])) [S 2,S 3,S 5,S 2,S 2,S 1]) := by
    have e := stepShift (k+4) (false::(W++[false])) [] [false] (Y:=[S 2,S 2,S 3,S 5,S 2,S 2,S 1]) (Z:=[S 2,S 3,S 5,S 2,S 2,S 1]) (by exact ⟨_,Or.inl rfl⟩) p2235221
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+4)+1=(k+5) by omega] using e
  have h2 : Reach base (D (k+4) (false::false::(W++[false,false])) [S 2,S 3,S 5,S 2,S 2,S 1]) (D (k+3) (false::false::false::(W++[false,false,false,false,false,false])) [S 2,S 1]) := by
    have e := stepShift (k+3) (false::false::(W++[false,false])) [] [false,false,false,false] (Y:=[S 2,S 3,S 5,S 2,S 2,S 1]) (Z:=[S 2,S 1]) (by exact ⟨_,Or.inl rfl⟩) p235221
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+3)+1=(k+4) by omega] using e
  have h3 : Reach base (D (k+3) (false::false::false::(W++[false,false,false,false,false,false])) [S 2,S 1]) (D (k+2) (false::false::false::false::(W++[false,false,false,false,false,false])) [S 0,S 5]) := by
    have e := stepShift (k+2) (false::false::false::(W++[false,false,false,false,false,false])) [] [] (Y:=[S 2,S 1]) (Z:=[S 0,S 5]) (by exact ⟨_,Or.inl rfl⟩) p21
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+2)+1=(k+3) by omega] using e
  have h4 : Reach base (D (k+2) (false::false::false::false::(W++[false,false,false,false,false,false])) [S 0,S 5]) (D (k+1) (false::false::false::false::false::(W++[false,false,false,false,false])) [S 2,S 5,S 4,S 2]) := by
    have e := stepShift (k+1) (false::false::false::false::(W++[false,false,false,false,false])) [false] [] (Y:=[S 0,S 5]) (Z:=[S 2,S 5,S 4,S 2]) (by exact ⟨_,Or.inr (Or.inl rfl)⟩) p405
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+1)+1=(k+2) by omega] using e
  have h5 : Reach base (D (k+1) (false::false::false::false::false::(W++[false,false,false,false,false])) [S 2,S 5,S 4,S 2]) (D k (false::false::false::false::false::false::(W++[false,false,false,false,false,false,false])) [S 6,S 2]) := by
    have e := stepShift k (false::false::false::false::false::(W++[false,false,false,false,false])) [] [false,false] (Y:=[S 2,S 5,S 4,S 2]) (Z:=[S 6,S 2]) (by exact ⟨_,Or.inl rfl⟩) p2542
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show k+1=(k+1) by omega] using e
  simpa only [List.append_nil,tailWord] using (Reach.trans h0 (Reach.trans h1 (Reach.trans h2 (Reach.trans h3 (Reach.trans h4 (h5))))))
#print axioms low0_35221

theorem low1_31 (k : Nat) (W : List Bool) :
    Reach base (D (k+10) W [S 2,S 2,S 2,S 3,S 2,S 2,S 3,S 1]) (D k (false::false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) (tailWord .s62)) := by
  have h0 : Reach base (D (k+10) ((W++[])) [S 2,S 2,S 2,S 3,S 2,S 2,S 3,S 1]) (D (k+9) (false::(W++[false])) [S 2,S 2,S 3,S 2,S 2,S 3,S 1]) := by
    have e := stepShift (k+9) ((W++[])) [] [false] (Y:=[S 2,S 2,S 2,S 3,S 2,S 2,S 3,S 1]) (Z:=[S 2,S 2,S 3,S 2,S 2,S 3,S 1]) (by exact ⟨_,Or.inl rfl⟩) p22232231
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+9)+1=(k+10) by omega] using e
  have h1 : Reach base (D (k+9) (false::(W++[false])) [S 2,S 2,S 3,S 2,S 2,S 3,S 1]) (D (k+8) (false::false::(W++[false,false])) [S 2,S 3,S 2,S 2,S 3,S 1]) := by
    have e := stepShift (k+8) (false::(W++[false])) [] [false] (Y:=[S 2,S 2,S 3,S 2,S 2,S 3,S 1]) (Z:=[S 2,S 3,S 2,S 2,S 3,S 1]) (by exact ⟨_,Or.inl rfl⟩) p2232231
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+8)+1=(k+9) by omega] using e
  have h2 : Reach base (D (k+8) (false::false::(W++[false,false])) [S 2,S 3,S 2,S 2,S 3,S 1]) (D (k+7) (false::false::false::(W++[false,false,false,false,false,false])) [S 2,S 2]) := by
    have e := stepShift (k+7) (false::false::(W++[false,false])) [] [false,false,false,false] (Y:=[S 2,S 3,S 2,S 2,S 3,S 1]) (Z:=[S 2,S 2]) (by exact ⟨_,Or.inl rfl⟩) p232231
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+7)+1=(k+8) by omega] using e
  have h3 : Reach base (D (k+7) (false::false::false::(W++[false,false,false,false,false,false])) [S 2,S 2]) (D (k+6) (false::false::false::false::(W++[false,false,false,false,false,false,false])) [S 2]) := by
    have e := stepShift (k+6) (false::false::false::(W++[false,false,false,false,false,false])) [] [false] (Y:=[S 2,S 2]) (Z:=[S 2]) (by exact ⟨_,Or.inl rfl⟩) p22
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+6)+1=(k+7) by omega] using e
  have h4 : Reach base (D (k+6) (false::false::false::false::(W++[false,false,false,false,false,false,false])) [S 2]) (D (k+5) (false::false::false::false::false::(W++[false,false,false,false,false,false,false,false])) []) := by
    have e := stepShift (k+5) (false::false::false::false::(W++[false,false,false,false,false,false,false])) [] [false] (Y:=[S 2]) (Z:=[]) (by exact ⟨_,Or.inl rfl⟩) p2
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+5)+1=(k+6) by omega] using e
  have h5 : Reach base (D (k+5) (false::false::false::false::false::(W++[false,false,false,false,false,false,false,false])) []) (D (k+4) (false::false::false::false::false::false::(W++[false,false,false,false,false,false,false])) [S 2,S 2,S 1]) := by
    have e := stepShift (k+4) (false::false::false::false::false::(W++[false,false,false,false,false,false,false])) [false] [] (Y:=[]) (Z:=[S 2,S 2,S 1]) (by exact ⟨_,Or.inr (Or.inl rfl)⟩) p4
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+4)+1=(k+5) by omega] using e
  have h6 : Reach base (D (k+4) (false::false::false::false::false::false::(W++[false,false,false,false,false,false,false])) [S 2,S 2,S 1]) (D (k+3) (false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false])) [S 2,S 1]) := by
    have e := stepShift (k+3) (false::false::false::false::false::false::(W++[false,false,false,false,false,false,false])) [] [false] (Y:=[S 2,S 2,S 1]) (Z:=[S 2,S 1]) (by exact ⟨_,Or.inl rfl⟩) p221
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+3)+1=(k+4) by omega] using e
  have h7 : Reach base (D (k+3) (false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false])) [S 2,S 1]) (D (k+2) (false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false])) [S 0,S 5]) := by
    have e := stepShift (k+2) (false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false])) [] [] (Y:=[S 2,S 1]) (Z:=[S 0,S 5]) (by exact ⟨_,Or.inl rfl⟩) p21
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+2)+1=(k+3) by omega] using e
  have h8 : Reach base (D (k+2) (false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false])) [S 0,S 5]) (D (k+1) (false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false])) [S 2,S 5,S 4,S 2]) := by
    have e := stepShift (k+1) (false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false])) [false] [] (Y:=[S 0,S 5]) (Z:=[S 2,S 5,S 4,S 2]) (by exact ⟨_,Or.inr (Or.inl rfl)⟩) p405
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+1)+1=(k+2) by omega] using e
  have h9 : Reach base (D (k+1) (false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false])) [S 2,S 5,S 4,S 2]) (D k (false::false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [S 6,S 2]) := by
    have e := stepShift k (false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false])) [] [false,false] (Y:=[S 2,S 5,S 4,S 2]) (Z:=[S 6,S 2]) (by exact ⟨_,Or.inl rfl⟩) p2542
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show k+1=(k+1) by omega] using e
  simpa only [List.append_nil,tailWord] using (Reach.trans h0 (Reach.trans h1 (Reach.trans h2 (Reach.trans h3 (Reach.trans h4 (Reach.trans h5 (Reach.trans h6 (Reach.trans h7 (Reach.trans h8 (h9))))))))))
#print axioms low1_31

theorem low1_315 (k : Nat) (W : List Bool) :
    Reach base (D (k+11) W [S 2,S 2,S 2,S 3,S 2,S 2,S 3,S 1,S 5]) (D k (false::false::false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false,false])) (tailWord .s62)) := by
  have h0 : Reach base (D (k+11) ((W++[])) [S 2,S 2,S 2,S 3,S 2,S 2,S 3,S 1,S 5]) (D (k+10) (false::(W++[false])) [S 2,S 2,S 3,S 2,S 2,S 3,S 1,S 5]) := by
    have e := stepShift (k+10) ((W++[])) [] [false] (Y:=[S 2,S 2,S 2,S 3,S 2,S 2,S 3,S 1,S 5]) (Z:=[S 2,S 2,S 3,S 2,S 2,S 3,S 1,S 5]) (by exact ⟨_,Or.inl rfl⟩) p222322315
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+10)+1=(k+11) by omega] using e
  have h1 : Reach base (D (k+10) (false::(W++[false])) [S 2,S 2,S 3,S 2,S 2,S 3,S 1,S 5]) (D (k+9) (false::false::(W++[false,false])) [S 2,S 3,S 2,S 2,S 3,S 1,S 5]) := by
    have e := stepShift (k+9) (false::(W++[false])) [] [false] (Y:=[S 2,S 2,S 3,S 2,S 2,S 3,S 1,S 5]) (Z:=[S 2,S 3,S 2,S 2,S 3,S 1,S 5]) (by exact ⟨_,Or.inl rfl⟩) p22322315
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+9)+1=(k+10) by omega] using e
  have h2 : Reach base (D (k+9) (false::false::(W++[false,false])) [S 2,S 3,S 2,S 2,S 3,S 1,S 5]) (D (k+8) (false::false::false::(W++[false,false,false,false,false,false])) [S 2,S 2,S 5]) := by
    have e := stepShift (k+8) (false::false::(W++[false,false])) [] [false,false,false,false] (Y:=[S 2,S 3,S 2,S 2,S 3,S 1,S 5]) (Z:=[S 2,S 2,S 5]) (by exact ⟨_,Or.inl rfl⟩) p2322315
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+8)+1=(k+9) by omega] using e
  have h3 : Reach base (D (k+8) (false::false::false::(W++[false,false,false,false,false,false])) [S 2,S 2,S 5]) (D (k+7) (false::false::false::false::(W++[false,false,false,false,false,false,false])) [S 2,S 5]) := by
    have e := stepShift (k+7) (false::false::false::(W++[false,false,false,false,false,false])) [] [false] (Y:=[S 2,S 2,S 5]) (Z:=[S 2,S 5]) (by exact ⟨_,Or.inl rfl⟩) p225
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+7)+1=(k+8) by omega] using e
  have h4 : Reach base (D (k+7) (false::false::false::false::(W++[false,false,false,false,false,false,false])) [S 2,S 5]) (D (k+6) (false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [S 2]) := by
    have e := stepShift (k+6) (false::false::false::false::(W++[false,false,false,false,false,false,false])) [] [false,false] (Y:=[S 2,S 5]) (Z:=[S 2]) (by exact ⟨_,Or.inl rfl⟩) p25
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+6)+1=(k+7) by omega] using e
  have h5 : Reach base (D (k+6) (false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [S 2]) (D (k+5) (false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false])) []) := by
    have e := stepShift (k+5) (false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [] [false] (Y:=[S 2]) (Z:=[]) (by exact ⟨_,Or.inl rfl⟩) p2
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+5)+1=(k+6) by omega] using e
  have h6 : Reach base (D (k+5) (false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false])) []) (D (k+4) (false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [S 2,S 2,S 1]) := by
    have e := stepShift (k+4) (false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [false] [] (Y:=[]) (Z:=[S 2,S 2,S 1]) (by exact ⟨_,Or.inr (Or.inl rfl)⟩) p4
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+4)+1=(k+5) by omega] using e
  have h7 : Reach base (D (k+4) (false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [S 2,S 2,S 1]) (D (k+3) (false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false])) [S 2,S 1]) := by
    have e := stepShift (k+3) (false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [] [false] (Y:=[S 2,S 2,S 1]) (Z:=[S 2,S 1]) (by exact ⟨_,Or.inl rfl⟩) p221
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+3)+1=(k+4) by omega] using e
  have h8 : Reach base (D (k+3) (false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false])) [S 2,S 1]) (D (k+2) (false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false])) [S 0,S 5]) := by
    have e := stepShift (k+2) (false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false])) [] [] (Y:=[S 2,S 1]) (Z:=[S 0,S 5]) (by exact ⟨_,Or.inl rfl⟩) p21
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+2)+1=(k+3) by omega] using e
  have h9 : Reach base (D (k+2) (false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false])) [S 0,S 5]) (D (k+1) (false::false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [S 2,S 5,S 4,S 2]) := by
    have e := stepShift (k+1) (false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [false] [] (Y:=[S 0,S 5]) (Z:=[S 2,S 5,S 4,S 2]) (by exact ⟨_,Or.inr (Or.inl rfl)⟩) p405
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+1)+1=(k+2) by omega] using e
  have h10 : Reach base (D (k+1) (false::false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [S 2,S 5,S 4,S 2]) (D k (false::false::false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false,false])) [S 6,S 2]) := by
    have e := stepShift k (false::false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [] [false,false] (Y:=[S 2,S 5,S 4,S 2]) (Z:=[S 6,S 2]) (by exact ⟨_,Or.inl rfl⟩) p2542
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show k+1=(k+1) by omega] using e
  simpa only [List.append_nil,tailWord] using (Reach.trans h0 (Reach.trans h1 (Reach.trans h2 (Reach.trans h3 (Reach.trans h4 (Reach.trans h5 (Reach.trans h6 (Reach.trans h7 (Reach.trans h8 (Reach.trans h9 (h10)))))))))))
#print axioms low1_315

theorem low1_325 (k : Nat) (W : List Bool) :
    Reach base (D (k+11) W [S 2,S 2,S 2,S 3,S 2,S 2,S 3,S 2,S 5]) (D k (false::false::false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false,false])) (tailWord .s62)) := by
  have h0 : Reach base (D (k+11) ((W++[])) [S 2,S 2,S 2,S 3,S 2,S 2,S 3,S 2,S 5]) (D (k+10) (false::(W++[false])) [S 2,S 2,S 3,S 2,S 2,S 3,S 2,S 5]) := by
    have e := stepShift (k+10) ((W++[])) [] [false] (Y:=[S 2,S 2,S 2,S 3,S 2,S 2,S 3,S 2,S 5]) (Z:=[S 2,S 2,S 3,S 2,S 2,S 3,S 2,S 5]) (by exact ⟨_,Or.inl rfl⟩) p222322325
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+10)+1=(k+11) by omega] using e
  have h1 : Reach base (D (k+10) (false::(W++[false])) [S 2,S 2,S 3,S 2,S 2,S 3,S 2,S 5]) (D (k+9) (false::false::(W++[false,false])) [S 2,S 3,S 2,S 2,S 3,S 2,S 5]) := by
    have e := stepShift (k+9) (false::(W++[false])) [] [false] (Y:=[S 2,S 2,S 3,S 2,S 2,S 3,S 2,S 5]) (Z:=[S 2,S 3,S 2,S 2,S 3,S 2,S 5]) (by exact ⟨_,Or.inl rfl⟩) p22322325
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+9)+1=(k+10) by omega] using e
  have h2 : Reach base (D (k+9) (false::false::(W++[false,false])) [S 2,S 3,S 2,S 2,S 3,S 2,S 5]) (D (k+8) (false::false::false::(W++[false,false,false,false,false,false])) [S 2,S 2,S 4,S 2]) := by
    have e := stepShift (k+8) (false::false::(W++[false,false])) [] [false,false,false,false] (Y:=[S 2,S 3,S 2,S 2,S 3,S 2,S 5]) (Z:=[S 2,S 2,S 4,S 2]) (by exact ⟨_,Or.inl rfl⟩) p2322325
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+8)+1=(k+9) by omega] using e
  have h3 : Reach base (D (k+8) (false::false::false::(W++[false,false,false,false,false,false])) [S 2,S 2,S 4,S 2]) (D (k+7) (false::false::false::false::(W++[false,false,false,false,false,false,false])) [S 2,S 4,S 2]) := by
    have e := stepShift (k+7) (false::false::false::(W++[false,false,false,false,false,false])) [] [false] (Y:=[S 2,S 2,S 4,S 2]) (Z:=[S 2,S 4,S 2]) (by exact ⟨_,Or.inl rfl⟩) p2242
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+7)+1=(k+8) by omega] using e
  have h4 : Reach base (D (k+7) (false::false::false::false::(W++[false,false,false,false,false,false,false])) [S 2,S 4,S 2]) (D (k+6) (false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [S 2]) := by
    have e := stepShift (k+6) (false::false::false::false::(W++[false,false,false,false,false,false,false])) [] [false,false] (Y:=[S 2,S 4,S 2]) (Z:=[S 2]) (by exact ⟨_,Or.inl rfl⟩) p242
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+6)+1=(k+7) by omega] using e
  have h5 : Reach base (D (k+6) (false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [S 2]) (D (k+5) (false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false])) []) := by
    have e := stepShift (k+5) (false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [] [false] (Y:=[S 2]) (Z:=[]) (by exact ⟨_,Or.inl rfl⟩) p2
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+5)+1=(k+6) by omega] using e
  have h6 : Reach base (D (k+5) (false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false])) []) (D (k+4) (false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [S 2,S 2,S 1]) := by
    have e := stepShift (k+4) (false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [false] [] (Y:=[]) (Z:=[S 2,S 2,S 1]) (by exact ⟨_,Or.inr (Or.inl rfl)⟩) p4
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+4)+1=(k+5) by omega] using e
  have h7 : Reach base (D (k+4) (false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [S 2,S 2,S 1]) (D (k+3) (false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false])) [S 2,S 1]) := by
    have e := stepShift (k+3) (false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [] [false] (Y:=[S 2,S 2,S 1]) (Z:=[S 2,S 1]) (by exact ⟨_,Or.inl rfl⟩) p221
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+3)+1=(k+4) by omega] using e
  have h8 : Reach base (D (k+3) (false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false])) [S 2,S 1]) (D (k+2) (false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false])) [S 0,S 5]) := by
    have e := stepShift (k+2) (false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false])) [] [] (Y:=[S 2,S 1]) (Z:=[S 0,S 5]) (by exact ⟨_,Or.inl rfl⟩) p21
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+2)+1=(k+3) by omega] using e
  have h9 : Reach base (D (k+2) (false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false])) [S 0,S 5]) (D (k+1) (false::false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [S 2,S 5,S 4,S 2]) := by
    have e := stepShift (k+1) (false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [false] [] (Y:=[S 0,S 5]) (Z:=[S 2,S 5,S 4,S 2]) (by exact ⟨_,Or.inr (Or.inl rfl)⟩) p405
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show (k+1)+1=(k+2) by omega] using e
  have h10 : Reach base (D (k+1) (false::false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [S 2,S 5,S 4,S 2]) (D k (false::false::false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false,false,false])) [S 6,S 2]) := by
    have e := stepShift k (false::false::false::false::false::false::false::false::false::false::(W++[false,false,false,false,false,false,false,false,false])) [] [false,false] (Y:=[S 2,S 5,S 4,S 2]) (Z:=[S 6,S 2]) (by exact ⟨_,Or.inl rfl⟩) p2542
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show k+1=(k+1) by omega] using e
  simpa only [List.append_nil,tailWord] using (Reach.trans h0 (Reach.trans h1 (Reach.trans h2 (Reach.trans h3 (Reach.trans h4 (Reach.trans h5 (Reach.trans h6 (Reach.trans h7 (Reach.trans h8 (Reach.trans h9 (h10)))))))))))
#print axioms low1_325

end Raw140CDLow
