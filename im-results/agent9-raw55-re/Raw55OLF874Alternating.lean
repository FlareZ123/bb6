import Raw55OLF874Packets

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55OLF874Alternating
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55OLF874Macro
open BB6.Agent9Raw55OLF874Packets

def U : List Bool := [false,true,false,false,false,false,false]
def W : List Bool := [true,false,false,true,false,true]
def X : List Bool := [true,false,false,true]
def triple : List Bool := rep alt 3
def zz : List Bool := [false,false]
def Z3 : List Bool := [false,false,false]

theorem start65 (L R : List Bool) :
    run0 table 65 (B ([true] ++ rep alt 5 ++ L) (alt ++ R)) =
      some (B (pair ++ L) (U ++ X ++ R)) := by rfl

theorem pump60 (L R : List Bool) :
    run0 table 60 (B (pair ++ triple ++ L) (U ++ R)) =
      some (B (pair ++ L) (U ++ W ++ R)) := by rfl

theorem pump (n : Nat) (L R : List Bool) :
    run0 table (60*n) (B (pair ++ rep triple n ++ L) (U ++ R)) =
      some (B (pair ++ L) (U ++ rep W n ++ R)) := by
  simpa only [B] using
    sweepL table 1 pair U triple W 60 pump60 n L R

theorem end0 (L R : List Bool) :
    run0 table 55 (B (pair ++ zz ++ L) (U ++ R)) =
      some (B (true::L) ([false,true,false,false,true,false,false,true,false,true] ++ R)) := by rfl
theorem end1 (L R : List Bool) :
    run0 table 63 (B (pair ++ alt ++ zz ++ L) (U ++ R)) =
      some (B (true::L) ([false,true,false,true,false,false,true,false,false,true,false,true] ++ R)) := by rfl
theorem end2 (L R : List Bool) :
    run0 table 60 (B (pair ++ rep alt 2 ++ zz ++ L) (U ++ R)) =
      some (B ([true,false] ++ L) (U ++ W ++ R)) := by rfl

def Y0 : List Bool := [false,true,false,false,true,false,false,true,false,true]
def Y1 : List Bool := [false,true,false,true,false,false,true,false,false,true,false,true]

theorem reduced0 (n : Nat) (L R : List Bool) :
    run0 table (120+60*n)
      (B ([true] ++ rep alt 5 ++ rep triple n ++ zz ++ L) (alt ++ R)) =
      some (B (true::L) (Y0 ++ rep W n ++ X ++ R)) := by
  have h1 := start65 (rep triple n ++ zz ++ L) R
  have h2 := pump n (zz ++ L) (X ++ R)
  have h3 := end0 L (rep W n ++ X ++ R)
  have h := join0 (join0 h1 (by simpa only [List.append_assoc] using h2))
    (by simpa only [List.append_assoc] using h3)
  rw [show 65+60*n+55=120+60*n by omega] at h
  simpa only [Y0,List.append_assoc] using h

theorem reduced1 (n : Nat) (L R : List Bool) :
    run0 table (128+60*n)
      (B ([true] ++ rep alt 5 ++ rep triple n ++ alt ++ zz ++ L) (alt ++ R)) =
      some (B (true::L) (Y1 ++ rep W n ++ X ++ R)) := by
  have h1 := start65 (rep triple n ++ alt ++ zz ++ L) R
  have h2 := pump n (alt ++ zz ++ L) (X ++ R)
  have h3 := end1 L (rep W n ++ X ++ R)
  have h := join0 (join0 h1 (by simpa only [List.append_assoc] using h2))
    (by simpa only [List.append_assoc] using h3)
  rw [show 65+60*n+63=128+60*n by omega] at h
  simpa only [Y1,List.append_assoc] using h

theorem reduced2 (n : Nat) (L R : List Bool) :
    run0 table (125+60*n)
      (B ([true] ++ rep alt 5 ++ rep triple n ++ rep alt 2 ++ zz ++ L) (alt ++ R)) =
      some (B ([true,false] ++ L) (U ++ W ++ rep W n ++ X ++ R)) := by
  have h1 := start65 (rep triple n ++ rep alt 2 ++ zz ++ L) R
  have h2 := pump n (rep alt 2 ++ zz ++ L) (X ++ R)
  have h3 := end2 L (rep W n ++ X ++ R)
  have h := join0 (join0 h1 (by simpa only [List.append_assoc] using h2))
    (by simpa only [List.append_assoc] using h3)
  rw [show 65+60*n+60=125+60*n by omega] at h
  simpa only [List.append_assoc] using h

theorem reduced_small1 (L R : List Bool) :
    run0 table 15 (B ([true] ++ alt ++ zz ++ L) (alt ++ R)) =
      some (B ([true,false] ++ L) ([false,true,false,false,true] ++ R)) := by rfl
theorem reduced_small2 (L R : List Bool) :
    run0 table 60 (B ([true] ++ rep alt 2 ++ zz ++ L) (alt ++ R)) =
      some (B (true::L) ([false,true,false,false,true,false,false,true] ++ R)) := by rfl
theorem reduced_small3 (L R : List Bool) :
    run0 table 68 (B ([true] ++ rep alt 3 ++ zz ++ L) (alt ++ R)) =
      some (B (true::L) ([false,true,false,true,false,false,true,false,false,true] ++ R)) := by rfl
theorem reduced_small4 (L R : List Bool) :
    run0 table 65 (B ([true] ++ rep alt 4 ++ zz ++ L) (alt ++ R)) =
      some (B ([true,false] ++ L) (U ++ X ++ R)) := by rfl

/-- The first even run is consumed, exposing the reduced alternating-tail
    transport problem. This theorem leaves both external tails untouched. -/
theorem enter_reduced (k : Nat) (L R : List Bool) :
    run0 table (2*k+7) (B ([true,false] ++ evenRun k ++ L) R) =
      some (B (true::L) (alt ++ rep alt k ++ Z3 ++ R)) := by
  have h1 : run0 table 5 (B ([true,false] ++ evenRun k ++ L) R) =
      some (B (rep pair (k+1) ++ (true::L)) (Z3 ++ R)) := by
    simp only [evenRun,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  have h2 := left_pairs (k+1) (true::L) (Z3 ++ R)
  have h := join0 h1 h2
  rw [show 5+2*(k+1)=2*k+7 by omega] at h
  simpa only [rep,List.append_assoc] using h

#print axioms start65
#print axioms pump60
#print axioms pump
#print axioms reduced0
#print axioms reduced1
#print axioms reduced2
#print axioms reduced_small1
#print axioms reduced_small2
#print axioms reduced_small3
#print axioms reduced_small4
#print axioms enter_reduced

end BB6.Agent9Raw55OLF874Alternating
