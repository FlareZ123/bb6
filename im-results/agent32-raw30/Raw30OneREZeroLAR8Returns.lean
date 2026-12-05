
import Raw30OneREZeroLAR8
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneREZeroLAR8Returns
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent32Raw30OneREZeroLE (reps_add)
open BB6.Agent32Raw30OneREZeroLAR8
abbrev one : Nat → List Bool := rep [true]
abbrev zero : Nat → List Bool := rep [false]
abbrev T : List Bool := [true,false]
abbrev U : List Bool := [true,true,true,true]
abbrev W : List Bool := [true,false,true,false,true,true,true,true]
abbrev G : List Bool := [false,true,true,true]
abbrev G7 : List Bool := [false,true,true,true,true,true,true,true]
abbrev P : List Bool := [true,true,true,false,false,false,false,false]
def S (R : List Bool) : Z0 := ⟨5,[true,true,true,true,true],R⟩
def I (p : Nat) (Y : List Bool) : List Bool := zero 4 ++ rep P p ++ [true,true,true,false,true,true,true] ++ Y
def J (p : Nat) (Y : List Bool) : List Bool := zero 4 ++ rep P p ++ [true,true,true] ++ zero (4*p+9) ++ [true,true] ++ Y
def A (p : Nat) (Y : List Bool) : List Bool := U ++ rep G7 p ++ rep G (p+1) ++ [false,true,true] ++ Y
def B (p : Nat) (Y : List Bool) : List Bool := U ++ rep G7 p ++ [false] ++ one (4*p+12) ++ Y
def V (p : Nat) : List Bool := rep G p ++ [false,true,true,true,true] ++ zero (4*p+1) ++ [true,true]
theorem finishEnd (Y : List Bool) :
    run0 table 9 ⟨0,[],true::true::true::Y⟩ = some (S Y) := rfl
theorem recoverEnd (Y : List Bool) :
    run0 table 6 ⟨1,[],false::false::false::Y⟩ = some ⟨0,[true,true,true],false::Y⟩ := rfl
theorem eraseEnd (k : Nat) (Y : List Bool) :
    run0 table (k+7) ⟨1,one (k+1),false::false::Y⟩ =
      some ⟨0,[true,true,true],false::(zero k ++ Y)⟩ := by
  have H := sweepB (k+1) [] (false::false::Y)
  have he : rep [false] (k+1) ++ false::false::Y = false::false::false::(rep [false] k ++ Y) := by
    calc
      _ = rep [false] (k+1) ++ (rep [false] 2 ++ Y) := rfl
      _ = rep [false] (k+1+2) ++ Y := by simp only [reps_add,List.append_assoc]
      _ = rep [false] (3+k) ++ Y := by rw [show k+1+2=3+k by omega]
      _ = _ := by rw [reps_add,List.append_assoc]; rfl
  rw [List.append_nil,he] at H
  simpa [show k+7=k+1+6 by omega] using join0 H (recoverEnd (zero k ++ Y))
theorem finalA (a : Nat) (Y : List Bool) :
    run0 table (a+12) ⟨0,one (a+3),Y⟩ = some (S (one a ++ Y)) := by
  have H := sweepA (a+3) [] Y
  rw [List.append_nil,show a+3=3+a by omega,reps_add,List.append_assoc] at H
  simpa only [one,← reps_add,show 3+a=a+3 by omega,show a+3+9=a+12 by omega] using join0 H (finishEnd (one a ++ Y))
theorem turnA (a b : Nat) (X Y : List Bool) :
    run0 table (a+b+11) ⟨0,one (a+1) ++ false::(one (b+1) ++ false::X),Y⟩ =
      some ⟨0,true::true::true::X,zero (b+1) ++ one a ++ Y⟩ := by
  have H := sweepA (a+1) (false::(one (b+1) ++ false::X)) Y
  have K := enterBfromA (one (b+1) ++ false::X) (one a ++ Y)
  rw [show a+1=1+a by omega,reps_add,List.append_assoc] at H
  have E := eraseRun b X (one a ++ Y)
  have H' := join0 (join0 H K) E
  simpa only [rep,List.cons_append,List.nil_append,List.append_assoc,show 1+a+3+(b+7)=a+b+11 by omega] using H'
theorem finalB (a b : Nat) (Y : List Bool) :
    run0 table (a+b+23) ⟨0,one (a+1) ++ false::one (b+1),Y⟩ =
      some (S (zero (b+1) ++ one a ++ Y)) := by
  have H := sweepA (a+1) (false::one (b+1)) Y
  rw [show a+1=1+a by omega,reps_add,List.append_assoc] at H
  have K := enterBfromA (one (b+1)) (one a ++ Y)
  have E := eraseEnd b (one a ++ Y)
  have F := finalA 0 (false::(zero b ++ (one a ++ Y)))
  have H' := join0 (join0 (join0 H K) E) F
  simpa only [rep,List.cons_append,List.nil_append,List.append_assoc,show 1+a+3+(b+7)+(0+12)=a+b+23 by omega] using H'
theorem entryB (b : Nat) (X Y : List Bool) :
    run0 table (b+10) ⟨5,false::(one (b+1) ++ false::X),true::Y⟩ =
      some ⟨0,true::true::true::X,zero (b+1) ++ Y⟩ := by
  have H := join0 (enterB (one (b+1) ++ false::X) Y) (eraseRun b X Y)
  simpa only [rep,List.cons_append,List.nil_append,show 3+(b+7)=b+10 by omega] using H
theorem scanT (n : Nat) (X Y : List Bool) :
    run0 table (2*n) ⟨5,true::X,rep [true,true] n ++ Y⟩ =
      some ⟨5,true::(rep T n ++ X),Y⟩ :=
  sweepR table 5 [true] [] [true,true] T 2 (fun X Y => pairK true X Y) n X Y
theorem scanU (n : Nat) (X Y : List Bool) :
    run0 table (6*n) ⟨5,true::X,rep G n ++ Y⟩ =
      some ⟨5,true::(rep U n ++ X),Y⟩ :=
  sweepR table 5 [true] [] G U 6 (fun X Y => gapK true X Y) n X Y
theorem scanW (n : Nat) (X Y : List Bool) :
    run0 table (10*n) ⟨5,true::X,rep G7 n ++ Y⟩ =
      some ⟨5,true::(rep W n ++ X),Y⟩ :=
  sweepR table 5 [true] [] G7 W 10 (fun X Y => rfl) n X Y
theorem rep_ones (k n : Nat) :
    rep (one k) n = one (k*n) := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep,ih,← reps_add]
    rw [Nat.mul_succ,Nat.add_comm k]
theorem rep_zeros (k n : Nat) :
    rep (zero k) n = zero (k*n) := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep,ih,← reps_add]
    rw [Nat.mul_succ,Nat.add_comm k]

theorem rotateRep (X Y : List Bool) (n : Nat) :
    X ++ rep (Y++X) n = rep (X++Y) n ++ X := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep,List.append_assoc]
    rw [← List.append_assoc X Y (X ++ rep (Y++X) n)]
    rw [ih]
    simp only [List.append_assoc]

abbrev Q : List Bool := [true,true,true,true,true,false,true,false]
abbrev Hblock : List Bool := [false,false,false,false,false,true,true,true]
theorem turnLoop (c b n : Nat) (X Y : List Bool) :
    run0 table ((c+b+14)*n)
      ⟨0,one 3 ++ rep (one (c+1) ++ [false] ++ one (b+1) ++ [false]) n ++ X,Y⟩ =
      some ⟨0,one 3 ++ X,rep (zero (b+1) ++ one (c+3)) n ++ Y⟩ := by
  induction n generalizing Y with
  | zero => simp [rep,run0]
  | succ n ih =>
    let C := one (c+1) ++ [false] ++ one (b+1) ++ [false]
    let O := zero (b+1) ++ one (c+3)
    have h := turnA (c+3) b (rep C n ++ X) Y
    have e : one 3 ++ one (c+1) = one (c+3+1) := by
      unfold one
      rw [← reps_add]
      congr 1
      omega
    have h' : run0 table (c+b+14) ⟨0,one 3 ++ rep C (n+1) ++ X,Y⟩ =
        some ⟨0,one 3 ++ (rep C n ++ X),O++Y⟩ := by
      rw [show c+b+14=c+3+b+11 by omega]
      have el : one 3 ++ rep C (n+1) ++ X = one (c+3+1) ++ false::(one (b+1) ++ false::(rep C n ++ X)) := by
        simp only [C,rep,List.append_assoc]
        rfl
      rw [el]
      simpa only [O,List.append_assoc,one,rep,List.cons_append,List.nil_append] using h
    have hh := join0 h' (ih (O++Y))
    rw [Nat.mul_succ,Nat.add_comm ((c+b+14)*n)]
    change run0 table _ _ = some ⟨0,one 3 ++ X,rep O n ++ (O++Y)⟩ at hh
    rw [← List.append_assoc (rep O n) O Y,rep_snoc O n] at hh
    exact hh

theorem scanHead (R : List Bool) :
    run0 table 4 (S (U++R)) = some ⟨5,true::W,R⟩ := rfl
theorem scanA (p : Nat) (Y : List Bool) :
    run0 table (16*p+16) (S (A p (false::Y))) =
      some ⟨5,false::(one (4*p+9) ++ false::true::false::(rep Q p ++ U)),Y⟩ := by
  have H := scanHead (rep G7 p ++ rep G (p+1) ++ [false,true,true,false] ++ Y)
  have H1 := scanW p W (rep G (p+1) ++ [false,true,true,false] ++ Y)
  have H2 := scanU (p+1) (rep W p ++ W) ([false,true,true,false]++Y)
  have H3 := gapK false (rep U (p+1) ++ (rep W p ++ W)) Y
  simp only [List.append_assoc] at H H1 H2 H3
  have H' := join0 H (join0 H1 (join0 H2 H3))
  have e : U ++ (rep U (p+1) ++ (rep W p ++ W)) =
      one (4*p+9) ++ false::true::false::(rep Q p ++ U) := by
    rw [rep_snoc W p]
    change U ++ (rep U (p+1) ++ (W ++ rep W p)) = _
    have eu : U ++ rep U (p+1) = one (4*(p+2)) := by
      change rep U (p+2) = _
      exact rep_ones 4 (p+2)
    rw [← List.append_assoc U,eu]
    have ew : W ++ rep W p = [true,false,true,false] ++ (U ++ rep W p) := by
      rfl
    rw [ew]
    have er := rotateRep U [true,false,true,false] p
    change U ++ rep W p = rep Q p ++ U at er
    rw [er]
    have et : one (4*(p+2)) ++ [true] = one (4*p+9) := by
      unfold one
      change rep [true] (4*(p+2)) ++ rep [true] 1 = _
      rw [← reps_add]
      congr 1
    rw [show [true,false,true,false] = [true]++[false,true,false] by rfl]
    rw [List.append_assoc [true],← List.append_assoc (one (4*(p+2))) [true],et]
    rfl
  -- H' uses literal cons; align right and stack using the proven list identity.
  have e' : true::true::true::true::(rep U (p+1) ++ (rep W p ++ W)) =
      one (4*p+9) ++ false::true::false::(rep Q p ++ U) := e
  rw [e'] at H'
  simpa only [A,S,List.append_assoc,List.cons_append,List.nil_append,show 4+(10*p+(6*(p+1)+6))=16*p+16 by omega] using H'

theorem scanB (p : Nat) (Y : List Bool) :
    run0 table (14*p+20) (S (B p (false::Y))) =
      some ⟨5,false::(rep T (2*p+5) ++ (rep Q (p+1) ++ U)),Y⟩ := by
  have H := scanHead (rep G7 p ++ (G ++ (rep [true,true] (2*p+4) ++ [true,false] ++ Y)))
  have H1 := scanW p W (G ++ (rep [true,true] (2*p+4) ++ [true,false] ++ Y))
  have H2 := gapK true (rep W p ++ W) (rep [true,true] (2*p+4) ++ [true,false] ++ Y)
  have H3 := scanT (2*p+4) (U ++ (rep W p ++ W)) ([true,false]++Y)
  have H4 := pairK false (rep T (2*p+4) ++ (U ++ (rep W p ++ W))) Y
  simp only [List.append_assoc] at H H1 H2 H3 H4
  have H' := join0 H (join0 H1 (join0 H2 (join0 H3 H4)))
  have e : U ++ (rep W p ++ W) = rep Q (p+1) ++ U := by
    rw [rep_snoc W p]
    change U ++ rep W (p+1) = _
    exact rotateRep U [true,false,true,false] (p+1)
  have er : true::false::(rep T (2*p+4) ++ (U ++ (rep W p ++ W))) =
      rep T (2*p+5) ++ (rep Q (p+1) ++ U) := by rw [e]; rfl
  rw [er] at H'
  have ei : G ++ (rep [true,true] (2*p+4) ++ [true,false] ++ Y) =
      [false] ++ one (4*p+12) ++ false::Y := by
    rw [show [true,true] = one 2 by rfl,rep_ones]
    rw [show G = [false] ++ one 3 by rfl, show [true,false] = one 1 ++ [false] by rfl]
    simp only [List.append_assoc]
    have e1 : one 3 ++ (one (2*(2*p+4)) ++ (one 1 ++ ([false]++Y))) =
        one (4*p+12) ++ ([false]++Y) := by
      rw [← List.append_assoc (one (2*(2*p+4))) (one 1),
          ← List.append_assoc (one 3)]
      unfold one
      rw [← reps_add,← reps_add,show 3+(2*(2*p+4)+1)=4*p+12 by omega]
    rw [e1]
    rfl
  have H'' : run0 table (4+(10*p+(6+(2*(2*p+4)+2))))
       (S (U ++ (rep G7 p ++ (G ++ (rep [true,true] (2*p+4) ++ [true,false] ++ Y))))) =
       some ⟨5,false::(rep T (2*p+5) ++ (rep Q (p+1) ++ U)),Y⟩ := by
    simpa only [List.append_assoc] using H'
  rw [ei] at H''
  -- express the input in the B form
  simpa only [ei,B,S,List.append_assoc,List.cons_append,List.nil_append,
    show 4+(10*p+(6+(2*(2*p+4)+2)))=14*p+20 by omega] using H''

theorem loop45 (n : Nat) (X Y : List Bool) :
    run0 table (18*n) ⟨0,one 3 ++ (T ++ (rep Q n ++ X)),Y⟩ =
      some ⟨0,one 3 ++ (T++X),rep Hblock n ++ Y⟩ := by
  have K := turnLoop 0 4 n (T++X) Y
  have e := rotateRep T (one 5 ++ [false]) n
  change T ++ rep Q n = rep (one 1 ++ [false] ++ one 5 ++ [false]) n ++ T at e
  have el : one 3 ++ (T ++ (rep Q n ++ X)) =
      one 3 ++ rep (one 1 ++ [false] ++ one 5 ++ [false]) n ++ (T++X) := by
    rw [← List.append_assoc T, e]
    simp only [List.append_assoc]
  rw [el]
  exact K

theorem loop81 (n : Nat) (X Y : List Bool) :
    run0 table (18*n) ⟨0,one 3 ++ (rep Q n ++ X),Y⟩ =
      some ⟨0,one 3 ++ X,rep G7 n ++ Y⟩ := by
  have K := turnLoop 4 0 n X Y
  change run0 table (18*n) ⟨0,one 3 ++ rep Q n ++ X,Y⟩ = some ⟨0,one 3 ++ X,rep G7 n ++ Y⟩ at K
  rw [List.append_assoc] at K
  exact K

theorem rep_double (X : List Bool) (n : Nat) :
    rep (X++X) n = rep X (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih,show 2*(n+1)=2+2*n by omega,reps_add]
    simp [rep,List.append_assoc]

theorem loop41 (n : Nat) (X Y : List Bool) :
    run0 table (14*n) ⟨0,one 3 ++ (rep T (2*n) ++ X),Y⟩ =
      some ⟨0,one 3 ++ X,rep G n ++ Y⟩ := by
  have K := turnLoop 0 0 n X Y
  change run0 table (14*n) ⟨0,one 3 ++ rep (T++T) n ++ X,Y⟩ =
      some ⟨0,one 3 ++ X,rep G n ++ Y⟩ at K
  rw [rep_double,List.append_assoc] at K
  exact K

theorem resetAB (p : Nat) (Y : List Bool) :
    run0 table (22*p+47)
      ⟨5,false::(one (4*p+9) ++ false::true::false::(rep Q p ++ U)),true::true::true::Y⟩ =
        some (S (J p Y)) := by
  have H := entryB (4*p+8) (true::false::(rep Q p ++ U)) (true::true::Y)
  have H1 := loop45 p U (zero (4*p+9) ++ true::true::Y)
  have H2 := finalB 3 3 (rep Hblock p ++ (zero (4*p+9) ++ true::true::Y))
  have HH := join0 H (join0 H1 H2)
  have e : one 3 ++ rep Hblock p = rep P p ++ one 3 := rotateRep (one 3) (zero 5) p
  have er : zero 4 ++ one 3 ++ (rep Hblock p ++ (zero (4*p+9) ++ true::true::Y)) = J p Y := by
    unfold J
    simp only [List.append_assoc]
    rw [← List.append_assoc (one 3), e]
    simp only [List.append_assoc]
    rfl
  rw [er] at HH
  simpa only [show (4*p+8+10)+(18*p+(3+3+23))=22*p+47 by omega] using HH

theorem resetAZ (p : Nat) (Y : List Bool) :
    run0 table (22*p+46)
      ⟨5,false::(one (4*p+9) ++ false::true::false::(rep Q p ++ U)),false::false::false::false::Y⟩ =
        some (S (B p (false::Y))) := by
  have H := enterA (one (4*p+9) ++ false::true::false::(rep Q p ++ U)) Y
  have H1 := turnA (4*p+12) 0 (rep Q p ++ U) (false::Y)
  have e : U ++ (one (4*p+9) ++ false::true::false::(rep Q p ++ U)) =
      one (4*p+12+1) ++ false::(one (0+1) ++ false::(rep Q p ++ U)) := by
    rfl
  have H' : run0 table 7 _ = some ⟨0,U ++ (one (4*p+9) ++ false::true::false::(rep Q p ++ U)),false::Y⟩ := H
  rw [e] at H'
  have H2 := loop81 p U (false::(one (4*p+12) ++ false::Y))
  have H3 := finalA 4 (rep G7 p ++ false::(one (4*p+12) ++ false::Y))
  have HH := join0 H' (join0 H1 (join0 H2 H3))
  rw [show one 4=U by rfl] at HH
  simpa only [B,List.append_assoc,List.cons_append,List.nil_append,
      show 7+((4*p+12+0+11)+(18*p+(4+12)))=22*p+46 by omega] using HH

theorem resetBB (p : Nat) (Y : List Bool) :
    run0 table (32*p+72)
      ⟨5,false::(rep T (2*p+5) ++ (rep Q (p+1) ++ U)),true::true::true::Y⟩ =
        some (S (A (p+1) Y)) := by
  let X := rep Q (p+1) ++ U
  have H := entryB 0 (rep T (2*p+4) ++ X) (true::true::Y)
  have H1 := loop41 (p+2) X (false::true::true::Y)
  rw [show 2*(p+2)=2*p+4 by omega] at H1
  have H2 := loop81 (p+1) U (rep G (p+2) ++ false::true::true::Y)
  have H3 := finalA 4 (rep G7 (p+1) ++ (rep G (p+2) ++ false::true::true::Y))
  have HH := join0 H (join0 H1 (join0 H2 H3))
  rw [show one 4=U by rfl] at HH
  rw [show one (0+1) ++ false::(rep T (2*p+4) ++ X) = rep T (2*p+5) ++ X by rfl] at HH
  simpa only [A,X,List.append_assoc,List.cons_append,List.nil_append,
      show 0+10+(14*(p+2)+(18*(p+1)+(4+12)))=32*p+72 by omega] using HH

theorem resetBZ (p : Nat) (Y : List Bool) :
    run0 table (32*p+83)
      ⟨5,false::(rep T (2*p+5) ++ (rep Q (p+1) ++ U)),false::false::false::false::Y⟩ =
        some (S (zero 4 ++ rep P (p+1) ++ one 3 ++ rep G (p+1) ++ [false,true,true,true,true] ++ false::Y)) := by
  let X := rep Q (p+1) ++ U
  have H := enterA (rep T (2*p+5) ++ X) Y
  have H1 := turnA 4 0 (rep T (2*p+3) ++ X) (false::Y)
  have H' := join0 H H1
  have H2 := loop41 (p+1) (T++X) ([false,true,true,true,true]++false::Y)
  rw [show 2*(p+1)=2*p+2 by omega] at H2
  have e : rep T (2*p+2) ++ (T++X) = rep T (2*p+3) ++ X := by
    rw [← List.append_assoc,rep_snoc]
    rfl
  rw [e] at H2
  have H3 := loop45 (p+1) U (rep G (p+1) ++ ([false,true,true,true,true]++false::Y))
  have H4 := finalB 3 3 (rep Hblock (p+1) ++ (rep G (p+1) ++ ([false,true,true,true,true]++false::Y)))
  have HH := join0 H' (join0 H2 (join0 H3 H4))
  have er : one 3 ++ rep Hblock (p+1) = rep P (p+1) ++ one 3 := rotateRep (one 3) (zero 5) (p+1)
  have eo : zero 4 ++ one 3 ++ (rep Hblock (p+1) ++ (rep G (p+1) ++ ([false,true,true,true,true]++false::Y))) =
      zero 4 ++ rep P (p+1) ++ one 3 ++ rep G (p+1) ++ [false,true,true,true,true] ++ false::Y := by
    simp only [List.append_assoc]
    rw [← List.append_assoc (one 3),er]
    simp only [List.append_assoc]
  rw [eo] at HH
  simpa only [X,List.append_assoc,List.cons_append,List.nil_append,
      show 7+(4+0+11)+(14*(p+1)+(18*(p+1)+(3+3+23)))=32*p+83 by omega] using HH

theorem prep1 (Y : List Bool) :
    run0 table 26 (S ([false,false,false,false,true,true,true]++Y)) =
      some (S ([true,true,true,true,true,false,true,true,true]++Y)) := rfl
theorem prep2 (Y : List Bool) :
    run0 table 46 (S ([true,true,true,true,true,false,true,true,true]++Y)) =
      some (S (A 0 Y)) := rfl
theorem stepAZ (p : Nat) (Y : List Bool) :
    run0 table (38*p+62) (S (A p (false::false::false::false::false::Y))) =
      some (S (B p (false::Y))) := by
  simpa only [show (16*p+16)+(22*p+46)=38*p+62 by omega] using
    join0 (scanA p (false::false::false::false::Y)) (resetAZ p Y)
theorem stepAB (p : Nat) (Y : List Bool) :
    run0 table (38*p+63) (S (A p (false::true::true::true::Y))) =
      some (S (J p Y)) := by
  simpa only [show (16*p+16)+(22*p+47)=38*p+63 by omega] using
    join0 (scanA p (true::true::true::Y)) (resetAB p Y)
theorem stepBB (p : Nat) (Y : List Bool) :
    run0 table (46*p+92) (S (B p (false::true::true::true::Y))) =
      some (S (A (p+1) Y)) := by
  simpa only [show (14*p+20)+(32*p+72)=46*p+92 by omega] using
    join0 (scanB p (true::true::true::Y)) (resetBB p Y)
theorem stepBZ (p : Nat) (Y : List Bool) :
    run0 table (46*p+103) (S (B p (zero (4*p+5) ++ true::true::Y))) =
      some (S (I (p+1) (V p ++ Y))) := by
  have H := scanB p (false::false::false::false::(zero (4*p) ++ true::true::Y))
  have K := resetBZ p (zero (4*p) ++ true::true::Y)
  have HH := join0 H K
  have er : zero (4*p+5) ++ true::true::Y =
      false::false::false::false::false::(zero (4*p) ++ true::true::Y) := by rfl
  have ei : zero 4 ++ rep P (p+1) ++ one 3 ++ rep G (p+1) ++ [false,true,true,true,true] ++ false::(zero (4*p) ++ true::true::Y) =
      I (p+1) (V p ++ Y) := by
    unfold I V
    rw [show rep G (p+1)=G++rep G p by rfl]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    rfl
  rw [← er,ei] at HH
  simpa only [show (14*p+20)+(32*p+83)=46*p+103 by omega] using HH

/-- Starting from the active A family, consume n further 3/5 packets. -/
theorem growLoop (a n : Nat) (Y : List Bool) :
    run0 table (84*a*n+42*n*n+112*n)
      (S (A a (rep ([false,false,false,false,false,true,true,true]) n ++ Y))) =
      some (S (A (a+n) Y)) := by
  induction n generalizing a with
  | zero => simp [rep,run0]
  | succ n ih =>
    let Z := rep [false,false,false,false,false,true,true,true] n ++ Y
    have H := stepAZ a (true::true::true::Z)
    have H1 := stepBB a Z
    have H2 := ih (a+1)
    have HH := join0 H (join0 H1 H2)
    have et : (38*a+62)+((46*a+92)+(84*(a+1)*n+42*n*n+112*n)) =
        84*a*(n+1)+42*(n+1)*(n+1)+112*(n+1) := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega
    rw [et] at HH
    simpa only [Z,rep,List.append_assoc,List.cons_append,List.nil_append,
      show a+1+n=a+(n+1) by omega] using HH

theorem prefixConsume (p : Nat) (Y : List Bool) :
    run0 table (42*p*p+112*p+72)
      (S (zero 4 ++ rep P p ++ [true,true,true] ++ Y)) =
      some (S (A p Y)) := by
  have er : rep P p ++ [true,true,true] =
      [true,true,true] ++ rep [false,false,false,false,false,true,true,true] p :=
    (rotateRep [true,true,true] [false,false,false,false,false] p).symm
  have H := prep1 (rep [false,false,false,false,false,true,true,true] p ++ Y)
  have H1 := prep2 (rep [false,false,false,false,false,true,true,true] p ++ Y)
  have H2 := growLoop 0 p Y
  have HH := join0 H (join0 H1 H2)
  have ei : zero 4 ++ rep P p ++ [true,true,true] ++ Y =
      [false,false,false,false,true,true,true] ++ (rep [false,false,false,false,false,true,true,true] p ++ Y) := by
    rw [List.append_assoc (zero 4) (rep P p),er]
    simp only [List.append_assoc]
    rfl
  rw [← ei] at HH
  simpa only [show 26+(46+(84*0*p+42*p*p+112*p))=42*p*p+112*p+72 by omega,
    Nat.zero_add] using HH

theorem returnI (p : Nat) (Y : List Bool) :
    run0 table (42*p*p+150*p+135) (S (I p Y)) = some (S (J p Y)) := by
  have H := prefixConsume p (false::true::true::true::Y)
  have K := stepAB p Y
  have HH := join0 H K
  simpa only [I,List.append_assoc,List.cons_append,List.nil_append,
    show (42*p*p+112*p+72)+(38*p+63)=42*p*p+150*p+135 by omega] using HH

theorem returnJ (p : Nat) (Y : List Bool) :
    run0 table (42*p*p+196*p+237) (S (J p Y)) = some (S (I (p+1) (V p++Y))) := by
  have H := prefixConsume p (zero (4*p+9) ++ true::true::Y)
  have K := stepAZ p (zero (4*p+4) ++ true::true::Y)
  have K' : run0 table (38*p+62) (S (A p (zero (4*p+9) ++ true::true::Y))) =
      some (S (B p (zero (4*p+5) ++ true::true::Y))) := K
  have L := stepBZ p Y
  have HH := join0 H (join0 K' L)
  simpa only [J,List.append_assoc,List.cons_append,List.nil_append,
    show (42*p*p+112*p+72)+((38*p+62)+(46*p+103))=42*p*p+196*p+237 by omega] using HH

#print axioms returnI
#print axioms returnJ

def suffix : Nat → List Bool
  | 0 => [false,true,true,true,true,false]
  | n+1 => V (n+1) ++ suffix n
def family (n : Nat) : Z0 := S (I (n+1) (suffix n))
def cost (n : Nat) : Nat := 84*(n+1)*(n+1)+346*(n+1)+372
theorem seed298 : run0 table 298 ⟨0,[],[]⟩ = some (family 0) := rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have H := join0 (returnI (n+1) (suffix n)) (returnJ (n+1) (suffix n))
  have e : (42*(n+1)*(n+1)+150*(n+1)+135)+(42*(n+1)*(n+1)+196*(n+1)+237)=cost n := by
    unfold cost
    simp only [Nat.mul_assoc]
    omega
  rw [e] at H
  exact H
#print axioms seed298
#print axioms growth

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 298 cost seed298 (fun n => by unfold cost; omega) growth m hm
#print axioms never
end BB6.Agent32Raw30OneREZeroLAR8Returns
