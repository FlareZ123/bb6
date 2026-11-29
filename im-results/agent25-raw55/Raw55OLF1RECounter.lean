import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55OLF1RE
open BB6Coverage BB6Coverage.Agent31Pump
theorem push (b : Bool) (P : List Bool) (n : Nat) (R : List Bool) :
    rep (b::P) n ++ b::R = b::(rep (P++[b]) n ++ R) := by
  have h := rotate b P n
  change b :: rep (P ++ [b]) n = rep (b::P) n ++ [b] at h
  calc
    _ = (rep (b::P) n ++ [b]) ++ R := by simp only [List.append_assoc,List.cons_append,List.nil_append]
    _ = _ := by rw [← h]; rfl

namespace M66
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,4⟩)
  | _,_ => none
def frame (n : Nat) : Z0 := ⟨0,[],(false :: (false :: (true :: (rep [false,false,true] n ++ (false :: (true :: (rep [true] n)))))))⟩
theorem first : run0 table 12 ⟨0,[],[]⟩ = some (frame 0) := by rfl
theorem growth (n : Nat) : run0 table (10*n+22) (frame n) = some (frame (n+1)) := by
  have h0 : run0 table 1 ⟨0,[],(false :: (false :: (true :: (rep [false,false,true] n ++ (false :: (true :: (rep [true] n)))))))⟩ = some ⟨1,(false :: (true :: [])),(false :: (true :: (rep [false,false,true] n ++ (false :: (true :: (rep [true] n))))))⟩ := by rfl
  have h1 : run0 table (5*n) ⟨1,(false :: (true :: [])),(false :: (true :: (rep [false,false,true] n ++ (false :: (true :: (rep [true] n))))))⟩ = some ⟨1,(false :: (rep [true,false,true] n ++ (true :: []))),(false :: (true :: (false :: (true :: (rep [true] n)))))⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepR table 1 [false] [false,true] [false,false,true] [true,false,true] 5 (by intro L R; rfl) n (true :: []) (false :: (true :: (rep [true] n)))
  have h2 : run0 table 6 ⟨1,(false :: (rep [true,false,true] n ++ (true :: []))),(false :: (true :: (false :: (true :: (rep [true] n)))))⟩ = some ⟨2,(true :: (true :: (true :: (false :: (true :: (rep [true,false,true] n ++ (true :: []))))))),(rep [true] n)⟩ := by rfl
  have h3 : run0 table (1*n) ⟨2,(true :: (true :: (true :: (false :: (true :: (rep [true,false,true] n ++ (true :: []))))))),(rep [true] n)⟩ = some ⟨2,(true :: (rep [false] n ++ (true :: (true :: (false :: (true :: (rep [true,false,true] n ++ (true :: [])))))))),[]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepR table 2 [true] [] [true] [false] 1 (by intro L R; rfl) n (true :: (true :: (false :: (true :: (rep [true,false,true] n ++ (true :: [])))))) []
  have h4 : run0 table 2 ⟨2,(true :: (rep [false] n ++ (true :: (true :: (false :: (true :: (rep [true,false,true] n ++ (true :: [])))))))),[]⟩ = some ⟨3,(false :: (false :: (false :: (rep [false] n ++ (true :: (true :: (false :: (true :: (rep [true,false,true] n ++ (true :: [])))))))))),[]⟩ := by rfl
  have h5 : run0 table (1*n) ⟨3,(false :: (false :: (false :: (rep [false] n ++ (true :: (true :: (false :: (true :: (rep [true,false,true] n ++ (true :: [])))))))))),[]⟩ = some ⟨3,(false :: (false :: (false :: (true :: (true :: (false :: (true :: (rep [true,false,true] n ++ (true :: []))))))))),(rep [true] n)⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepL table 3 [false,false,false] [] [false] [true] 1 (by intro L R; rfl) n (true :: (true :: (false :: (true :: (rep [true,false,true] n ++ (true :: [])))))) []
  have h6 : run0 table 6 ⟨3,(false :: (false :: (false :: (true :: (true :: (false :: (true :: (rep [true,false,true] n ++ (true :: []))))))))),(rep [true] n)⟩ = some ⟨4,(false :: (true :: (true :: (false :: (true :: (rep [true,false,true] n ++ (true :: []))))))),(true :: (true :: (rep [true] n)))⟩ := by rfl
  have h7 : run0 table (3*n) ⟨4,(false :: (true :: (true :: (false :: (true :: (rep [true,false,true] n ++ (true :: []))))))),(true :: (true :: (rep [true] n)))⟩ = some ⟨4,(false :: (true :: (true :: (false :: (true :: (true :: [])))))),(rep [false,true,false] n ++ (true :: (true :: (rep [true] n))))⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepL table 4 [false,true,true,false,true] [] [true,false,true] [false,true,false] 3 (by intro L R; rfl) n (true :: []) (true :: (true :: (rep [true] n)))
  have h8 : run0 table 7 ⟨4,(false :: (true :: (true :: (false :: (true :: (true :: [])))))),(rep [false,true,false] n ++ (true :: (true :: (rep [true] n))))⟩ = some ⟨0,[],(false :: (false :: (true :: (false :: (false :: (true :: (false :: (rep [false,true,false] n ++ (true :: (true :: (rep [true] n)))))))))))⟩ := by rfl
  have j1 := join0 h0 h1
  have j2 := join0 j1 h2
  have j3 := join0 j2 h3
  have j4 := join0 j3 h4
  have j5 := join0 j4 h5
  have j6 := join0 j5 h6
  have j7 := join0 j6 h7
  have j8 := join0 j7 h8
  rw [show ((((((((1 + 5*n) + 6) + 1*n) + 2) + 1*n) + 6) + 3*n) + 7) = 10*n+22 by omega] at j8
  have he : ⟨0,[],(false :: (false :: (true :: (false :: (false :: (true :: (false :: (rep [false,true,false] n ++ (true :: (true :: (rep [true] n)))))))))))⟩ = frame (n+1) := by
    simp only [frame,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil,push]
  rw [he] at j8
  exact j8
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table frame 12 (fun n => 10*n+22) first (by intro n; omega) growth m hm
#print axioms growth
#print axioms never
end M66

namespace M103
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,4⟩)
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none
def frame (n : Nat) : Z0 := ⟨0,[],(false :: (true :: (false :: (true :: (false :: (true :: (rep [false,true,false,true] n)))))))⟩
theorem first : run0 table 15 ⟨0,[],[]⟩ = some (frame 0) := by rfl
theorem growth (n : Nat) : run0 table (16*n+36) (frame n) = some (frame (n+1)) := by
  have h0 : run0 table 1 ⟨0,[],(false :: (true :: (false :: (true :: (false :: (true :: (rep [false,true,false,true] n)))))))⟩ = some ⟨1,(false :: (true :: [])),(true :: (false :: (true :: (false :: (true :: (rep [false,true,false,true] n))))))⟩ := by rfl
  have h1 : run0 table (10*n) ⟨1,(false :: (true :: [])),(true :: (false :: (true :: (false :: (true :: (rep [false,true,false,true] n))))))⟩ = some ⟨1,(false :: (true :: (rep [false,true,true,false] n))),(true :: (false :: (true :: (false :: (true :: [])))))⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepR table 1 [false,true] [true,false,true,false,true] [false,true,false,true] [false,true,true,false] 10 (by intro L R; rfl) n [] []
  have h2 : run0 table 22 ⟨1,(false :: (true :: (rep [false,true,true,false] n))),(true :: (false :: (true :: (false :: (true :: [])))))⟩ = some ⟨4,(false :: (true :: (true :: (false :: (false :: (true :: (true :: (false :: (rep [false,true,true,false] n))))))))),(true :: [])⟩ := by rfl
  have h3 : run0 table (6*n) ⟨4,(false :: (true :: (true :: (false :: (false :: (true :: (true :: (false :: (rep [false,true,true,false] n))))))))),(true :: [])⟩ = some ⟨4,(false :: (true :: (true :: (false :: (false :: (true :: (true :: (false :: [])))))))),(rep [true,false,true,false] n ++ (true :: []))⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepL table 4 [false,true,true,false,false,true,true,false] [] [false,true,true,false] [true,false,true,false] 6 (by intro L R; rfl) n [] (true :: [])
  have h4 : run0 table 13 ⟨4,(false :: (true :: (true :: (false :: (false :: (true :: (true :: (false :: [])))))))),(rep [true,false,true,false] n ++ (true :: []))⟩ = some ⟨0,[],(false :: (true :: (false :: (true :: (false :: (true :: (false :: (true :: (false :: (rep [true,false,true,false] n ++ (true :: [])))))))))))⟩ := by rfl
  have j1 := join0 h0 h1
  have j2 := join0 j1 h2
  have j3 := join0 j2 h3
  have j4 := join0 j3 h4
  rw [show ((((1 + 10*n) + 22) + 6*n) + 13) = 16*n+36 by omega] at j4
  have he : ⟨0,[],(false :: (true :: (false :: (true :: (false :: (true :: (false :: (true :: (false :: (rep [true,false,true,false] n ++ (true :: [])))))))))))⟩ = frame (n+1) := by
    simp only [frame,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil,push]
  rw [he] at j4
  exact j4
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table frame 15 (fun n => 16*n+36) first (by intro n; omega) growth m hm
#print axioms growth
#print axioms never
end M103

namespace M108
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,4⟩)
  | _,_ => none
def frame (n : Nat) : Z0 := ⟨0,[],(false :: (true :: (false :: (true :: (false :: (true :: (rep [false,true,false,true] n ++ (rep [true] n))))))))⟩
theorem first : run0 table 15 ⟨0,[],[]⟩ = some (frame 0) := by rfl
theorem growth (n : Nat) : run0 table (14*n+29) (frame n) = some (frame (n+1)) := by
  have h0 : run0 table 1 ⟨0,[],(false :: (true :: (false :: (true :: (false :: (true :: (rep [false,true,false,true] n ++ (rep [true] n))))))))⟩ = some ⟨1,(false :: (true :: [])),(true :: (false :: (true :: (false :: (true :: (rep [false,true,false,true] n ++ (rep [true] n)))))))⟩ := by rfl
  have h1 : run0 table (6*n) ⟨1,(false :: (true :: [])),(true :: (false :: (true :: (false :: (true :: (rep [false,true,false,true] n ++ (rep [true] n)))))))⟩ = some ⟨1,(false :: (rep [true,false,false,true] n ++ (true :: []))),(true :: (false :: (true :: (false :: (true :: (rep [true] n))))))⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepR table 1 [false] [true,false,true,false,true] [false,true,false,true] [true,false,false,true] 6 (by intro L R; rfl) n (true :: []) (rep [true] n)
  have h2 : run0 table 7 ⟨1,(false :: (rep [true,false,false,true] n ++ (true :: []))),(true :: (false :: (true :: (false :: (true :: (rep [true] n))))))⟩ = some ⟨2,(true :: (true :: (true :: (false :: (false :: (true :: (rep [true,false,false,true] n ++ (true :: [])))))))),(rep [true] n)⟩ := by rfl
  have h3 : run0 table (1*n) ⟨2,(true :: (true :: (true :: (false :: (false :: (true :: (rep [true,false,false,true] n ++ (true :: [])))))))),(rep [true] n)⟩ = some ⟨2,(true :: (rep [false] n ++ (true :: (true :: (false :: (false :: (true :: (rep [true,false,false,true] n ++ (true :: []))))))))),[]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepR table 2 [true] [] [true] [false] 1 (by intro L R; rfl) n (true :: (true :: (false :: (false :: (true :: (rep [true,false,false,true] n ++ (true :: []))))))) []
  have h4 : run0 table 2 ⟨2,(true :: (rep [false] n ++ (true :: (true :: (false :: (false :: (true :: (rep [true,false,false,true] n ++ (true :: []))))))))),[]⟩ = some ⟨3,(false :: (false :: (false :: (rep [false] n ++ (true :: (true :: (false :: (false :: (true :: (rep [true,false,false,true] n ++ (true :: []))))))))))),[]⟩ := by rfl
  have h5 : run0 table (1*n) ⟨3,(false :: (false :: (false :: (rep [false] n ++ (true :: (true :: (false :: (false :: (true :: (rep [true,false,false,true] n ++ (true :: []))))))))))),[]⟩ = some ⟨3,(false :: (false :: (false :: (true :: (true :: (false :: (false :: (true :: (rep [true,false,false,true] n ++ (true :: [])))))))))),(rep [true] n)⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepL table 3 [false,false,false] [] [false] [true] 1 (by intro L R; rfl) n (true :: (true :: (false :: (false :: (true :: (rep [true,false,false,true] n ++ (true :: []))))))) []
  have h6 : run0 table 6 ⟨3,(false :: (false :: (false :: (true :: (true :: (false :: (false :: (true :: (rep [true,false,false,true] n ++ (true :: [])))))))))),(rep [true] n)⟩ = some ⟨4,(false :: (true :: (true :: (false :: (false :: (true :: (rep [true,false,false,true] n ++ (true :: [])))))))),(true :: (true :: (rep [true] n)))⟩ := by rfl
  have h7 : run0 table (6*n) ⟨4,(false :: (true :: (true :: (false :: (false :: (true :: (rep [true,false,false,true] n ++ (true :: [])))))))),(true :: (true :: (rep [true] n)))⟩ = some ⟨4,(false :: (true :: (true :: (false :: (false :: (true :: (true :: []))))))),(rep [true,false,true,false] n ++ (true :: (true :: (rep [true] n))))⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepL table 4 [false,true,true,false,false,true] [] [true,false,false,true] [true,false,true,false] 6 (by intro L R; rfl) n (true :: []) (true :: (true :: (rep [true] n)))
  have h8 : run0 table 13 ⟨4,(false :: (true :: (true :: (false :: (false :: (true :: (true :: []))))))),(rep [true,false,true,false] n ++ (true :: (true :: (rep [true] n))))⟩ = some ⟨0,[],(false :: (true :: (false :: (true :: (false :: (true :: (false :: (true :: (false :: (rep [true,false,true,false] n ++ (true :: (true :: (rep [true] n)))))))))))))⟩ := by rfl
  have j1 := join0 h0 h1
  have j2 := join0 j1 h2
  have j3 := join0 j2 h3
  have j4 := join0 j3 h4
  have j5 := join0 j4 h5
  have j6 := join0 j5 h6
  have j7 := join0 j6 h7
  have j8 := join0 j7 h8
  rw [show ((((((((1 + 6*n) + 7) + 1*n) + 2) + 1*n) + 6) + 6*n) + 13) = 14*n+29 by omega] at j8
  have he : ⟨0,[],(false :: (true :: (false :: (true :: (false :: (true :: (false :: (true :: (false :: (rep [true,false,true,false] n ++ (true :: (true :: (rep [true] n)))))))))))))⟩ = frame (n+1) := by
    simp only [frame,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil,push]
  rw [he] at j8
  exact j8
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table frame 15 (fun n => 14*n+29) first (by intro n; omega) growth m hm
#print axioms growth
#print axioms never
end M108

namespace M466
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,4⟩)
  | 5,true => some (some ⟨false,true,1⟩)
  | _,_ => none
def frame (n : Nat) : Z0 := ⟨0,[],(true :: (true :: (true :: (true :: (true :: (true :: (rep [true,true,true,true,true,true] n)))))))⟩
theorem first : run0 table 15 ⟨0,[],[]⟩ = some (frame 0) := by rfl
theorem growth (n : Nat) : run0 table (12*n+27) (frame n) = some (frame (n+1)) := by
  have h0 : run0 table 1 ⟨0,[],(true :: (true :: (true :: (true :: (true :: (true :: (rep [true,true,true,true,true,true] n)))))))⟩ = some ⟨1,(true :: (true :: [])),(true :: (true :: (true :: (true :: (true :: (rep [true,true,true,true,true,true] n))))))⟩ := by rfl
  have h1 : run0 table (6*n) ⟨1,(true :: (true :: [])),(true :: (true :: (true :: (true :: (true :: (rep [true,true,true,true,true,true] n))))))⟩ = some ⟨1,(true :: (rep [false,true,false,true,false,true] n ++ (true :: []))),(true :: (true :: (true :: (true :: (true :: [])))))⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepR table 1 [true] [true,true,true,true,true] [true,true,true,true,true,true] [false,true,false,true,false,true] 6 (by intro L R; rfl) n (true :: []) []
  have h2 : run0 table 13 ⟨1,(true :: (rep [false,true,false,true,false,true] n ++ (true :: []))),(true :: (true :: (true :: (true :: (true :: [])))))⟩ = some ⟨4,(false :: (true :: (false :: (true :: (false :: (true :: (false :: (true :: (rep [false,true,false,true,false,true] n ++ (true :: [])))))))))),(true :: [])⟩ := by rfl
  have h3 : run0 table (6*n) ⟨4,(false :: (true :: (false :: (true :: (false :: (true :: (false :: (true :: (rep [false,true,false,true,false,true] n ++ (true :: [])))))))))),(true :: [])⟩ = some ⟨4,(false :: (true :: (false :: (true :: (false :: (true :: (false :: (true :: (true :: []))))))))),(rep [true,true,true,true,true,true] n ++ (true :: []))⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepL table 4 [false,true,false,true,false,true,false,true] [] [false,true,false,true,false,true] [true,true,true,true,true,true] 6 (by intro L R; rfl) n (true :: []) (true :: [])
  have h4 : run0 table 13 ⟨4,(false :: (true :: (false :: (true :: (false :: (true :: (false :: (true :: (true :: []))))))))),(rep [true,true,true,true,true,true] n ++ (true :: []))⟩ = some ⟨0,[],(true :: (true :: (true :: (true :: (true :: (true :: (true :: (true :: (true :: (true :: (true :: (rep [true,true,true,true,true,true] n ++ (true :: [])))))))))))))⟩ := by rfl
  have j1 := join0 h0 h1
  have j2 := join0 j1 h2
  have j3 := join0 j2 h3
  have j4 := join0 j3 h4
  rw [show ((((1 + 6*n) + 13) + 6*n) + 13) = 12*n+27 by omega] at j4
  have he : ⟨0,[],(true :: (true :: (true :: (true :: (true :: (true :: (true :: (true :: (true :: (true :: (true :: (rep [true,true,true,true,true,true] n ++ (true :: [])))))))))))))⟩ = frame (n+1) := by
    simp only [frame,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil,push]
  rw [he] at j4
  exact j4
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table frame 15 (fun n => 12*n+27) first (by intro n; omega) growth m hm
#print axioms growth
#print axioms never
end M466

namespace M787
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,4⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none
def frame (n : Nat) : Z0 := ⟨0,[],(true :: (false :: (false :: (rep [true,false,false,true,false,false] n ++ (true :: (true :: (true :: [])))))))⟩
theorem first : run0 table 15 ⟨0,[],[]⟩ = some (frame 0) := by rfl
theorem growth (n : Nat) : run0 table (24*n+33) (frame n) = some (frame (n+1)) := by
  have h0 : run0 table 1 ⟨0,[],(true :: (false :: (false :: (rep [true,false,false,true,false,false] n ++ (true :: (true :: (true :: [])))))))⟩ = some ⟨1,(true :: (true :: [])),(false :: (false :: (rep [true,false,false,true,false,false] n ++ (true :: (true :: (true :: []))))))⟩ := by rfl
  have h1 : run0 table (18*n) ⟨1,(true :: (true :: [])),(false :: (false :: (rep [true,false,false,true,false,false] n ++ (true :: (true :: (true :: []))))))⟩ = some ⟨1,(true :: (rep [true,true,true,true,true,true] n ++ (true :: []))),(false :: (false :: (true :: (true :: (true :: [])))))⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepR table 1 [true] [false,false] [true,false,false,true,false,false] [true,true,true,true,true,true] 18 (by intro L R; rfl) n (true :: []) (true :: (true :: (true :: [])))
  have h2 : run0 table 20 ⟨1,(true :: (rep [true,true,true,true,true,true] n ++ (true :: []))),(false :: (false :: (true :: (true :: (true :: [])))))⟩ = some ⟨5,(true :: (true :: (true :: (true :: (true :: (true :: (true :: (rep [true,true,true,true,true,true] n ++ (true :: []))))))))),(true :: (true :: []))⟩ := by rfl
  have h3 : run0 table (6*n) ⟨5,(true :: (true :: (true :: (true :: (true :: (true :: (true :: (rep [true,true,true,true,true,true] n ++ (true :: []))))))))),(true :: (true :: []))⟩ = some ⟨5,(true :: (true :: (true :: (true :: (true :: (true :: (true :: (true :: [])))))))),(rep [false,false,true,false,false,true] n ++ (true :: (true :: [])))⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepL table 5 [true,true,true,true,true,true,true] [] [true,true,true,true,true,true] [false,false,true,false,false,true] 6 (by intro L R; rfl) n (true :: []) (true :: (true :: []))
  have h4 : run0 table 12 ⟨5,(true :: (true :: (true :: (true :: (true :: (true :: (true :: (true :: [])))))))),(rep [false,false,true,false,false,true] n ++ (true :: (true :: [])))⟩ = some ⟨0,[],(true :: (false :: (false :: (true :: (false :: (false :: (true :: (false :: (false :: (true :: (rep [false,false,true,false,false,true] n ++ (true :: (true :: [])))))))))))))⟩ := by rfl
  have j1 := join0 h0 h1
  have j2 := join0 j1 h2
  have j3 := join0 j2 h3
  have j4 := join0 j3 h4
  rw [show ((((1 + 18*n) + 20) + 6*n) + 12) = 24*n+33 by omega] at j4
  have he : ⟨0,[],(true :: (false :: (false :: (true :: (false :: (false :: (true :: (false :: (false :: (true :: (rep [false,false,true,false,false,true] n ++ (true :: (true :: [])))))))))))))⟩ = frame (n+1) := by
    simp only [frame,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil,push]
  rw [he] at j4
  exact j4
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table frame 15 (fun n => 24*n+33) first (by intro n; omega) growth m hm
#print axioms growth
#print axioms never
end M787

namespace M106
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,4⟩)
  | _,_ => none
def frame (n : Nat) : Z0 := ⟨0,[],(false :: (rep [true,false,true,false,true,false] n ++ (true :: (false :: (true :: (false :: (true :: [])))))))⟩
theorem first : run0 table 15 ⟨0,[],[]⟩ = some (frame 0) := by rfl
theorem growth (n : Nat) : run0 table (16*n+31) (frame n) = some (frame (n+1)) := by
  have h0 : run0 table 1 ⟨0,[],(false :: (rep [true,false,true,false,true,false] n ++ (true :: (false :: (true :: (false :: (true :: [])))))))⟩ = some ⟨1,(false :: (true :: [])),(rep [true,false,true,false,true,false] n ++ (true :: (false :: (true :: (false :: (true :: []))))))⟩ := by rfl
  have h1 : run0 table (8*n) ⟨1,(false :: (true :: [])),(rep [true,false,true,false,true,false] n ++ (true :: (false :: (true :: (false :: (true :: []))))))⟩ = some ⟨1,(false :: (rep [true,false,false,true,false,true] n ++ (true :: []))),(true :: (false :: (true :: (false :: (true :: [])))))⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepR table 1 [false] [] [true,false,true,false,true,false] [true,false,false,true,false,true] 8 (by intro L R; rfl) n (true :: []) (true :: (false :: (true :: (false :: (true :: [])))))
  have h2 : run0 table 15 ⟨1,(false :: (rep [true,false,false,true,false,true] n ++ (true :: []))),(true :: (false :: (true :: (false :: (true :: [])))))⟩ = some ⟨4,(false :: (true :: (true :: (false :: (false :: (true :: (false :: (true :: (rep [true,false,false,true,false,true] n ++ (true :: [])))))))))),(true :: [])⟩ := by rfl
  have h3 : run0 table (8*n) ⟨4,(false :: (true :: (true :: (false :: (false :: (true :: (false :: (true :: (rep [true,false,false,true,false,true] n ++ (true :: [])))))))))),(true :: [])⟩ = some ⟨4,(false :: (true :: (true :: (false :: (false :: (true :: (false :: (true :: (true :: []))))))))),(rep [true,false,true,false,true,false] n ++ (true :: []))⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepL table 4 [false,true,true,false,false,true,false,true] [] [true,false,false,true,false,true] [true,false,true,false,true,false] 8 (by intro L R; rfl) n (true :: []) (true :: [])
  have h4 : run0 table 15 ⟨4,(false :: (true :: (true :: (false :: (false :: (true :: (false :: (true :: (true :: []))))))))),(rep [true,false,true,false,true,false] n ++ (true :: []))⟩ = some ⟨0,[],(false :: (true :: (false :: (true :: (false :: (true :: (false :: (true :: (false :: (true :: (false :: (rep [true,false,true,false,true,false] n ++ (true :: [])))))))))))))⟩ := by rfl
  have j1 := join0 h0 h1
  have j2 := join0 j1 h2
  have j3 := join0 j2 h3
  have j4 := join0 j3 h4
  rw [show ((((1 + 8*n) + 15) + 8*n) + 15) = 16*n+31 by omega] at j4
  have he : ⟨0,[],(false :: (true :: (false :: (true :: (false :: (true :: (false :: (true :: (false :: (true :: (false :: (rep [true,false,true,false,true,false] n ++ (true :: [])))))))))))))⟩ = frame (n+1) := by
    simp only [frame,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil,push]
  rw [he] at j4
  exact j4
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table frame 15 (fun n => 16*n+31) first (by intro n; omega) growth m hm
#print axioms growth
#print axioms never
end M106

namespace M381
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,4⟩)
  | _,_ => none
def frame (n : Nat) : Z0 := ⟨0,[],(true :: (false :: (rep [true,false,true,false] n ++ (true :: (false :: (true :: (true :: [])))))))⟩
theorem first : run0 table 15 ⟨0,[],[]⟩ = some (frame 0) := by rfl
theorem growth (n : Nat) : run0 table (14*n+28) (frame n) = some (frame (n+1)) := by
  have h0 : run0 table 2 ⟨0,[],(true :: (false :: (rep [true,false,true,false] n ++ (true :: (false :: (true :: (true :: [])))))))⟩ = some ⟨2,(false :: (false :: (true :: []))),(rep [true,false,true,false] n ++ (true :: (false :: (true :: (true :: [])))))⟩ := by rfl
  have h1 : run0 table (6*n) ⟨2,(false :: (false :: (true :: []))),(rep [true,false,true,false] n ++ (true :: (false :: (true :: (true :: [])))))⟩ = some ⟨2,(false :: (rep [true,false,true,false] n ++ (false :: (true :: [])))),(true :: (false :: (true :: (true :: []))))⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepR table 2 [false] [] [true,false,true,false] [true,false,true,false] 6 (by intro L R; rfl) n (false :: (true :: [])) (true :: (false :: (true :: (true :: []))))
  have h2 : run0 table 11 ⟨2,(false :: (rep [true,false,true,false] n ++ (false :: (true :: [])))),(true :: (false :: (true :: (true :: []))))⟩ = some ⟨4,(true :: (false :: (true :: (false :: (true :: (false :: (rep [true,false,true,false] n ++ (false :: (true :: []))))))))),(true :: [])⟩ := by rfl
  have h3 : run0 table (8*n) ⟨4,(true :: (false :: (true :: (false :: (true :: (false :: (rep [true,false,true,false] n ++ (false :: (true :: []))))))))),(true :: [])⟩ = some ⟨4,(true :: (false :: (true :: (false :: (true :: (false :: (false :: (true :: [])))))))),(rep [false,true,false,true] n ++ (true :: []))⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepL table 4 [true,false,true,false,true,false] [] [true,false,true,false] [false,true,false,true] 8 (by intro L R; rfl) n (false :: (true :: [])) (true :: [])
  have h4 : run0 table 15 ⟨4,(true :: (false :: (true :: (false :: (true :: (false :: (false :: (true :: [])))))))),(rep [false,true,false,true] n ++ (true :: []))⟩ = some ⟨0,[],(true :: (false :: (true :: (false :: (true :: (false :: (true :: (false :: (true :: (rep [false,true,false,true] n ++ (true :: [])))))))))))⟩ := by rfl
  have j1 := join0 h0 h1
  have j2 := join0 j1 h2
  have j3 := join0 j2 h3
  have j4 := join0 j3 h4
  rw [show ((((2 + 6*n) + 11) + 8*n) + 15) = 14*n+28 by omega] at j4
  have he : ⟨0,[],(true :: (false :: (true :: (false :: (true :: (false :: (true :: (false :: (true :: (rep [false,true,false,true] n ++ (true :: [])))))))))))⟩ = frame (n+1) := by
    simp only [frame,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil,push]
  rw [he] at j4
  exact j4
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table frame 15 (fun n => 14*n+28) first (by intro n; omega) growth m hm
#print axioms growth
#print axioms never
end M381
end BB6.Agent9Raw55OLF1RE
