import F224Queue
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent46F224Pending
open BB6.Agent46Raw131F224 BB6.Agent40F224Clock

def pending3 : List Bool := [true,true,true]
def normal (bs : List Bool) : List Bool := runWord (tileRuns bs)
def w (a : Nat) : List Bool := runWord [a]
def aw : List Bool := w 3 ++ w 1
def zw : List Bool := w 0 ++ w 1
def powA (m : Nat) : List Bool := normal (List.replicate m false)

/-- Pending-three is a costed ordinary macro, with three output ones
    attached before its first zero. No new machine semantics. -/
def Pending (R V : List Bool) (n : Nat) : Prop :=
  ∃ S, Macro R S n ∧ V = pending3 ++ S

inductive PendingChain : List Bool → List Bool → Nat → Nat → Prop
  | nil (R) : PendingChain R R 0 0
  | cons {R S T k c d} : Pending R S c → PendingChain S T k d →
      PendingChain R T (k+1) (c+d)

theorem pending_prefix {R V c} (h : Pending R V c) (bs : List Bool) :
    Pending (normal bs ++ R) (normal bs ++ V) (16*bs.length+c) := by
  obtain ⟨S,hm,rfl⟩ := h
  obtain ⟨g,d,hg,hd⟩ := macro_word_clock hm
  have H := macro_count_tiles hg bs
  rw [pairWord_eq_runs] at H
  refine ⟨pairOut (bs.map tileCount) ++ S,?_,?_⟩
  · simpa [normal,hd,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using H
  · simpa [normal,pending3] using (normal_span_body bs S).symm

theorem zero_prefix {R V c} (h : Pending R V c) (bs : List Bool) :
    Macro (zw ++ normal bs ++ R) (normal bs ++ V) (8+16*bs.length+c) := by
  obtain ⟨S,hm,rfl⟩ := h
  obtain ⟨g,d,hg,hd⟩ := macro_word_clock hm
  have H := macro_count_pairs hg (0::bs.map tileCount)
  have he : pairWeight (0::bs.map tileCount) = 8+16*bs.length := by
    change 0+8+0+pairWeight (bs.map tileCount) = _
    rw [normal_weight]
  rw [he] at H
  change Macro ([false,true,false] ++ (pairWord (bs.map tileCount) ++ R))
    (List.replicate 3 true ++ (pairOut (bs.map tileCount) ++ S)) _ at H
  rw [pairWord_eq_runs,normal_span_body] at H
  simpa [normal,zw,w,runWord,pending3,hd,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using H

theorem a_prefix {R V c} (h : Pending R V c) (bs : List Bool) :
    Macro (normal (false::bs) ++ R) (zw ++ normal bs ++ V) (16*(bs.length+1)+c) := by
  obtain ⟨S,hm,rfl⟩ := h
  obtain ⟨g,d,hg,hd⟩ := macro_word_clock hm
  have H := macro_count_tiles hg (false::bs)
  rw [pairWord_eq_runs] at H
  have he := normal_span 0 false bs S
  simp only [List.replicate_zero,List.nil_append,modeNat,Bool.false_eq_true,if_false,Nat.zero_add] at he
  rw [he] at H
  simpa [normal,zw,w,runWord,pending3,hd,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using H

theorem powA_zero : powA 0 = [] := rfl
theorem powA_succ (m : Nat) : powA (m+1) = aw ++ powA m := by
  simp [powA,normal,List.replicate_succ,tileRuns,runWord,aw,w,tileCount,modeNat]
theorem powA_add (m n : Nat) : powA (m+n) = powA m ++ powA n := by
  induction m with
  | zero => simp [powA_zero]
  | succ m ih =>
    rw [show (m+1)+n = (m+n)+1 by omega,powA_succ,ih,powA_succ,List.append_assoc]
theorem powA_two_right (m : Nat) : powA (m+2) = powA m ++ aw ++ aw := by
  rw [powA_add, show powA 2 = aw ++ aw by rfl, List.append_assoc]

theorem pendingA {R V c} (h : Pending R V c) (m : Nat) :
    Pending (powA m ++ R) (powA m ++ V) (16*m+c) := by
  simpa [powA] using pending_prefix h (List.replicate m false)
theorem zeroA {R V c} (h : Pending R V c) (m : Nat) :
    Macro (zw ++ powA m ++ R) (powA m ++ V) (8+16*m+c) := by
  simpa [powA] using zero_prefix h (List.replicate m false)
theorem headA {R V c} (h : Pending R V c) (m : Nat) :
    Macro (powA (m+1) ++ R) (zw ++ powA m ++ V) (16*(m+1)+c) := by
  simpa [powA,List.replicate_succ] using a_prefix h (List.replicate m false)

theorem headA_two {R V W c d} (h : Pending R V c) (h' : Pending V W d) (m : Nat) :
    MacroChain (powA (m+1) ++ R) (powA m ++ W) 2 (32*m+24+c+d) := by
  have h1 := headA h m
  have h2 := zeroA h' m
  have hh := MacroChain.cons h1 (MacroChain.cons h2 (MacroChain.nil _))
  have he : 16*(m+1)+c + (8+16*m+d+0) = 32*m+24+c+d := by omega
  rw [he] at hh
  exact hh

theorem pending33 (R : List Bool) :
    Pending (w 3 ++ w 3 ++ R) (aw ++ aw ++ R) 19 := by
  refine ⟨[false,true,false,true,true,true,false,true,false] ++ R,?_,rfl⟩
  have h : WordClock true (w 3 ++ w 3 ++ R)
      ([false,true,false,true,true,true,false,true,false] ++ R) 14 :=
    .oneE (.oneG (.oneE (.turn1 (true::false::R))))
  exact h.macro

theorem pending13 (R : List Bool) :
    Pending (w 1 ++ w 3 ++ R) (w 3 ++ aw ++ R) 15 := by
  refine ⟨[false,true,true,true,false,true,false] ++ R,?_,rfl⟩
  have h : WordClock true (w 1 ++ w 3 ++ R)
      ([false,true,true,true,false,true,false] ++ R) 10 :=
    .oneE (.turn1 (true::false::R))
  exact h.macro

theorem pending11 {R V c} (h : Pending R V c) :
    Pending (w 1 ++ w 1 ++ R) (w 3 ++ V) (12+c) := by
  obtain ⟨S,hm,rfl⟩ := h
  obtain ⟨g,d,hg,hd⟩ := macro_word_clock hm
  refine ⟨[false,true,true,true] ++ S,?_,rfl⟩
  have H := macro_count_pairs hg [1]
  change Macro (w 1 ++ w 1 ++ R) ([false,true,true,true] ++ S)
    (d+3+2*modeNat g+12) at H
  simpa [hd,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using H

/-- Four actual root sweeps. The deeper suffix undergoes one pending step;
    the first three sweeps do not inspect it. n=l+2 is the right A count. -/
theorem outer_four {R V c} (h : Pending R V c) (m l : Nat) :
    MacroChain (zw ++ powA m ++ w 3 ++ powA (l+2) ++ R)
      (zw ++ powA (m+2) ++ w 3 ++ powA l ++ V) 4
      (64*m+16*l+177+c) := by
  have h1 : Macro (zw ++ powA m ++ w 3 ++ powA (l+2) ++ R)
      (powA (m+2) ++ w 1 ++ powA (l+1) ++ R) (16*m+27) := by
    rw [powA_two_right m,powA_succ (l+1)]
    have q := zeroA (pending33 (w 1 ++ powA (l+1) ++ R)) m
    have he : 8+16*m+19 = 16*m+27 := by omega
    rw [he] at q
    simpa [aw,List.append_assoc] using q
  have h2 : Macro (powA (m+2) ++ w 1 ++ powA (l+1) ++ R)
      (zw ++ powA (m+1) ++ w 3 ++ aw ++ w 1 ++ powA l ++ R) (16*m+47) := by
    rw [powA_succ l]
    have q := headA (pending13 (w 1 ++ powA l ++ R)) (m+1)
    have he : 16*(m+1+1)+15 = 16*m+47 := by omega
    rw [he] at q
    simpa [aw,List.append_assoc] using q
  have h3 : Macro (zw ++ powA (m+1) ++ w 3 ++ aw ++ w 1 ++ powA l ++ R)
      (powA (m+3) ++ w 1 ++ w 1 ++ powA l ++ R) (16*m+43) := by
    rw [show m+3=(m+1)+2 by omega,powA_two_right (m+1)]
    have q := zeroA (pending33 (w 1 ++ w 1 ++ powA l ++ R)) (m+1)
    have he : 8+16*(m+1)+19 = 16*m+43 := by omega
    rw [he] at q
    simpa [aw,List.append_assoc] using q
  have h4 : Macro (powA (m+3) ++ w 1 ++ w 1 ++ powA l ++ R)
      (zw ++ powA (m+2) ++ w 3 ++ powA l ++ V)
      (16*(m+2+1)+(12+(16*l+c))) := by
    have q := headA (pending11 (pendingA h l)) (m+2)
    simpa [List.append_assoc,show m+2+1=m+3 by omega] using q
  have hh := MacroChain.cons h1 (MacroChain.cons h2
    (MacroChain.cons h3 (MacroChain.cons h4 (MacroChain.nil _))))
  have he : (16*m+27)+((16*m+47)+((16*m+43)+
      (16*(m+2+1)+(12+(16*l+c))+0))) = 64*m+16*l+177+c := by omega
  rw [he] at hh
  exact hh

/-- Four pending steps. Four newly emitted A tiles are frozen in the prefix.
    The arbitrary deeper suffix again advances by one pending step. -/
theorem inner_four {R V c} (h : Pending R V c) (m l : Nat) :
    PendingChain (powA m ++ w 3 ++ powA (l+2) ++ R)
      (powA (m+4) ++ w 3 ++ powA l ++ V) 4
      (64*m+16*l+193+c) := by
  have h1 : Pending (powA m ++ w 3 ++ powA (l+2) ++ R)
      (powA (m+2) ++ w 1 ++ powA (l+1) ++ R) (16*m+19) := by
    rw [powA_two_right m,powA_succ (l+1)]
    simpa [aw,List.append_assoc] using
      pendingA (pending33 (w 1 ++ powA (l+1) ++ R)) m
  have h2 : Pending (powA (m+2) ++ w 1 ++ powA (l+1) ++ R)
      (powA (m+2) ++ w 3 ++ aw ++ w 1 ++ powA l ++ R) (16*m+47) := by
    rw [powA_succ l]
    have q := pendingA (pending13 (w 1 ++ powA l ++ R)) (m+2)
    have he : 16*(m+2)+15 = 16*m+47 := by omega
    rw [he] at q
    simpa [aw,List.append_assoc] using q
  have h3 : Pending (powA (m+2) ++ w 3 ++ aw ++ w 1 ++ powA l ++ R)
      (powA (m+4) ++ w 1 ++ w 1 ++ powA l ++ R) (16*m+51) := by
    rw [show m+4=(m+2)+2 by omega,powA_two_right (m+2)]
    have q := pendingA (pending33 (w 1 ++ w 1 ++ powA l ++ R)) (m+2)
    have he : 16*(m+2)+19 = 16*m+51 := by omega
    rw [he] at q
    simpa [aw,List.append_assoc] using q
  have h4 : Pending (powA (m+4) ++ w 1 ++ w 1 ++ powA l ++ R)
      (powA (m+4) ++ w 3 ++ powA l ++ V)
      (16*(m+4)+(12+(16*l+c))) := by
    simpa [List.append_assoc] using pendingA (pending11 (pendingA h l)) (m+4)
  have hh := PendingChain.cons h1 (PendingChain.cons h2
    (PendingChain.cons h3 (PendingChain.cons h4 (PendingChain.nil _))))
  have he : (16*m+19)+((16*m+47)+((16*m+51)+
      (16*(m+4)+(12+(16*l+c))+0))) = 64*m+16*l+193+c := by omega
  rw [he] at hh
  exact hh

#print axioms pending_prefix
#print axioms zero_prefix
#print axioms a_prefix
#print axioms headA_two
#print axioms outer_four
#print axioms inner_four
end BB6.Agent46F224Pending
