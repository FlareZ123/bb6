import F224PendingAgent46
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent46F224Mixed
open BB6.Agent46Raw131F224 BB6.Agent40F224Clock BB6.Agent46F224Pending

theorem transfer13_1 (R : List Bool) :
    Pending ([true,false,true,true,true,false,true,false] ++ R) ([true,true,true,false,true,true,true,false,true,false,true,false] ++ R) 15 := by
  refine ⟨[false,true,true,true,false,true,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock true ([true,false,true,true,true,false,true,false] ++ R)
      ([false,true,true,true,false,true,false,true,false] ++ R) 10 := (.oneE (.turn1 ([true,false,true,false] ++ R)))
  exact h.macro

theorem transfer13_2 (R : List Bool) :
    Pending ([true,true,true,false,true,true,true,false,true,false,true,false] ++ R) ([true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false] ++ R) 19 := by
  refine ⟨[false,true,false,true,true,true,false,true,false,true,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock true ([true,true,true,false,true,true,true,false,true,false,true,false] ++ R)
      ([false,true,false,true,true,true,false,true,false,true,false,true,false] ++ R) 14 := (.oneE (.oneG (.oneE (.turn1 ([true,false,true,false,true,false] ++ R)))))
  exact h.macro

theorem transfer13_3 {R V c} (h : Pending R V c) :
    Pending ([true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false] ++ R) ([true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false] ++ V) (44+c) := by
  obtain ⟨S,hm,rfl⟩ := h
  obtain ⟨g,d,hg,hd⟩ := macro_word_clock hm
  refine ⟨[false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,true] ++ S, ?_, rfl⟩
  have H := macro_count_pairs hg [3,3,1]
  change Macro ([true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false] ++ R) ([false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,true] ++ S)
      (d+3+2*modeNat g+44) at H
  simpa [hd,Nat.add_comm] using H

theorem transfer13 {R V c} (h : Pending R V c) :
    PendingChain ([true,false,true,true,true,false,true,false] ++ R) ([true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false] ++ V)
      3 (78+c) := by
  have H := (PendingChain.cons (transfer13_1 R) (PendingChain.cons (transfer13_2 R) (PendingChain.cons (transfer13_3 h) (PendingChain.nil _))))
  have he : 15+(19+(44+c+0)) = 78+c := by omega
  rw [he] at H
  exact H

theorem transfer14_1 (R : List Bool) :
    Pending ([true,false,true,true,true,true,false,true,false] ++ R) ([true,true,true,false,true,true,true,false,true,true,false,true,false] ++ R) 15 := by
  refine ⟨[false,true,true,true,false,true,true,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock true ([true,false,true,true,true,true,false,true,false] ++ R)
      ([false,true,true,true,false,true,true,false,true,false] ++ R) 10 := (.oneE (.turn1 ([true,true,false,true,false] ++ R)))
  exact h.macro

theorem transfer14_2 (R : List Bool) :
    Pending ([true,true,true,false,true,true,true,false,true,true,false,true,false] ++ R) ([true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false] ++ R) 19 := by
  refine ⟨[false,true,false,true,true,true,false,true,false,true,true,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock true ([true,true,true,false,true,true,true,false,true,true,false,true,false] ++ R)
      ([false,true,false,true,true,true,false,true,false,true,true,false,true,false] ++ R) 14 := (.oneE (.oneG (.oneE (.turn1 ([true,false,true,true,false,true,false] ++ R)))))
  exact h.macro

theorem transfer14_3 {R V c} (h : Pending R V c) :
    Pending ([true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false] ++ R) ([true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false] ++ V) (44+c) := by
  obtain ⟨S,hm,rfl⟩ := h
  obtain ⟨g,d,hg,hd⟩ := macro_word_clock hm
  refine ⟨[false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,true,true] ++ S, ?_, rfl⟩
  have H := macro_count_pairs hg [3,3,2]
  change Macro ([true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false] ++ R) ([false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,true,true] ++ S)
      (d+3+2*modeNat g+44) at H
  simpa [hd,Nat.add_comm] using H

theorem transfer14 {R V c} (h : Pending R V c) :
    PendingChain ([true,false,true,true,true,true,false,true,false] ++ R) ([true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false] ++ V)
      3 (78+c) := by
  have H := (PendingChain.cons (transfer14_1 R) (PendingChain.cons (transfer14_2 R) (PendingChain.cons (transfer14_3 h) (PendingChain.nil _))))
  have he : 15+(19+(44+c+0)) = 78+c := by omega
  rw [he] at H
  exact H

theorem transfer23_1 (R : List Bool) :
    Pending ([true,true,false,true,true,true,false,true,false] ++ R) ([true,true,true,true,false,true,true,true,false,true,false,true,false] ++ R) 15 := by
  refine ⟨[true,false,true,true,true,false,true,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock false ([true,true,false,true,true,true,false,true,false] ++ R)
      ([true,false,true,true,true,false,true,false,true,false] ++ R) 12 := (.oneG (.oneE (.turn1 ([true,false,true,false] ++ R))))
  exact h.macro

theorem transfer23_2 (R : List Bool) :
    Pending ([true,true,true,true,false,true,true,true,false,true,false,true,false] ++ R) ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false] ++ R) 19 := by
  refine ⟨[true,false,true,false,true,true,true,false,true,false,true,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock false ([true,true,true,true,false,true,true,true,false,true,false,true,false] ++ R)
      ([true,false,true,false,true,true,true,false,true,false,true,false,true,false] ++ R) 16 := (.oneG (.oneE (.oneG (.oneE (.turn1 ([true,false,true,false,true,false] ++ R))))))
  exact h.macro

theorem transfer23_3 {R V c} (h : Pending R V c) :
    Pending ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false] ++ R) ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false] ++ V) (44+c) := by
  obtain ⟨S,hm,rfl⟩ := h
  obtain ⟨g,d,hg,hd⟩ := macro_word_clock hm
  refine ⟨[true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,true] ++ S, ?_, rfl⟩
  have H := macro_count_pairs hg [4,3,1]
  change Macro ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false] ++ R) ([true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,true] ++ S)
      (d+3+2*modeNat g+44) at H
  simpa [hd,Nat.add_comm] using H

theorem transfer23 {R V c} (h : Pending R V c) :
    PendingChain ([true,true,false,true,true,true,false,true,false] ++ R) ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false] ++ V)
      3 (78+c) := by
  have H := (PendingChain.cons (transfer23_1 R) (PendingChain.cons (transfer23_2 R) (PendingChain.cons (transfer23_3 h) (PendingChain.nil _))))
  have he : 15+(19+(44+c+0)) = 78+c := by omega
  rw [he] at H
  exact H

theorem transfer24_1 (R : List Bool) :
    Pending ([true,true,false,true,true,true,true,false,true,false] ++ R) ([true,true,true,true,false,true,true,true,false,true,true,false,true,false] ++ R) 15 := by
  refine ⟨[true,false,true,true,true,false,true,true,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock false ([true,true,false,true,true,true,true,false,true,false] ++ R)
      ([true,false,true,true,true,false,true,true,false,true,false] ++ R) 12 := (.oneG (.oneE (.turn1 ([true,true,false,true,false] ++ R))))
  exact h.macro

theorem transfer24_2 (R : List Bool) :
    Pending ([true,true,true,true,false,true,true,true,false,true,true,false,true,false] ++ R) ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false] ++ R) 19 := by
  refine ⟨[true,false,true,false,true,true,true,false,true,false,true,true,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock false ([true,true,true,true,false,true,true,true,false,true,true,false,true,false] ++ R)
      ([true,false,true,false,true,true,true,false,true,false,true,true,false,true,false] ++ R) 16 := (.oneG (.oneE (.oneG (.oneE (.turn1 ([true,false,true,true,false,true,false] ++ R))))))
  exact h.macro

theorem transfer24_3 {R V c} (h : Pending R V c) :
    Pending ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false] ++ R) ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false] ++ V) (44+c) := by
  obtain ⟨S,hm,rfl⟩ := h
  obtain ⟨g,d,hg,hd⟩ := macro_word_clock hm
  refine ⟨[true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,true,true] ++ S, ?_, rfl⟩
  have H := macro_count_pairs hg [4,3,2]
  change Macro ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false] ++ R) ([true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,true,true] ++ S)
      (d+3+2*modeNat g+44) at H
  simpa [hd,Nat.add_comm] using H

theorem transfer24 {R V c} (h : Pending R V c) :
    PendingChain ([true,true,false,true,true,true,true,false,true,false] ++ R) ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false] ++ V)
      3 (78+c) := by
  have H := (PendingChain.cons (transfer24_1 R) (PendingChain.cons (transfer24_2 R) (PendingChain.cons (transfer24_3 h) (PendingChain.nil _))))
  have he : 15+(19+(44+c+0)) = 78+c := by omega
  rw [he] at H
  exact H

theorem transfer33_1 (R : List Bool) :
    Pending ([true,true,true,false,true,true,true,false,true,false] ++ R) ([true,true,true,false,true,false,true,true,true,false,true,false,true,false] ++ R) 19 := by
  refine ⟨[false,true,false,true,true,true,false,true,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock true ([true,true,true,false,true,true,true,false,true,false] ++ R)
      ([false,true,false,true,true,true,false,true,false,true,false] ++ R) 14 := (.oneE (.oneG (.oneE (.turn1 ([true,false,true,false] ++ R)))))
  exact h.macro

theorem transfer33 (R : List Bool) :
    PendingChain ([true,true,true,false,true,true,true,false,true,false] ++ R) ([true,true,true,false,true,false,true,true,true,false,true,false,true,false] ++ R)
      1 (19) := by
  have H := (PendingChain.cons (transfer33_1 R) (PendingChain.nil _))
  exact H

theorem transfer34_1 (R : List Bool) :
    Pending ([true,true,true,false,true,true,true,true,false,true,false] ++ R) ([true,true,true,false,true,false,true,true,true,false,true,true,false,true,false] ++ R) 19 := by
  refine ⟨[false,true,false,true,true,true,false,true,true,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock true ([true,true,true,false,true,true,true,true,false,true,false] ++ R)
      ([false,true,false,true,true,true,false,true,true,false,true,false] ++ R) 14 := (.oneE (.oneG (.oneE (.turn1 ([true,true,false,true,false] ++ R)))))
  exact h.macro

theorem transfer34_2 (R : List Bool) :
    Pending ([true,true,true,false,true,false,true,true,true,false,true,true,false,true,false] ++ R) ([true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,false,true,false] ++ R) 35 := by
  refine ⟨[false,true,false,true,true,true,false,true,false,true,true,true,false,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock true ([true,true,true,false,true,false,true,true,true,false,true,true,false,true,false] ++ R)
      ([false,true,false,true,true,true,false,true,false,true,true,true,false,false,true,false] ++ R) 30 := (.oneE (.oneG (.oneE (.block (.oneE (.oneG (.oneE (.turn1 ([false,true,false] ++ R)))))))))
  exact h.macro

theorem transfer34_3 (R : List Bool) :
    Pending ([true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,false,true,false] ++ R) ([true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false] ++ R) 47 := by
  refine ⟨[false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock true ([true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,false,true,false] ++ R)
      ([false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false] ++ R) 42 := (.oneE (.oneG (.oneE (.block (.oneE (.oneG (.oneE (.block (.oneG (.oneE (.oneG (.turn2 ([false] ++ R)))))))))))))
  exact h.macro

theorem transfer34_4 {R V c} (h : Pending R V c) :
    Pending ([true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false] ++ R) ([true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,true,true,false] ++ V) (60+c) := by
  obtain ⟨S,hm,rfl⟩ := h
  obtain ⟨g,d,hg,hd⟩ := macro_word_clock hm
  refine ⟨[false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,true,true,false,true,true,true] ++ S, ?_, rfl⟩
  have H := macro_count_pairs hg [3,3,4,1]
  change Macro ([true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false] ++ R) ([false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,true,true,false,true,true,true] ++ S)
      (d+3+2*modeNat g+60) at H
  simpa [hd,Nat.add_comm] using H

theorem transfer34 {R V c} (h : Pending R V c) :
    PendingChain ([true,true,true,false,true,true,true,true,false,true,false] ++ R) ([true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,true,true,false] ++ V)
      4 (161+c) := by
  have H := (PendingChain.cons (transfer34_1 R) (PendingChain.cons (transfer34_2 R) (PendingChain.cons (transfer34_3 R) (PendingChain.cons (transfer34_4 h) (PendingChain.nil _)))))
  have he : 19+(35+(47+(60+c+0))) = 161+c := by omega
  rw [he] at H
  exact H

theorem transfer43_1 (R : List Bool) :
    Pending ([true,true,true,true,false,true,true,true,false,true,false] ++ R) ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,false] ++ R) 19 := by
  refine ⟨[true,false,true,false,true,true,true,false,true,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock false ([true,true,true,true,false,true,true,true,false,true,false] ++ R)
      ([true,false,true,false,true,true,true,false,true,false,true,false] ++ R) 16 := (.oneG (.oneE (.oneG (.oneE (.turn1 ([true,false,true,false] ++ R))))))
  exact h.macro

theorem transfer43 (R : List Bool) :
    PendingChain ([true,true,true,true,false,true,true,true,false,true,false] ++ R) ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,false] ++ R)
      1 (19) := by
  have H := (PendingChain.cons (transfer43_1 R) (PendingChain.nil _))
  exact H

theorem transfer44_1 (R : List Bool) :
    Pending ([true,true,true,true,false,true,true,true,true,false,true,false] ++ R) ([true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false] ++ R) 19 := by
  refine ⟨[true,false,true,false,true,true,true,false,true,true,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock false ([true,true,true,true,false,true,true,true,true,false,true,false] ++ R)
      ([true,false,true,false,true,true,true,false,true,true,false,true,false] ++ R) 16 := (.oneG (.oneE (.oneG (.oneE (.turn1 ([true,true,false,true,false] ++ R))))))
  exact h.macro

theorem transfer44_2 (R : List Bool) :
    Pending ([true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false] ++ R) ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,false,true,false] ++ R) 35 := by
  refine ⟨[true,false,true,false,true,true,true,false,true,false,true,true,true,false,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock false ([true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false] ++ R)
      ([true,false,true,false,true,true,true,false,true,false,true,true,true,false,false,true,false] ++ R) 32 := (.oneG (.oneE (.oneG (.oneE (.block (.oneE (.oneG (.oneE (.turn1 ([false,true,false] ++ R))))))))))
  exact h.macro

theorem transfer44_3 (R : List Bool) :
    Pending ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,false,true,false] ++ R) ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false] ++ R) 47 := by
  refine ⟨[true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false] ++ R, ?_, rfl⟩
  have h : WordClock false ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,false,true,false] ++ R)
      ([true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false] ++ R) 44 := (.oneG (.oneE (.oneG (.oneE (.block (.oneE (.oneG (.oneE (.block (.oneG (.oneE (.oneG (.turn2 ([false] ++ R))))))))))))))
  exact h.macro

theorem transfer44_4 {R V c} (h : Pending R V c) :
    Pending ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false] ++ R) ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,true,true,false] ++ V) (60+c) := by
  obtain ⟨S,hm,rfl⟩ := h
  obtain ⟨g,d,hg,hd⟩ := macro_word_clock hm
  refine ⟨[true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,true,true,false,true,true,true] ++ S, ?_, rfl⟩
  have H := macro_count_pairs hg [4,3,4,1]
  change Macro ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false] ++ R) ([true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,true,true,false,true,true,true] ++ S)
      (d+3+2*modeNat g+60) at H
  simpa [hd,Nat.add_comm] using H

theorem transfer44 {R V c} (h : Pending R V c) :
    PendingChain ([true,true,true,true,false,true,true,true,true,false,true,false] ++ R) ([true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,true,true,false] ++ V)
      4 (161+c) := by
  have H := (PendingChain.cons (transfer44_1 R) (PendingChain.cons (transfer44_2 R) (PendingChain.cons (transfer44_3 R) (PendingChain.cons (transfer44_4 h) (PendingChain.nil _)))))
  have he : 19+(35+(47+(60+c+0))) = 161+c := by omega
  rw [he] at H
  exact H

#print axioms transfer13
#print axioms transfer14
#print axioms transfer23
#print axioms transfer24
#print axioms transfer33
#print axioms transfer34
#print axioms transfer43
#print axioms transfer44
end BB6.Agent46F224Mixed
