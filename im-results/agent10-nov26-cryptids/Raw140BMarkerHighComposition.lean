import Raw140BMarkerCounterEntry
import Raw140BMarkerCover
import Raw140SiblingBSeed
import Raw140DoubleCore

namespace Raw140BMarkerHighComposition
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double Raw140VariantTransfer
open Raw140BMarker Raw140BMarkerCover Raw140SiblingBSeed Raw140BMarkerCounterEntry
open Raw14042BGeneral
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem rank_pair_unique (n n' : Nat) (s s' : Tail)
    (h : 6*n' + rank s' = 6*n + rank s) :
    n' = n ∧ s' = s := by
  have hlt := rank_lt s
  have hlt' := rank_lt s'
  have hn : n' = n := by omega
  have hr : rank s' = rank s := by omega
  have hs : s' = s := by
    cases s <;> cases s' <;> simp [rank] at hr ⊢
  exact ⟨hn, hs⟩

/-- Specialize the high 43 theorem when its rank drain is zero. -/
theorem high43_frontier (n : Nat) (s : Tail) (X : List Sym)
    (hr : rounds n s = 0) :
    Reach Raw140VariantTransfer.M43 (boundary 1 true (U 5 7 ++ X) (counter (n+1) s))
      (frontier 1 0 7 n s X) := by
  obtain ⟨n',s',hn',hbal,hhigh⟩ :=
    Raw140BMarkerCover.high43_post 7 n s X (by omega)
  have hpair := rank_pair_unique n n' s s' (by simpa [hr] using hbal)
  rcases hpair with ⟨rfl,rfl⟩
  simpa [frontier2, exceptional, rounds, hr] using hhigh

/-- The corresponding specialization for sibling 74. -/
theorem high74_frontier (n : Nat) (s : Tail) (X : List Sym)
    (hr : rounds n s = 0) :
    Reach Raw140VariantTransfer.M74 (boundary 1 true (U 5 7 ++ X) (counter (n+1) s))
      (frontier 1 0 7 n s X) := by
  obtain ⟨n',s',hn',hbal,hhigh⟩ :=
    Raw140BMarkerCover.high74_post 7 n s X (by omega)
  have hpair := rank_pair_unique n n' s s' (by simpa [hr] using hbal)
  rcases hpair with ⟨rfl,rfl⟩
  simpa [frontier2, exceptional, rounds, hr] using hhigh

theorem high43_frontier6421 (X : List Sym) :
    Reach Raw140VariantTransfer.M43 (boundary 1 true (U 5 7 ++ X) (counter 1 .s6421))
      (frontier 1 0 7 0 .s6421 X) := by
  simpa using high43_frontier 0 .s6421 X (by norm_num [rounds, rank])

theorem high43_frontier6405 (X : List Sym) :
    Reach Raw140VariantTransfer.M43 (boundary 1 true (U 5 7 ++ X) (counter 1 .s6405))
      (frontier 1 0 7 0 .s6405 X) := by
  simpa using high43_frontier 0 .s6405 X (by norm_num [rounds, rank])

theorem high43_frontier64 (X : List Sym) :
    Reach Raw140VariantTransfer.M43 (boundary 1 true (U 5 7 ++ X) (counter 2 .s64))
      (frontier 1 0 7 1 .s64 X) := by
  simpa using high43_frontier 1 .s64 X (by norm_num [rounds, rank])

theorem high43_frontier6221 (X : List Sym) :
    Reach Raw140VariantTransfer.M43 (boundary 1 true (U 5 7 ++ X) (counter 2 .s6221))
      (frontier 1 0 7 1 .s6221 X) := by
  simpa using high43_frontier 1 .s6221 X (by norm_num [rounds, rank])

theorem high74_frontier6421 (X : List Sym) :
    Reach Raw140VariantTransfer.M74 (boundary 1 true (U 5 7 ++ X) (counter 1 .s6421))
      (frontier 1 0 7 0 .s6421 X) := by
  simpa using high74_frontier 0 .s6421 X (by norm_num [rounds, rank])

theorem high74_frontier6405 (X : List Sym) :
    Reach Raw140VariantTransfer.M74 (boundary 1 true (U 5 7 ++ X) (counter 1 .s6405))
      (frontier 1 0 7 0 .s6405 X) := by
  simpa using high74_frontier 0 .s6405 X (by norm_num [rounds, rank])

theorem high74_frontier64 (X : List Sym) :
    Reach Raw140VariantTransfer.M74 (boundary 1 true (U 5 7 ++ X) (counter 2 .s64))
      (frontier 1 0 7 1 .s64 X) := by
  simpa using high74_frontier 1 .s64 X (by norm_num [rounds, rank])

theorem high74_frontier6221 (X : List Sym) :
    Reach Raw140VariantTransfer.M74 (boundary 1 true (U 5 7 ++ X) (counter 2 .s6221))
      (frontier 1 0 7 1 .s6221 X) := by
  simpa using high74_frontier 1 .s6221 X (by norm_num [rounds, rank])

/-- Compose high 43, the arbitrary-frame low prefix, and BGeneral's exitFront. -/
theorem high43_6421_to_bGeneral (j m : Nat) (X : List Sym) :
    Reach Raw140VariantTransfer.M43
      (boundary 1 true (U 5 7 ++ (U 3 (j+1) ++ AB (m+1) ++ X))
        (counter 1 .s6421))
      (boundary 4 true (S 3::S 3::S 3::X)
        (S 1::(TA m ++ U 1 j ++ U 1 8 ++ S 5::U 1 4 ++ S 5::S 2::S 1::S 5::[]))) := by
  exact Reach.trans
    (high43_frontier6421 (U 3 (j+1) ++ AB (m+1) ++ X))
    (Reach.ext (fill_extends _ _) (frontier6421_to_bGeneral j m X))

theorem high43_6405_to_bGeneral (j m : Nat) (X : List Sym) :
    Reach Raw140VariantTransfer.M43
      (boundary 1 true (U 5 7 ++ (U 3 (j+1) ++ AB (m+1) ++ X))
        (counter 1 .s6405))
      (boundary 4 true (S 3::S 3::S 3::X)
        (S 1::(TA m ++ U 1 j ++ U 1 8 ++ S 5::U 1 4 ++ S 5::S 2::S 1::S 5::[]))) := by
  exact Reach.trans
    (high43_frontier6405 (U 3 (j+1) ++ AB (m+1) ++ X))
    (Reach.ext (fill_extends _ _) (frontier6405_to_bGeneral j m X))

theorem high43_64_to_bGeneral (j m : Nat) (X : List Sym) :
    Reach Raw140VariantTransfer.M43
      (boundary 1 true (U 5 7 ++ (U 3 (j+1) ++ AB (m+1) ++ X))
        (counter 2 .s64))
      (boundary 4 true (S 3::S 3::S 3::X)
        (S 1::(TA m ++ U 1 j ++ U 1 8 ++ S 5::U 1 6 ++ S 5::S 5::S 4::S 2::[]))) := by
  exact Reach.trans
    (high43_frontier64 (U 3 (j+1) ++ AB (m+1) ++ X))
    (Reach.ext (fill_extends _ _) (frontier64464_to_bGeneral j m X))

theorem high43_6221_to_bGeneral (j m : Nat) (X : List Sym) :
    Reach Raw140VariantTransfer.M43
      (boundary 1 true (U 5 7 ++ (U 3 (j+1) ++ AB (m+1) ++ X))
        (counter 2 .s6221))
      (boundary 4 true (S 3::S 3::S 3::X)
        (S 1::(TA m ++ U 1 j ++ U 1 8 ++ S 5::U 1 6 ++ S 5::S 2::S 1::S 5::[]))) := by
  exact Reach.trans
    (high43_frontier6221 (U 3 (j+1) ++ AB (m+1) ++ X))
    (Reach.ext (fill_extends _ _) (frontier6446221_to_bGeneral j m X))

theorem high74_6421_to_bGeneral (j m : Nat) (X : List Sym) :
    Reach Raw140VariantTransfer.M74
      (boundary 1 true (U 5 7 ++ (U 3 (j+1) ++ AB (m+1) ++ X))
        (counter 1 .s6421))
      (boundary 4 true (S 3::S 3::S 3::X)
        (S 1::(TA m ++ U 1 j ++ U 1 8 ++ S 5::U 1 4 ++ S 5::S 2::S 1::S 5::[]))) := by
  exact Reach.trans
    (high74_frontier6421 (U 3 (j+1) ++ AB (m+1) ++ X))
    (Reach.ext (fill_extends _ _) (frontier6421_to_bGeneral j m X))

theorem high74_6405_to_bGeneral (j m : Nat) (X : List Sym) :
    Reach Raw140VariantTransfer.M74
      (boundary 1 true (U 5 7 ++ (U 3 (j+1) ++ AB (m+1) ++ X))
        (counter 1 .s6405))
      (boundary 4 true (S 3::S 3::S 3::X)
        (S 1::(TA m ++ U 1 j ++ U 1 8 ++ S 5::U 1 4 ++ S 5::S 2::S 1::S 5::[]))) := by
  exact Reach.trans
    (high74_frontier6405 (U 3 (j+1) ++ AB (m+1) ++ X))
    (Reach.ext (fill_extends _ _) (frontier6405_to_bGeneral j m X))

theorem high74_64_to_bGeneral (j m : Nat) (X : List Sym) :
    Reach Raw140VariantTransfer.M74
      (boundary 1 true (U 5 7 ++ (U 3 (j+1) ++ AB (m+1) ++ X))
        (counter 2 .s64))
      (boundary 4 true (S 3::S 3::S 3::X)
        (S 1::(TA m ++ U 1 j ++ U 1 8 ++ S 5::U 1 6 ++ S 5::S 5::S 4::S 2::[]))) := by
  exact Reach.trans
    (high74_frontier64 (U 3 (j+1) ++ AB (m+1) ++ X))
    (Reach.ext (fill_extends _ _) (frontier64464_to_bGeneral j m X))

theorem high74_6221_to_bGeneral (j m : Nat) (X : List Sym) :
    Reach Raw140VariantTransfer.M74
      (boundary 1 true (U 5 7 ++ (U 3 (j+1) ++ AB (m+1) ++ X))
        (counter 2 .s6221))
      (boundary 4 true (S 3::S 3::S 3::X)
        (S 1::(TA m ++ U 1 j ++ U 1 8 ++ S 5::U 1 6 ++ S 5::S 2::S 1::S 5::[]))) := by
  exact Reach.trans
    (high74_frontier6221 (U 3 (j+1) ++ AB (m+1) ++ X))
    (Reach.ext (fill_extends _ _) (frontier6446221_to_bGeneral j m X))

/-- The empty-frame cases now run from each high B seed through C depletion. -/
theorem high43_6421_to_depleted :
    Reach Raw140VariantTransfer.M43 (boundary 1 true (U 5 7) (counter 1 .s6421))
      (boundary 1 false [] (U 2 31 ++ T 3 ++ cword .c325)) := by
  simpa using Reach.trans (high43_frontier6421 [])
    (Reach.ext (fill_extends _ _) frontier6421_to_depleted)

theorem high43_6405_to_depleted :
    Reach Raw140VariantTransfer.M43 (boundary 1 true (U 5 7) (counter 1 .s6405))
      (boundary 1 false [] (U 2 31 ++ T 3 ++ cword .c325)) := by
  simpa using Reach.trans (high43_frontier6405 [])
    (Reach.ext (fill_extends _ _) frontier6405_to_depleted)

theorem high43_64_to_depleted :
    Reach Raw140VariantTransfer.M43 (boundary 1 true (U 5 7) (counter 2 .s64))
      (boundary 1 false [] (U 2 35 ++ T 4 ++ cword .c32)) := by
  simpa using Reach.trans (high43_frontier64 [])
    (Reach.ext (fill_extends _ _) frontier64464_to_depleted)

theorem high43_6221_to_depleted :
    Reach Raw140VariantTransfer.M43 (boundary 1 true (U 5 7) (counter 2 .s6221))
      (boundary 1 false [] (U 2 33 ++ T 3 ++ cword .c35221)) := by
  simpa using Reach.trans (high43_frontier6221 [])
    (Reach.ext (fill_extends _ _) frontier6446221_to_depleted)

theorem high74_6421_to_depleted :
    Reach Raw140VariantTransfer.M74 (boundary 1 true (U 5 7) (counter 1 .s6421))
      (boundary 1 false [] (U 2 31 ++ T 3 ++ cword .c325)) := by
  simpa using Reach.trans (high74_frontier6421 [])
    (Reach.ext (fill_extends _ _) frontier6421_to_depleted)

theorem high74_6405_to_depleted :
    Reach Raw140VariantTransfer.M74 (boundary 1 true (U 5 7) (counter 1 .s6405))
      (boundary 1 false [] (U 2 31 ++ T 3 ++ cword .c325)) := by
  simpa using Reach.trans (high74_frontier6405 [])
    (Reach.ext (fill_extends _ _) frontier6405_to_depleted)

theorem high74_64_to_depleted :
    Reach Raw140VariantTransfer.M74 (boundary 1 true (U 5 7) (counter 2 .s64))
      (boundary 1 false [] (U 2 35 ++ T 4 ++ cword .c32)) := by
  simpa using Reach.trans (high74_frontier64 [])
    (Reach.ext (fill_extends _ _) frontier64464_to_depleted)

theorem high74_6221_to_depleted :
    Reach Raw140VariantTransfer.M74 (boundary 1 true (U 5 7) (counter 2 .s6221))
      (boundary 1 false [] (U 2 33 ++ T 3 ++ cword .c35221)) := by
  simpa using Reach.trans (high74_frontier6221 [])
    (Reach.ext (fill_extends _ _) frontier6446221_to_depleted)

#print axioms high43_frontier6421
#print axioms high43_frontier6405
#print axioms high43_frontier64
#print axioms high43_frontier6221
#print axioms high74_frontier6421
#print axioms high74_frontier6405
#print axioms high74_frontier64
#print axioms high74_frontier6221
#print axioms high43_frontier
#print axioms high74_frontier
#print axioms high43_6421_to_bGeneral
#print axioms high43_6405_to_bGeneral
#print axioms high43_64_to_bGeneral
#print axioms high43_6221_to_bGeneral
#print axioms high74_6421_to_bGeneral
#print axioms high74_6405_to_bGeneral
#print axioms high74_64_to_bGeneral
#print axioms high74_6221_to_bGeneral
#print axioms high43_6421_to_depleted
#print axioms high43_6405_to_depleted
#print axioms high43_64_to_depleted
#print axioms high43_6221_to_depleted
#print axioms high74_6421_to_depleted
#print axioms high74_6405_to_depleted
#print axioms high74_64_to_depleted
#print axioms high74_6221_to_depleted
end Raw140BMarkerHighComposition
