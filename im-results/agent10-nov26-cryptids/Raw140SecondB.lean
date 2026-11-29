import Raw140CDWord
import Raw140Sweep
namespace Raw140SecondB
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140VariantTransfer Raw140Double Raw140Sweep
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] run boundary
def c0 : RState := ⟨1,false,[],[(S 2,70),(S 3,1),(S 2,20),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 1,1)]⟩
def c1 : RState := ⟨1,false,[(S 4,1)],[(S 2,73),(S 3,1),(S 2,32),(S 3,1),(S 2,20),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 1,1)]⟩
def c2 : RState := ⟨2,true,[(S 6,140),(S 4,1)],[(S 3,1),(S 2,20),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 1,1)]⟩
def c3 : RState := ⟨1,true,[(S 4,1),(S 6,140),(S 4,1)],[(S 2,20),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 1,1)]⟩
def c4 : RState := ⟨2,true,[(S 4,1),(S 5,10),(S 4,1),(S 5,2),(S 6,138),(S 4,1)],[(S 4,10),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 1,1)]⟩
def c5 : RState := ⟨2,true,[(S 4,1),(S 5,21),(S 4,1),(S 5,3),(S 6,137),(S 4,1)],[(S 2,1),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 1,1)]⟩
def c6 : RState := ⟨4,true,[(S 0,1),(S 5,5),(S 4,1),(S 5,4),(S 6,136),(S 4,1)],[(S 4,20),(S 2,3),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,1)]⟩
def c7 : RState := ⟨4,true,[(S 0,1),(S 5,9),(S 4,1),(S 5,5),(S 6,135),(S 4,1)],[(S 4,17),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,1)]⟩
def c8 : RState := ⟨4,true,[(S 0,1),(S 5,11),(S 4,1),(S 5,6),(S 6,134),(S 4,1)],[(S 4,16),(S 2,1),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,1)]⟩
def c9 : RState := ⟨1,false,[(S 2,1),(S 6,2),(S 4,1),(S 5,27),(S 4,1),(S 5,6),(S 6,134),(S 4,1)],[(S 2,4),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 1,1),(S 5,1)]⟩
def c10 : RState := ⟨1,false,[(S 0,1),(S 5,27),(S 4,1),(S 5,7),(S 6,133),(S 4,1)],[(S 4,4),(S 2,3),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 1,1),(S 5,1)]⟩
def c11 : RState := ⟨1,false,[(S 0,1),(S 5,22),(S 4,1),(S 5,8),(S 6,132),(S 4,1)],[(S 4,10),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 1,1),(S 5,1)]⟩
def c12 : RState := ⟨1,false,[(S 0,1),(S 5,15),(S 4,1),(S 5,9),(S 6,131),(S 4,1)],[(S 4,18),(S 2,1),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 1,1),(S 5,1)]⟩
def c13 : RState := ⟨2,true,[(S 4,1),(S 5,3),(S 6,130),(S 4,1)],[(S 4,7),(S 6,1),(S 4,37),(S 2,3),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,1),(S 5,1)]⟩
def c14 : RState := ⟨3,false,[(S 4,1),(S 5,29),(S 4,1),(S 5,10),(S 6,130),(S 4,1)],[(S 6,1),(S 4,7),(S 2,3),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,1),(S 5,1)]⟩
def c15 : RState := ⟨3,false,[(S 4,1),(S 5,15),(S 4,1),(S 5,11),(S 6,129),(S 4,1)],[(S 6,1),(S 4,22),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,1),(S 5,1)]⟩
def c16 : RState := ⟨2,true,[(S 5,12),(S 6,128),(S 4,1)],[(S 6,2),(S 4,39),(S 2,1),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,1),(S 5,1)]⟩
def c17 : RState := ⟨4,true,[(S 0,1),(S 5,36),(S 4,1),(S 5,12),(S 6,128),(S 4,1)],[(S 4,3),(S 2,1),(S 3,1),(S 2,2),(S 3,1),(S 2,2),(S 3,1),(S 2,1),(S 5,1)]⟩
def c18 : RState := ⟨2,true,[(S 4,1),(S 5,9),(S 4,1),(S 5,13),(S 6,127),(S 4,1)],[(S 4,34),(S 2,3),(S 3,1),(S 2,1),(S 4,1),(S 2,1)]⟩
def c19 : RState := ⟨1,false,[(S 1,1),(S 6,126),(S 4,1)],[(S 6,1),(S 4,13),(S 6,1),(S 4,44),(S 2,2),(S 3,1),(S 2,1),(S 4,1),(S 2,1)]⟩
def c20 : RState := ⟨2,true,[(S 5,23),(S 4,1),(S 5,14),(S 6,126),(S 4,1)],[(S 6,1),(S 4,21),(S 2,2),(S 3,1),(S 2,1),(S 4,1),(S 2,1)]⟩
def c21 : RState := ⟨2,true,[(S 4,1),(S 5,13),(S 6,125),(S 4,1)],[(S 4,2),(S 6,1),(S 4,45),(S 2,1),(S 3,1),(S 2,1),(S 4,1),(S 2,1)]⟩
def c22 : RState := ⟨3,false,[(S 4,1),(S 5,34),(S 4,1),(S 5,15),(S 6,125),(S 4,1)],[(S 6,1),(S 4,10),(S 2,1),(S 3,1),(S 2,1),(S 4,1),(S 2,1)]⟩
def c23 : RState := ⟨1,false,[(S 0,1),(S 5,4),(S 4,1),(S 5,16),(S 6,124),(S 4,1)],[(S 4,44),(S 2,2),(S 1,1)]⟩
def c24 : RState := ⟨1,false,[(S 1,1),(S 5,40),(S 4,1),(S 5,16),(S 6,124),(S 4,1)],[(S 6,1),(S 4,7),(S 2,2),(S 1,1)]⟩
def c25 : RState := ⟨1,false,[(S 1,1),(S 5,9),(S 4,1),(S 5,17),(S 6,123),(S 4,1)],[(S 6,1),(S 4,39),(S 2,1),(S 1,1)]⟩
def c26 : RState := ⟨2,true,[(S 4,1),(S 5,46),(S 4,1),(S 5,17),(S 6,123),(S 4,1)],[(S 4,3),(S 2,1),(S 1,1)]⟩
def c27 : RState := ⟨1,false,[(S 0,1),(S 5,13),(S 4,1),(S 5,18),(S 6,122),(S 4,1)],[(S 4,36),(S 0,1),(S 5,1)]⟩
def c28 : RState := ⟨1,false,[(S 1,1),(S 5,49),(S 4,1),(S 5,18),(S 6,122),(S 4,1)],[(S 2,1),(S 5,1)]⟩
def c29 : RState := ⟨4,true,[(S 1,1),(S 5,14),(S 4,1),(S 5,19),(S 6,121),(S 4,1)],[(S 6,1),(S 4,33),(S 2,1),(S 5,1),(S 4,1),(S 2,1)]⟩
def c30 : RState := ⟨3,false,[(S 6,121),(S 4,1)],[(S 4,20),(S 6,1),(S 4,50),(S 6,1),(S 2,1)]⟩
theorem h0_0 : Reach base c0.prim c1.prim := ⟨12324, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h1_0 : Reach base c1.prim c2.prim := ⟨32617, execute_sound _ 235 _ _ _ (by decide +kernel)⟩
theorem h2_43 : Reach M43 c2.prim c3.prim := ⟨3, execute_sound _ 1 _ _ _ (by decide +kernel)⟩
theorem h2_74 : Reach M74 c2.prim c3.prim := ⟨5, execute_sound _ 1 _ _ _ (by decide +kernel)⟩
theorem h3_0 : Reach base c3.prim c4.prim := ⟨869, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h4_0 : Reach base c4.prim c5.prim := ⟨765, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h5_0 : Reach base c5.prim c6.prim := ⟨870, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h6_0 : Reach base c6.prim c7.prim := ⟨786, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h7_0 : Reach base c7.prim c8.prim := ⟨792, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h8_0 : Reach base c8.prim c9.prim := ⟨744, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h9_0 : Reach base c9.prim c10.prim := ⟨825, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h10_0 : Reach base c10.prim c11.prim := ⟨813, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h11_0 : Reach base c11.prim c12.prim := ⟨819, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h12_0 : Reach base c12.prim c13.prim := ⟨884, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h13_0 : Reach base c13.prim c14.prim := ⟨694, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h14_0 : Reach base c14.prim c15.prim := ⟨840, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h15_0 : Reach base c15.prim c16.prim := ⟨848, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h16_0 : Reach base c16.prim c17.prim := ⟨696, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h17_0 : Reach base c17.prim c18.prim := ⟨887, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h18_0 : Reach base c18.prim c19.prim := ⟨871, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h19_0 : Reach base c19.prim c20.prim := ⟨692, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h20_0 : Reach base c20.prim c21.prim := ⟨873, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h21_0 : Reach base c21.prim c22.prim := ⟨694, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h22_0 : Reach base c22.prim c23.prim := ⟨892, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h23_0 : Reach base c23.prim c24.prim := ⟨696, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h24_0 : Reach base c24.prim c25.prim := ⟨891, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h25_0 : Reach base c25.prim c26.prim := ⟨692, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h26_0 : Reach base c26.prim c27.prim := ⟨898, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h27_0 : Reach base c27.prim c28.prim := ⟨696, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h28_0 : Reach base c28.prim c29.prim := ⟨896, execute_sound _ 256 _ _ _ (by decide +kernel)⟩
theorem h29_0 : Reach base c29.prim c30.prim := ⟨888, execute_sound _ 253 _ _ _ (by decide +kernel)⟩
theorem pref : Reach base c0.prim c2.prim := Reach.trans h0_0 h1_0
theorem suff : Reach base c3.prim c30.prim := by
  exact Reach.trans h3_0 (Reach.trans h4_0 (Reach.trans h5_0 (Reach.trans h6_0 (Reach.trans h7_0 (Reach.trans h8_0 (Reach.trans h9_0 (Reach.trans h10_0 (Reach.trans h11_0 (Reach.trans h12_0 (Reach.trans h13_0 (Reach.trans h14_0 (Reach.trans h15_0 (Reach.trans h16_0 (Reach.trans h17_0 (Reach.trans h18_0 (Reach.trans h19_0 (Reach.trans h20_0 (Reach.trans h21_0 (Reach.trans h22_0 (Reach.trans h23_0 (Reach.trans h24_0 (Reach.trans h25_0 (Reach.trans h26_0 (Reach.trans h27_0 (Reach.trans h28_0 (h29_0))))))))))))))))))))))))))
def secondB : Prim := boundary 1 true (U 5 284) (S 6::(U 4 50++word (trips 20)++tailWord .s64))
theorem endDrain : Reach base c30.prim secondB := by
  let W := List.replicate 20 false ++ [true] ++ List.replicate 50 false
  have h0 := dIter 121 [S 4] W .s62
  have h1 : Reach base c30.prim (boundary 3 false [S 4] (U 4 141 ++ S 6::(U 4 50++word (trips 20)++tailWord .s64))) := h0
  have h2 := dEndE 140 (S 6::(U 4 50++word (trips 20)++tailWord .s64))
  have h3 := eEven 70 1 (S 6::(U 4 50++word (trips 20)++tailWord .s64))
  exact Reach.trans h1 (Reach.trans h2 h3)
theorem secondB43 : Reach M43 primBlank secondB :=
  Reach.trans Raw140ACDrain.firstBL43 (Reach.trans (Reach.ext (fill_extends _ _) pref) (Reach.trans h2_43 (Reach.ext (fill_extends _ _) (Reach.trans suff endDrain))))
theorem secondB74 : Reach M74 primBlank secondB :=
  Reach.trans Raw140ACDrain.firstBL74 (Reach.trans (Reach.ext (fill_extends _ _) pref) (Reach.trans h2_74 (Reach.ext (fill_extends _ _) (Reach.trans suff endDrain))))
#print axioms secondB43
#print axioms secondB74
end Raw140SecondB
