import G16M01Rules
import G16M02Rules
import G16M03Rules
import G16M04Rules
import G16M05Rules
import G16M06Rules
import G16M07Rules
import G16M08Rules
import G16M09Rules
import G16M10Rules
import G16M11Rules
import G16M12Rules
import G16M13Rules
import G16M14Rules
import G16M15Rules
import G16M16Rules
import G16CountedFamily

namespace G16AllRules
open BB6Coverage G16CountedFamily

def clock01 : Clock := ⟨11,24,19,3,214,14,9,7,14,17,778⟩
theorem rules01_source : RawRules G16M01Rules.m01 true 5 2 clock01 := by
  constructor
  · exact G16M01Rules.round_source
  · exact G16M01Rules.even_source
  · exact G16M01Rules.odd_source
  · exact G16M01Rules.cross_source
  · exact G16M01Rules.tail_source
  · exact G16M01Rules.top_source
  · exact G16M01Rules.ls_source
  · exact G16M01Rules.ls1_source
  · exact G16M01Rules.ls2_source
  · intro _
    exact G16M01Rules.ls3_source
  · exact G16M01Rules.start_source
#print axioms rules01_source

def clock02 : Clock := ⟨11,24,19,3,214,14,9,7,14,17,778⟩
theorem rules02_source : RawRules G16M02Rules.m02 true 5 2 clock02 := by
  constructor
  · exact G16M02Rules.round_source
  · exact G16M02Rules.even_source
  · exact G16M02Rules.odd_source
  · exact G16M02Rules.cross_source
  · exact G16M02Rules.tail_source
  · exact G16M02Rules.top_source
  · exact G16M02Rules.ls_source
  · exact G16M02Rules.ls1_source
  · exact G16M02Rules.ls2_source
  · intro _
    exact G16M02Rules.ls3_source
  · exact G16M02Rules.start_source
#print axioms rules02_source

def clock03 : Clock := ⟨11,24,19,3,214,14,9,7,14,17,777⟩
theorem rules03_source : RawRules G16M03Rules.m03 true 5 3 clock03 := by
  constructor
  · exact G16M03Rules.round_source
  · exact G16M03Rules.even_source
  · exact G16M03Rules.odd_source
  · exact G16M03Rules.cross_source
  · exact G16M03Rules.tail_source
  · exact G16M03Rules.top_source
  · exact G16M03Rules.ls_source
  · exact G16M03Rules.ls1_source
  · exact G16M03Rules.ls2_source
  · intro _
    exact G16M03Rules.ls3_source
  · exact G16M03Rules.start_source
#print axioms rules03_source

def clock04 : Clock := ⟨11,24,19,3,214,14,9,7,14,17,777⟩
theorem rules04_source : RawRules G16M04Rules.m04 true 4 2 clock04 := by
  constructor
  · exact G16M04Rules.round_source
  · exact G16M04Rules.even_source
  · exact G16M04Rules.odd_source
  · exact G16M04Rules.cross_source
  · exact G16M04Rules.tail_source
  · exact G16M04Rules.top_source
  · exact G16M04Rules.ls_source
  · exact G16M04Rules.ls1_source
  · exact G16M04Rules.ls2_source
  · intro _
    exact G16M04Rules.ls3_source
  · exact G16M04Rules.start_source
#print axioms rules04_source

def clock05 : Clock := ⟨11,24,17,3,208,14,9,5,14,15,749⟩
theorem rules05_source : RawRules G16M05Rules.m05 true 4 2 clock05 := by
  constructor
  · exact G16M05Rules.round_source
  · exact G16M05Rules.even_source
  · exact G16M05Rules.odd_source
  · exact G16M05Rules.cross_source
  · exact G16M05Rules.tail_source
  · exact G16M05Rules.top_source
  · exact G16M05Rules.ls_source
  · exact G16M05Rules.ls1_source
  · exact G16M05Rules.ls2_source
  · intro _
    exact G16M05Rules.ls3_source
  · exact G16M05Rules.start_source
#print axioms rules05_source

def clock06 : Clock := ⟨11,24,17,3,208,14,9,5,14,15,748⟩
theorem rules06_source : RawRules G16M06Rules.m06 true 5 2 clock06 := by
  constructor
  · exact G16M06Rules.round_source
  · exact G16M06Rules.even_source
  · exact G16M06Rules.odd_source
  · exact G16M06Rules.cross_source
  · exact G16M06Rules.tail_source
  · exact G16M06Rules.top_source
  · exact G16M06Rules.ls_source
  · exact G16M06Rules.ls1_source
  · exact G16M06Rules.ls2_source
  · intro _
    exact G16M06Rules.ls3_source
  · exact G16M06Rules.start_source
#print axioms rules06_source

def clock07 : Clock := ⟨13,28,19,5,230,16,11,5,22,17,842⟩
theorem rules07_source : RawRules G16M07Rules.m07 true 5 0 clock07 := by
  constructor
  · exact G16M07Rules.round_source
  · exact G16M07Rules.even_source
  · exact G16M07Rules.odd_source
  · exact G16M07Rules.cross_source
  · exact G16M07Rules.tail_source
  · exact G16M07Rules.top_source
  · exact G16M07Rules.ls_source
  · exact G16M07Rules.ls1_source
  · exact G16M07Rules.ls2_source
  · intro _
    exact G16M07Rules.ls3_source
  · exact G16M07Rules.start_source
#print axioms rules07_source

def clock08 : Clock := ⟨19,10,9,7,327,11,17,8,43,0,1291⟩
theorem rules08_source : RawRules G16M08Rules.m08 false 5 1 clock08 := by
  constructor
  · exact G16M08Rules.round_source
  · exact G16M08Rules.even_source
  · exact G16M08Rules.odd_source
  · exact G16M08Rules.cross_source
  · exact G16M08Rules.tail_source
  · exact G16M08Rules.top_source
  · exact G16M08Rules.ls_source
  · exact G16M08Rules.ls1_source
  · exact G16M08Rules.ls2_source
  · intro h
    cases h
  · exact G16M08Rules.start_source
#print axioms rules08_source

def clock09 : Clock := ⟨13,28,19,5,230,16,11,5,22,17,838⟩
theorem rules09_source : RawRules G16M09Rules.m09 true 5 2 clock09 := by
  constructor
  · exact G16M09Rules.round_source
  · exact G16M09Rules.even_source
  · exact G16M09Rules.odd_source
  · exact G16M09Rules.cross_source
  · exact G16M09Rules.tail_source
  · exact G16M09Rules.top_source
  · exact G16M09Rules.ls_source
  · exact G16M09Rules.ls1_source
  · exact G16M09Rules.ls2_source
  · intro _
    exact G16M09Rules.ls3_source
  · exact G16M09Rules.start_source
#print axioms rules09_source

def clock10 : Clock := ⟨21,10,11,9,353,11,19,10,47,0,1411⟩
theorem rules10_source : RawRules G16M10Rules.m10 false 4 1 clock10 := by
  constructor
  · exact G16M10Rules.round_source
  · exact G16M10Rules.even_source
  · exact G16M10Rules.odd_source
  · exact G16M10Rules.cross_source
  · exact G16M10Rules.tail_source
  · exact G16M10Rules.top_source
  · exact G16M10Rules.ls_source
  · exact G16M10Rules.ls1_source
  · exact G16M10Rules.ls2_source
  · intro h
    cases h
  · exact G16M10Rules.start_source
#print axioms rules10_source

def clock11 : Clock := ⟨13,28,19,5,230,16,11,5,22,17,842⟩
theorem rules11_source : RawRules G16M11Rules.m11 true 0 5 clock11 := by
  constructor
  · exact G16M11Rules.round_source
  · exact G16M11Rules.even_source
  · exact G16M11Rules.odd_source
  · exact G16M11Rules.cross_source
  · exact G16M11Rules.tail_source
  · exact G16M11Rules.top_source
  · exact G16M11Rules.ls_source
  · exact G16M11Rules.ls1_source
  · exact G16M11Rules.ls2_source
  · intro _
    exact G16M11Rules.ls3_source
  · exact G16M11Rules.start_source
#print axioms rules11_source

def clock12 : Clock := ⟨19,10,9,7,327,11,17,8,43,0,1291⟩
theorem rules12_source : RawRules G16M12Rules.m12 false 4 1 clock12 := by
  constructor
  · exact G16M12Rules.round_source
  · exact G16M12Rules.even_source
  · exact G16M12Rules.odd_source
  · exact G16M12Rules.cross_source
  · exact G16M12Rules.tail_source
  · exact G16M12Rules.top_source
  · exact G16M12Rules.ls_source
  · exact G16M12Rules.ls1_source
  · exact G16M12Rules.ls2_source
  · intro h
    cases h
  · exact G16M12Rules.start_source
#print axioms rules12_source

def clock13 : Clock := ⟨21,10,11,9,353,11,19,10,47,0,1411⟩
theorem rules13_source : RawRules G16M13Rules.m13 false 4 1 clock13 := by
  constructor
  · exact G16M13Rules.round_source
  · exact G16M13Rules.even_source
  · exact G16M13Rules.odd_source
  · exact G16M13Rules.cross_source
  · exact G16M13Rules.tail_source
  · exact G16M13Rules.top_source
  · exact G16M13Rules.ls_source
  · exact G16M13Rules.ls1_source
  · exact G16M13Rules.ls2_source
  · intro h
    cases h
  · exact G16M13Rules.start_source
#print axioms rules13_source

def clock14 : Clock := ⟨21,10,11,9,353,11,19,10,47,0,1405⟩
theorem rules14_source : RawRules G16M14Rules.m14 false 5 1 clock14 := by
  constructor
  · exact G16M14Rules.round_source
  · exact G16M14Rules.even_source
  · exact G16M14Rules.odd_source
  · exact G16M14Rules.cross_source
  · exact G16M14Rules.tail_source
  · exact G16M14Rules.top_source
  · exact G16M14Rules.ls_source
  · exact G16M14Rules.ls1_source
  · exact G16M14Rules.ls2_source
  · intro h
    cases h
  · exact G16M14Rules.start_source
#print axioms rules14_source

def clock15 : Clock := ⟨13,8,21,3,289,9,11,20,34,0,1156⟩
theorem rules15_source : RawRules G16M15Rules.m15 false 5 3 clock15 := by
  constructor
  · exact G16M15Rules.round_source
  · exact G16M15Rules.even_source
  · exact G16M15Rules.odd_source
  · exact G16M15Rules.cross_source
  · exact G16M15Rules.tail_source
  · exact G16M15Rules.top_source
  · exact G16M15Rules.ls_source
  · exact G16M15Rules.ls1_source
  · exact G16M15Rules.ls2_source
  · intro h
    cases h
  · exact G16M15Rules.start_source
#print axioms rules15_source

def clock16 : Clock := ⟨13,8,21,3,289,9,11,20,33,0,1156⟩
theorem rules16_source : RawRules G16M16Rules.m16 false 5 3 clock16 := by
  constructor
  · exact G16M16Rules.round_source
  · exact G16M16Rules.even_source
  · exact G16M16Rules.odd_source
  · exact G16M16Rules.cross_source
  · exact G16M16Rules.tail_source
  · exact G16M16Rules.top_source
  · exact G16M16Rules.ls_source
  · exact G16M16Rules.ls1_source
  · exact G16M16Rules.ls2_source
  · intro h
    cases h
  · exact G16M16Rules.start_source
#print axioms rules16_source

end G16AllRules
