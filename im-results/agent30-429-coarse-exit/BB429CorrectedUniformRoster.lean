import BB429CorrectedUniform

namespace BB429.DoubleResonance

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def correctedUniformRoster : List CorrectedUniformCert := [
  ⟨4,2,16,0,1,3⟩,
  ⟨5,1,4,0,1,2⟩,
  ⟨6,1,4,0,1,1⟩,
  ⟨6,4,321,2,3,4⟩,
  ⟨6,5,1281,2,4,5⟩,
  ⟨7,4,324,2,3,4⟩,
  ⟨8,6,5392,4,5,6⟩,
  ⟨8,8,83200,2,7,8⟩,
  ⟨8,9,332804,2,8,9⟩,
  ⟨9,5,1300,2,6,5⟩,
  ⟨9,5,1348,4,4,5⟩,
  ⟨9,6,5456,4,5,6⟩,
  ⟨9,7,21828,4,6,7⟩,
  ⟨9,8,86096,5,7,8⟩,
  ⟨9,8,87120,5,7,8⟩,
  ⟨9,8,87316,4,8,8⟩,
  ⟨9,9,344388,5,8,9⟩,
  ⟨10,5,1364,4,5,5⟩,
  ⟨10,6,5381,5,6,6⟩,
  ⟨10,6,5445,5,6,6⟩,
  ⟨10,8,86356,6,7,8⟩,
  ⟨10,9,333061,6,8,9⟩,
  ⟨10,9,333072,6,8,9⟩,
  ⟨10,10,1332292,6,9,10⟩,
  ⟨11,7,20817,6,7,7⟩,
  ⟨11,7,21589,6,6,7⟩,
  ⟨14,10,1310725,9,10,10⟩,
  ⟨14,10,1310741,9,10,10⟩,
  ⟨14,10,1310805,9,10,10⟩,
  ⟨14,10,1311061,9,10,10⟩,
  ⟨14,10,1332501,9,9,10⟩,
  ⟨14,10,1381632,8,9,10⟩,
  ⟨14,10,1393748,9,10,10⟩,
  ⟨14,10,1398085,9,10,10⟩
]

theorem correctedUniformRoster_valid : correctedUniformRoster.all CorrectedUniformCert.valid=true := by decide

#print axioms correctedUniformRoster_valid
end BB429.DoubleResonance
