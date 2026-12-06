import F22P111WordSafety
namespace BB6.Agent10F22P111WordSafety
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certNfa (n : Nat) : Row := if n < 165 then (if n < 82 then (if n < 41 then (if n < 20 then (if n < 10 then (if n < 5 then (if n < 2 then (if n < 1 then ⟨[],[64],false⟩ else ⟨[],[79],false⟩) else (if n < 3 then ⟨[],[],false⟩ else (if n < 4 then ⟨[],[80],false⟩ else ⟨[],[126],false⟩))) else (if n < 7 then (if n < 6 then ⟨[],[],false⟩ else ⟨[],[127],false⟩) else (if n < 8 then ⟨[10],[135],false⟩ else (if n < 9 then ⟨[],[],false⟩ else ⟨[],[68],false⟩)))) else (if n < 15 then (if n < 12 then (if n < 11 then ⟨[],[138],false⟩ else ⟨[],[],false⟩) else (if n < 13 then ⟨[],[16,136,142],false⟩ else (if n < 14 then ⟨[22],[141],false⟩ else ⟨[],[],false⟩))) else (if n < 17 then (if n < 16 then ⟨[],[71],false⟩ else ⟨[],[144],false⟩) else (if n < 18 then ⟨[],[],false⟩ else (if n < 19 then ⟨[],[74],false⟩ else ⟨[],[148],false⟩))))) else (if n < 30 then (if n < 25 then (if n < 22 then (if n < 21 then ⟨[],[],false⟩ else ⟨[],[75],false⟩) else (if n < 23 then ⟨[],[153],false⟩ else (if n < 24 then ⟨[],[],false⟩ else ⟨[],[156],false⟩))) else (if n < 27 then (if n < 26 then ⟨[],[157],false⟩ else ⟨[],[],false⟩) else (if n < 28 then ⟨[],[78],false⟩ else (if n < 29 then ⟨[],[161],false⟩ else ⟨[],[],false⟩)))) else (if n < 35 then (if n < 32 then (if n < 31 then ⟨[],[147],false⟩ else ⟨[],[82],false⟩) else (if n < 33 then ⟨[],[],false⟩ else (if n < 34 then ⟨[],[164],false⟩ else ⟨[],[86],false⟩))) else (if n < 38 then (if n < 36 then ⟨[],[],false⟩ else (if n < 37 then ⟨[],[160],false⟩ else ⟨[],[91],false⟩)) else (if n < 39 then ⟨[],[],false⟩ else (if n < 40 then ⟨[],[152],false⟩ else ⟨[],[95],false⟩)))))) else (if n < 61 then (if n < 51 then (if n < 46 then (if n < 43 then (if n < 42 then ⟨[],[],false⟩ else ⟨[],[85],false⟩) else (if n < 44 then ⟨[],[99],false⟩ else (if n < 45 then ⟨[],[],false⟩ else ⟨[],[98,120,125,134],false⟩))) else (if n < 48 then (if n < 47 then ⟨[],[103],false⟩ else ⟨[],[],false⟩) else (if n < 49 then ⟨[],[94],false⟩ else (if n < 50 then ⟨[],[108],false⟩ else ⟨[],[],false⟩)))) else (if n < 56 then (if n < 53 then (if n < 52 then ⟨[],[90,111,125,134],false⟩ else ⟨[],[112],false⟩) else (if n < 54 then ⟨[],[],false⟩ else (if n < 55 then ⟨[],[102],false⟩ else ⟨[],[117],false⟩))) else (if n < 58 then (if n < 57 then ⟨[],[],false⟩ else ⟨[],[107,116],false⟩) else (if n < 59 then ⟨[],[121],false⟩ else (if n < 60 then ⟨[],[],false⟩ else ⟨[],[107,116],false⟩))))) else (if n < 71 then (if n < 66 then (if n < 63 then (if n < 62 then ⟨[],[130],false⟩ else ⟨[],[],false⟩) else (if n < 64 then ⟨[],[],true⟩ else (if n < 65 then ⟨[1,65],[],false⟩ else ⟨[66],[],false⟩))) else (if n < 68 then (if n < 67 then ⟨[67],[],false⟩ else ⟨[],[63],false⟩) else (if n < 69 then ⟨[69],[],false⟩ else (if n < 70 then ⟨[70],[],false⟩ else ⟨[],[63],false⟩)))) else (if n < 76 then (if n < 73 then (if n < 72 then ⟨[72],[],false⟩ else ⟨[25],[73],false⟩) else (if n < 74 then ⟨[74],[161],false⟩ else (if n < 75 then ⟨[63,83],[],false⟩ else ⟨[76],[],false⟩))) else (if n < 79 then (if n < 77 then ⟨[31],[77],false⟩ else (if n < 78 then ⟨[78],[148],false⟩ else ⟨[158],[],false⟩)) else (if n < 80 then ⟨[80],[],false⟩ else (if n < 81 then ⟨[4,81],[],false⟩ else ⟨[],[67],false⟩))))))) else (if n < 123 then (if n < 102 then (if n < 92 then (if n < 87 then (if n < 84 then (if n < 83 then ⟨[83],[],false⟩ else ⟨[34],[84],false⟩) else (if n < 85 then ⟨[85],[91],false⟩ else (if n < 86 then ⟨[96],[],false⟩ else ⟨[87],[],false⟩))) else (if n < 89 then (if n < 88 then ⟨[55,88],[89],false⟩ else ⟨[],[63],false⟩) else (if n < 90 then ⟨[90],[103],false⟩ else (if n < 91 then ⟨[109],[],false⟩ else ⟨[92],[],false⟩)))) else (if n < 97 then (if n < 94 then (if n < 93 then ⟨[52],[93],false⟩ else ⟨[94],[63,117],false⟩) else (if n < 95 then ⟨[104],[],false⟩ else (if n < 96 then ⟨[96],[],false⟩ else ⟨[49],[97],false⟩))) else (if n < 99 then (if n < 98 then ⟨[98],[112],false⟩ else ⟨[63,118],[],false⟩) else (if n < 100 then ⟨[100],[],false⟩ else (if n < 101 then ⟨[46],[101],false⟩ else ⟨[102],[108],false⟩))))) else (if n < 112 then (if n < 107 then (if n < 104 then (if n < 103 then ⟨[113],[],false⟩ else ⟨[104],[],false⟩) else (if n < 105 then ⟨[46,105],[106],false⟩ else (if n < 106 then ⟨[],[63],false⟩ else ⟨[107],[63,121,130],false⟩))) else (if n < 109 then (if n < 108 then ⟨[63,104,113],[],false⟩ else ⟨[109],[],false⟩) else (if n < 110 then ⟨[61],[110],false⟩ else (if n < 111 then ⟨[111],[63,103],false⟩ else ⟨[63,122,131],[],false⟩)))) else (if n < 117 then (if n < 114 then (if n < 113 then ⟨[113],[],false⟩ else ⟨[52,114],[115],false⟩) else (if n < 115 then ⟨[],[63],false⟩ else (if n < 116 then ⟨[116],[63,121,130],false⟩ else ⟨[63,104,113],[],false⟩))) else (if n < 120 then (if n < 118 then ⟨[118],[],false⟩ else (if n < 119 then ⟨[58],[119],false⟩ else ⟨[120],[63,112],false⟩)) else (if n < 121 then ⟨[63,122,131],[],false⟩ else (if n < 122 then ⟨[122],[],false⟩ else ⟨[58,123],[124],false⟩)))))) else (if n < 144 then (if n < 133 then (if n < 128 then (if n < 125 then (if n < 124 then ⟨[],[63],false⟩ else ⟨[125],[63,103,112],false⟩) else (if n < 126 then ⟨[63,122,131],[],false⟩ else (if n < 127 then ⟨[127],[],false⟩ else ⟨[7],[128],false⟩))) else (if n < 130 then (if n < 129 then ⟨[129],[],false⟩ else ⟨[63],[],false⟩) else (if n < 131 then ⟨[131],[],false⟩ else (if n < 132 then ⟨[61,132],[133],false⟩ else ⟨[],[63],false⟩)))) else (if n < 138 then (if n < 135 then (if n < 134 then ⟨[134],[63,103,112],false⟩ else ⟨[63,122,131],[],false⟩) else (if n < 136 then ⟨[136],[],false⟩ else (if n < 137 then ⟨[13],[137],false⟩ else ⟨[],[138],false⟩))) else (if n < 141 then (if n < 139 then ⟨[139],[],false⟩ else (if n < 140 then ⟨[],[140],false⟩ else ⟨[],[63],false⟩)) else (if n < 142 then ⟨[16,142],[],false⟩ else (if n < 143 then ⟨[13],[143],false⟩ else ⟨[],[153],false⟩))))) else (if n < 154 then (if n < 149 then (if n < 146 then (if n < 145 then ⟨[145],[],false⟩ else ⟨[19],[146],false⟩) else (if n < 147 then ⟨[147],[157],false⟩ else (if n < 148 then ⟨[162],[],false⟩ else ⟨[149],[],false⟩))) else (if n < 151 then (if n < 150 then ⟨[43,150],[151],false⟩ else ⟨[],[63],false⟩) else (if n < 152 then ⟨[152],[86],false⟩ else (if n < 153 then ⟨[92],[],false⟩ else ⟨[154],[],false⟩)))) else (if n < 159 then (if n < 156 then (if n < 155 then ⟨[28],[155],false⟩ else ⟨[156],[82],false⟩) else (if n < 157 then ⟨[149],[],false⟩ else (if n < 158 then ⟨[158],[],false⟩ else ⟨[40],[159],false⟩))) else (if n < 162 then (if n < 160 then ⟨[160],[63,99],false⟩ else (if n < 161 then ⟨[87],[],false⟩ else ⟨[162],[],false⟩)) else (if n < 163 then ⟨[37],[163],false⟩ else (if n < 164 then ⟨[164],[95],false⟩ else ⟨[63,100],[],false⟩)))))))) else ⟨[],[],false⟩
def certPops (n : Nat) : List (Nat × Nat) := if n < 21 then (if n < 10 then (if n < 5 then (if n < 2 then (if n < 1 then [(10,0)] else [(3,0)]) else (if n < 3 then [(3,1)] else (if n < 4 then [(4,2)] else [(3,2),(3,4)]))) else (if n < 7 then (if n < 6 then [(8,4)] else [(3,5)]) else (if n < 8 then [(4,4)] else (if n < 9 then [(9,4)] else [(3,7)])))) else (if n < 15 then (if n < 12 then (if n < 11 then [(7,4)] else [(3,10)]) else (if n < 13 then [(3,9)] else (if n < 14 then [(3,8)] else [(3,6)]))) else (if n < 18 then (if n < 16 then [(3,14),(3,15)] else (if n < 17 then [(3,13)] else [(3,12),(3,17)])) else (if n < 19 then [(3,11)] else (if n < 20 then [(3,18),(3,19)] else [(3,16),(3,20)]))))) else []
def certPushes (n : Nat) : Nat → Option Nat := if n < 21 then (if n < 10 then (if n < 5 then (if n < 2 then (if n < 1 then (fun f => ([none,none,none,some 1,none,none,none,none,none,none])[f]?.join) else (fun f => ([none,none,none,some 2,none,none,none,none,none,none])[f]?.join)) else (if n < 3 then (fun f => ([none,none,none,some 4,some 3,none,none,none,none,none])[f]?.join) else (if n < 4 then (fun f => ([none,none,none,none,none,none,none,none,none,none])[f]?.join) else (fun f => ([none,none,none,some 4,some 7,none,none,some 10,some 5,some 8])[f]?.join)))) else (if n < 7 then (if n < 6 then (fun f => ([none,none,none,some 6,none,none,none,none,none,none])[f]?.join) else (fun f => ([none,none,none,some 14,none,none,none,none,none,none])[f]?.join)) else (if n < 8 then (fun f => ([none,none,none,some 9,none,none,none,none,none,none])[f]?.join) else (if n < 9 then (fun f => ([none,none,none,some 13,none,none,none,none,none,none])[f]?.join) else (fun f => ([none,none,none,some 12,none,none,none,none,none,none])[f]?.join))))) else (if n < 15 then (if n < 12 then (if n < 11 then (fun f => ([none,none,none,some 11,none,none,none,none,none,none])[f]?.join) else (fun f => ([none,none,none,some 18,none,none,none,none,none,none])[f]?.join)) else (if n < 13 then (fun f => ([none,none,none,some 17,none,none,none,none,none,none])[f]?.join) else (if n < 14 then (fun f => ([none,none,none,some 16,none,none,none,none,none,none])[f]?.join) else (fun f => ([none,none,none,some 15,none,none,none,none,none,none])[f]?.join)))) else (if n < 18 then (if n < 16 then (fun f => ([none,none,none,some 15,none,none,none,none,none,none])[f]?.join) else (if n < 17 then (fun f => ([none,none,none,some 20,none,none,none,none,none,none])[f]?.join) else (fun f => ([none,none,none,some 17,none,none,none,none,none,none])[f]?.join))) else (if n < 19 then (fun f => ([none,none,none,some 19,none,none,none,none,none,none])[f]?.join) else (if n < 20 then (fun f => ([none,none,none,some 19,none,none,none,none,none,none])[f]?.join) else (fun f => ([none,none,none,some 20,none,none,none,none,none,none])[f]?.join)))))) else fun _ => none
def cert : Cert := ⟨certNfa,certPops,certPushes,21,63⟩
theorem blankOK : term cert cert.blank = true := by decide +kernel
theorem initOK : acceptB cert 0 [true,false,false,false,true] = true := by decide +kernel
theorem popEndOK : (10,0) ∈ pop cert 0 := by decide +kernel
theorem descSize : cert.size = 21 := rfl
theorem check0 : checkDesc cert 0 = true := by decide +kernel
theorem check1 : checkDesc cert 1 = true := by decide +kernel
theorem check2 : checkDesc cert 2 = true := by decide +kernel
theorem check3 : checkDesc cert 3 = true := by decide +kernel
theorem check4 : checkDesc cert 4 = true := by decide +kernel
theorem check5 : checkDesc cert 5 = true := by decide +kernel
theorem check6 : checkDesc cert 6 = true := by decide +kernel
theorem check7 : checkDesc cert 7 = true := by decide +kernel
theorem check8 : checkDesc cert 8 = true := by decide +kernel
theorem check9 : checkDesc cert 9 = true := by decide +kernel
theorem check10 : checkDesc cert 10 = true := by decide +kernel
theorem check11 : checkDesc cert 11 = true := by decide +kernel
theorem check12 : checkDesc cert 12 = true := by decide +kernel
theorem check13 : checkDesc cert 13 = true := by decide +kernel
theorem check14 : checkDesc cert 14 = true := by decide +kernel
theorem check15 : checkDesc cert 15 = true := by decide +kernel
theorem check16 : checkDesc cert 16 = true := by decide +kernel
theorem check17 : checkDesc cert 17 = true := by decide +kernel
theorem check18 : checkDesc cert 18 = true := by decide +kernel
theorem check19 : checkDesc cert 19 = true := by decide +kernel
theorem check20 : checkDesc cert 20 = true := by decide +kernel
theorem checked : Checked cert := by
  intro d hd
  rw [descSize] at hd
  by_cases h0_21 : d < 10
  ·
    by_cases h0_10 : d < 5
    ·
      by_cases h0_5 : d < 2
      ·
        by_cases h0_2 : d < 1
        ·
          have he : d = 0 := by omega
          subst d
          exact check0
        ·
          have he : d = 1 := by omega
          subst d
          exact check1
      ·
        by_cases h2_5 : d < 3
        ·
          have he : d = 2 := by omega
          subst d
          exact check2
        ·
          by_cases h3_5 : d < 4
          ·
            have he : d = 3 := by omega
            subst d
            exact check3
          ·
            have he : d = 4 := by omega
            subst d
            exact check4
    ·
      by_cases h5_10 : d < 7
      ·
        by_cases h5_7 : d < 6
        ·
          have he : d = 5 := by omega
          subst d
          exact check5
        ·
          have he : d = 6 := by omega
          subst d
          exact check6
      ·
        by_cases h7_10 : d < 8
        ·
          have he : d = 7 := by omega
          subst d
          exact check7
        ·
          by_cases h8_10 : d < 9
          ·
            have he : d = 8 := by omega
            subst d
            exact check8
          ·
            have he : d = 9 := by omega
            subst d
            exact check9
  ·
    by_cases h10_21 : d < 15
    ·
      by_cases h10_15 : d < 12
      ·
        by_cases h10_12 : d < 11
        ·
          have he : d = 10 := by omega
          subst d
          exact check10
        ·
          have he : d = 11 := by omega
          subst d
          exact check11
      ·
        by_cases h12_15 : d < 13
        ·
          have he : d = 12 := by omega
          subst d
          exact check12
        ·
          by_cases h13_15 : d < 14
          ·
            have he : d = 13 := by omega
            subst d
            exact check13
          ·
            have he : d = 14 := by omega
            subst d
            exact check14
    ·
      by_cases h15_21 : d < 18
      ·
        by_cases h15_18 : d < 16
        ·
          have he : d = 15 := by omega
          subst d
          exact check15
        ·
          by_cases h16_18 : d < 17
          ·
            have he : d = 16 := by omega
            subst d
            exact check16
          ·
            have he : d = 17 := by omega
            subst d
            exact check17
      ·
        by_cases h18_21 : d < 19
        ·
          have he : d = 18 := by omega
          subst d
          exact check18
        ·
          by_cases h19_21 : d < 20
          ·
            have he : d = 19 := by omega
            subst d
            exact check19
          ·
            have he : d = 20 := by omega
            subst d
            exact check20

#print axioms checked
end BB6.Agent10F22P111WordSafety

