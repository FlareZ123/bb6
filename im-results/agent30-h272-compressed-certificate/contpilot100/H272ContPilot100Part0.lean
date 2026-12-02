import H272ContApply

namespace H272ContPilot100
open H272Region H272Continuation H272Guard3 H272ContApply
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def p0 : Poly := ⟨⟨1,221,222,64,65,67108864,134217727⟩,2,2,[]⟩
theorem c0 : Cont p0.Holds 6 231 107 1 0 61 (-1) := by
  intro B l hc hr hp hd
  have h0 := same_at (r := p0) (off := 0) (a := .W) (d := 61) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p1 : Poly := ⟨⟨1,221,222,87,88,67108864,134217727⟩,2,0,[]⟩
theorem c1 : Cont p1.Holds 6 227 107 1 0 60 (-1) := by
  intro B l hc hr hp hd
  have h0 := same_at (r := p1) (off := 0) (a := .W) (d := 60) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p2 : Poly := ⟨⟨1,443,444,64,65,33554432,67108863⟩,3,1,[⟨(-1),0,444,(-7)⟩,⟨0,1,(-64),(-2)⟩,⟨(-1),0,444,(-469)⟩,⟨(-1),2,314,(-160)⟩,⟨0,0,2,(-67108865)⟩]⟩
theorem c2 : Cont p2.Holds 6 224 107 1 61 121 (-1) := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p2) (off := 0) (a := .U) (c := 224) c0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p2) (off := 61) (a := .D) (c := 224) c1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p3 : Poly := ⟨⟨1,886,887,159,160,16777216,33554431⟩,0,2,[⟨(-1),2,568,(-289)⟩,⟨(-3),4,2020,(-1527)⟩,⟨0,0,4,(-67108867)⟩,⟨(-1),2,568,(-287)⟩,⟨0,0,2,(-33554433)⟩]⟩
theorem c3 : Cont p3.Holds 6 221 107 1 148 208 241 := by
  intro B l hc hr hp hd
  have h0 := alt_at (r := p3) (off := 0) (a := .X) (d := 87) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p3) (off := 87) (a := .D) (c := 221) c2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p4 : Poly := ⟨⟨1,221,222,2,3,67108864,134217727⟩,2,2,[]⟩
theorem c4 : Cont p4.Holds 6 223 107 1 0 59 (-1) := by
  intro B l hc hr hp hd
  have h0 := same_at (r := p4) (off := 0) (a := .W) (d := 59) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p5 : Poly := ⟨⟨1,221,222,16,17,67108864,134217727⟩,2,0,[]⟩
theorem c5 : Cont p5.Holds 6 219 107 1 0 58 (-1) := by
  intro B l hc hr hp hd
  have h0 := same_at (r := p5) (off := 0) (a := .W) (d := 58) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p6 : Poly := ⟨⟨1,443,444,2,3,33554432,67108863⟩,3,1,[⟨(-1),0,444,(-7)⟩,⟨0,1,(-2),(-2)⟩,⟨(-1),0,444,(-461)⟩,⟨(-1),2,440,(-223)⟩,⟨1,(-2),(-438),222⟩,⟨0,0,2,(-67108865)⟩]⟩
theorem c6 : Cont p6.Holds 6 216 107 1 59 117 (-1) := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p6) (off := 0) (a := .U) (c := 216) c4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p6) (off := 59) (a := .D) (c := 216) c5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p7 : Poly := ⟨⟨1,886,887,105,106,16777216,33554431⟩,0,2,[⟨(-1),2,676,(-343)⟩,⟨(-3),4,2240,(-1692)⟩,⟨3,(-4),(-2236),1689⟩,⟨0,0,4,(-67108867)⟩,⟨(-1),2,676,(-341)⟩,⟨0,0,2,(-33554433)⟩]⟩
theorem c7 : Cont p7.Holds 6 213 107 1 144 202 233 := by
  intro B l hc hr hp hd
  have h0 := alt_at (r := p7) (off := 0) (a := .X) (d := 85) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p7) (off := 85) (a := .D) (c := 213) c6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p8 : Poly := ⟨⟨16,28360,28361,2556,2557,8388608,16777215⟩,1,3,[⟨0,0,8,(-67108867)⟩,⟨0,0,4,(-33554433)⟩,⟨0,0,8,(-67108871)⟩,⟨0,0,4,(-33554435)⟩,⟨0,0,2,(-16777217)⟩]⟩
theorem c8 : Cont p8.Holds 6 210 107 1 352 410 1065 := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p8) (off := 0) (a := .V) (c := 210) c3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p8) (off := 208) (a := .D) (c := 210) c7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p9 : Poly := ⟨⟨256,907543,907544,44123,44124,4194304,8388607⟩,2,2,[⟨0,0,16,(-67108875)⟩,⟨0,0,8,(-33554437)⟩,⟨0,0,16,(-67108879)⟩,⟨0,0,8,(-33554439)⟩,⟨0,0,4,(-16777219)⟩,⟨16,(-32),(-51206),25651⟩,⟨0,0,2,(-8388609)⟩]⟩
theorem c9 : Cont p9.Holds 6 207 107 1 792 850 2825 := by
  intro B l hc hr hp hd
  have h0 := same_at (r := p9) (off := 0) (a := .W) (d := 55) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p9) (off := 440) (a := .D) (c := 207) c8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p10 : Poly := ⟨⟨1,221,222,99,100,67108864,134217727⟩,2,2,[]⟩
theorem c10 : Cont p10.Holds 6 227 107 1 0 60 (-1) := by
  intro B l hc hr hp hd
  have h0 := same_at (r := p10) (off := 0) (a := .W) (d := 60) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p11 : Poly := ⟨⟨1,55,56,7,8,268435456,536870911⟩,0,2,[]⟩
theorem c11 : Cont p11.Holds 6 237 107 1 0 91 257 := by
  intro B l hc hr hp hd
  have h0 := alt_at (r := p11) (off := 0) (a := .X) (d := 91) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p12 : Poly := ⟨⟨1,110,111,7,8,134217728,268435455⟩,1,3,[⟨0,1,(-7),(-4)⟩]⟩
theorem c12 : Cont p12.Holds 6 226 107 1 0 91 257 := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p12) (off := 0) (a := .V) (c := 226) c11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p13 : Poly := ⟨⟨1,221,222,118,119,67108864,134217727⟩,2,0,[⟨(-1),0,222,(-114)⟩,⟨1,(-2),16,(-5)⟩,⟨0,0,2,(-134217729)⟩]⟩
theorem c13 : Cont p13.Holds 6 223 107 1 0 91 257 := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p13) (off := 0) (a := .D) (c := 223) c12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p14 : Poly := ⟨⟨1,443,444,99,100,33554432,67108863⟩,3,1,[⟨(-1),0,444,(-7)⟩,⟨0,1,(-99),(-2)⟩,⟨(-1),0,444,(-579)⟩,⟨0,0,4,(-134217731)⟩,⟨(-1),0,444,(-465)⟩,⟨(-1),2,244,(-125)⟩,⟨0,0,2,(-67108865)⟩]⟩
theorem c14 : Cont p14.Holds 6 220 107 1 60 151 497 := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p14) (off := 0) (a := .U) (c := 220) c10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p14) (off := 60) (a := .D) (c := 220) c13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p15 : Poly := ⟨⟨1,886,887,198,199,16777216,33554431⟩,0,2,[⟨(-1),2,490,(-250)⟩,⟨0,0,8,(-134217735)⟩,⟨(-3),4,1864,(-1410)⟩,⟨0,0,4,(-67108867)⟩,⟨(-1),2,490,(-248)⟩,⟨0,0,2,(-33554433)⟩]⟩
theorem c15 : Cont p15.Holds 6 217 107 1 146 237 841 := by
  intro B l hc hr hp hd
  have h0 := alt_at (r := p15) (off := 0) (a := .X) (d := 86) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p15) (off := 86) (a := .D) (c := 217) c14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p16 : Poly := ⟨⟨1,13,14,0,1,1073741824,2147483647⟩,2,0,[⟨0,1,0,(-1)⟩]⟩
theorem c16 : Cont p16.Holds 6 239 107 1 0 63 (-1) := by
  intro B l hc hr hp hd
  have h0 := same_at (r := p16) (off := 0) (a := .W) (d := 63) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p17 : Poly := ⟨⟨1,27,28,14,15,536870912,1073741823⟩,3,1,[⟨(-1),2,0,(-4)⟩,⟨(-1),0,28,(-17)⟩,⟨(-1),2,0,(-3)⟩,⟨1,(-2),2,2⟩,⟨0,0,2,(-1073741825)⟩]⟩
theorem c17 : Cont p17.Holds 6 236 107 1 0 63 (-1) := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p17) (off := 0) (a := .D) (c := 236) c16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p18 : Poly := ⟨⟨1,55,56,42,43,268435456,536870911⟩,0,2,[⟨(-3),4,0,(-13)⟩,⟨(-1),0,56,(-48)⟩,⟨(-3),4,0,(-12)⟩,⟨3,(-4),4,9⟩,⟨0,0,4,(-1073741827)⟩,⟨(-1),0,56,(-31)⟩,⟨1,(-2),30,(-12)⟩,⟨0,0,2,(-536870913)⟩]⟩
theorem c18 : Cont p18.Holds 6 233 107 1 0 63 (-1) := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p18) (off := 0) (a := .D) (c := 233) c17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p19 : Poly := ⟨⟨1,110,111,42,43,134217728,268435455⟩,1,3,[⟨3,(-8),8,74⟩,⟨0,0,8,(-1073741827)⟩,⟨1,(-4),60,15⟩,⟨0,0,4,(-536870913)⟩,⟨0,1,(-42),(-4)⟩]⟩
theorem c19 : Cont p19.Holds 6 222 107 1 0 63 (-1) := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p19) (off := 0) (a := .V) (c := 222) c18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p20 : Poly := ⟨⟨1,221,222,153,154,67108864,134217727⟩,2,2,[⟨11,(-16),16,99⟩,⟨0,0,16,(-1073741835)⟩,⟨5,(-8),120,(-30)⟩,⟨0,0,8,(-536870917)⟩,⟨(-1),0,222,(-114)⟩,⟨1,(-2),86,(-40)⟩,⟨0,0,2,(-134217729)⟩]⟩
theorem c20 : Cont p20.Holds 6 219 107 1 0 63 (-1) := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p20) (off := 0) (a := .D) (c := 219) c19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p21 : Poly := ⟨⟨1,55,56,17,18,268435456,536870911⟩,0,2,[]⟩
theorem c21 : Cont p21.Holds 6 221 107 1 0 87 241 := by
  intro B l hc hr hp hd
  have h0 := alt_at (r := p21) (off := 0) (a := .X) (d := 87) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p22 : Poly := ⟨⟨1,110,111,72,73,134217728,268435455⟩,1,3,[⟨(-1),2,(-34),14⟩,⟨1,(-2),36,(-15)⟩,⟨0,0,2,(-268435457)⟩]⟩
theorem c22 : Cont p22.Holds 6 218 107 1 0 87 241 := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p22) (off := 0) (a := .D) (c := 218) c21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p23 : Poly := ⟨⟨1,221,222,183,184,67108864,134217727⟩,2,0,[⟨(-3),4,(-68),39⟩,⟨3,(-4),72,(-42)⟩,⟨0,0,4,(-268435459)⟩,⟨(-1),0,222,(-114)⟩,⟨1,(-2),146,(-70)⟩,⟨0,0,2,(-134217729)⟩]⟩
theorem c23 : Cont p23.Holds 6 215 107 1 0 87 241 := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p23) (off := 0) (a := .D) (c := 215) c22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p24 : Poly := ⟨⟨16,7090,7091,2452,2453,33554432,67108863⟩,3,1,[⟨0,0,32,(-1073741835)⟩,⟨0,0,16,(-536870917)⟩,⟨0,0,4,(-134217729)⟩,⟨0,0,8,(-268435463)⟩,⟨0,0,4,(-134217731)⟩,⟨0,0,2,(-67108865)⟩]⟩
theorem c24 : Cont p24.Holds 6 212 107 1 63 150 493 := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p24) (off := 0) (a := .U) (c := 212) c20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p24) (off := 63) (a := .D) (c := 212) c23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p25 : Poly := ⟨⟨16,14180,14181,4167,4168,16777216,33554431⟩,0,2,[⟨0,0,64,(-1073741867)⟩,⟨0,0,32,(-536870933)⟩,⟨0,0,8,(-134217733)⟩,⟨0,0,16,(-268435471)⟩,⟨0,0,8,(-134217735)⟩,⟨0,0,4,(-67108867)⟩,⟨16,(-32),(-5846),2971⟩,⟨0,0,2,(-33554433)⟩]⟩
theorem c25 : Cont p25.Holds 6 209 107 1 147 234 829 := by
  intro B l hc hr hp hd
  have h0 := alt_at (r := p25) (off := 0) (a := .X) (d := 84) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p25) (off := 84) (a := .D) (c := 209) c24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p26 : Poly := ⟨⟨256,453772,453773,50871,50872,8388608,16777215⟩,1,3,[⟨0,0,16,(-134217735)⟩,⟨0,0,8,(-67108867)⟩,⟨0,0,4,(-33554433)⟩,⟨0,0,128,(-1073741931)⟩,⟨0,0,64,(-536870965)⟩,⟨0,0,16,(-134217741)⟩,⟨0,0,32,(-268435487)⟩,⟨0,0,16,(-134217743)⟩,⟨0,0,8,(-67108871)⟩,⟨0,0,4,(-33554435)⟩,⟨0,0,2,(-16777217)⟩]⟩
theorem c26 : Cont p26.Holds 6 206 107 1 384 471 1777 := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p26) (off := 0) (a := .V) (c := 206) c15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p26) (off := 237) (a := .D) (c := 206) c25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p27 : Poly := ⟨⟨4096,14520705,14520706,111673,111674,4194304,8388607⟩,2,0,[⟨0,0,32,(-134217751)⟩,⟨0,0,16,(-67108875)⟩,⟨0,0,8,(-33554437)⟩,⟨0,0,256,(-1073742059)⟩,⟨0,0,128,(-536871029)⟩,⟨0,0,32,(-134217757)⟩,⟨0,0,64,(-268435519)⟩,⟨0,0,32,(-134217759)⟩,⟨0,0,16,(-67108879)⟩,⟨0,0,8,(-33554439)⟩,⟨0,0,4,(-16777219)⟩,⟨0,0,2,(-8388609)⟩]⟩
theorem c27 : Cont p27.Holds 6 203 107 1 870 957 3721 := by
  intro B l hc hr hp hd
  have h0 := same_at (r := p27) (off := 0) (a := .W) (d := 54) (q := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p27) (off := 486) (a := .D) (c := 203) c26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p28 : Poly := ⟨⟨4096,29041400,29041401,705976,705977,2097152,4194303⟩,3,1,[⟨0,0,32,(-67108875)⟩,⟨0,0,16,(-33554437)⟩,⟨0,0,32,(-67108879)⟩,⟨0,0,16,(-33554439)⟩,⟨0,0,8,(-16777219)⟩,⟨0,0,4,(-8388609)⟩,⟨0,0,64,(-134217783)⟩,⟨0,0,32,(-67108891)⟩,⟨0,0,16,(-33554445)⟩,⟨0,0,512,(-1073742315)⟩,⟨0,0,256,(-536871157)⟩,⟨0,0,64,(-134217789)⟩,⟨0,0,128,(-268435583)⟩,⟨0,0,64,(-134217791)⟩,⟨0,0,32,(-67108895)⟩,⟨0,0,16,(-33554447)⟩,⟨0,0,8,(-16777223)⟩,⟨0,0,4,(-8388611)⟩,⟨4096,0,(-29041410),28459393⟩,⟨(-2048),0,14520706,(-14229697)⟩,⟨(-4096),8192,27629454,(-13827015)⟩,⟨2048,(-4096),(-13814726),6913507⟩,⟨0,0,2,(-4194305)⟩]⟩
theorem c28 : Cont p28.Holds 6 200 107 1 1720 1807 7121 := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p28) (off := 0) (a := .U) (c := 200) c9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p28) (off := 850) (a := .D) (c := 200) c27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p29 : Poly := ⟨⟨4096,58082779,58082780,29747365,29747366,1048576,2097151⟩,0,2,[⟨0,0,64,(-67108907)⟩,⟨0,0,32,(-33554453)⟩,⟨0,0,64,(-67108911)⟩,⟨0,0,32,(-33554455)⟩,⟨0,0,16,(-16777227)⟩,⟨0,0,8,(-8388613)⟩,⟨0,0,128,(-134217847)⟩,⟨0,0,64,(-67108923)⟩,⟨0,0,32,(-33554461)⟩,⟨0,0,1024,(-1073742827)⟩,⟨0,0,512,(-536871413)⟩,⟨0,0,128,(-134217853)⟩,⟨0,0,256,(-268435711)⟩,⟨0,0,128,(-134217855)⟩,⟨0,0,64,(-67108927)⟩,⟨0,0,32,(-33554463)⟩,⟨0,0,16,(-16777231)⟩,⟨0,0,8,(-8388615)⟩,⟨4096,0,(-58082820),57513091⟩,⟨(-2048),0,29041412,(-28756547)⟩,⟨(-12288),16384,55258908,(-41493333)⟩,⟨6144,(-8192),(-27629452),20746665⟩,⟨0,0,4,(-4194307)⟩,⟨512,0,(-7260350),3631711⟩,⟨(-4096),0,58082802,(-29053689)⟩,⟨(-512),1024,(-176494),86711⟩,⟨0,0,2,(-2097153)⟩]⟩
theorem c29 : Cont p29.Holds 6 197 107 1 1720 1807 7121 := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p29) (off := 0) (a := .D) (c := 197) c28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p30 : Poly := ⟨⟨1,221,222,110,111,67108864,134217727⟩,2,0,[⟨1,(-2),0,2⟩]⟩
theorem c30 : Cont p30.Holds 6 219 107 1 0 58 (-1) := by
  intro B l hc hr hp hd
  have h0 := same_at (r := p30) (off := 0) (a := .W) (d := 58) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p31 : Poly := ⟨⟨1,443,444,332,333,33554432,67108863⟩,3,1,[⟨3,(-4),0,11⟩,⟨(-1),0,444,(-225)⟩,⟨1,(-2),222,(-108)⟩,⟨0,0,2,(-67108865)⟩]⟩
theorem c31 : Cont p31.Holds 6 216 107 1 0 58 (-1) := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p31) (off := 0) (a := .D) (c := 216) c30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p32 : Poly := ⟨⟨1,886,887,95,96,16777216,33554431⟩,0,2,[⟨7,(-8),(-5440),4792⟩,⟨3,(-4),(-2276),1719⟩,⟨0,0,4,(-67108867)⟩,⟨(-1),2,696,(-351)⟩,⟨0,0,2,(-33554433)⟩]⟩
theorem c32 : Cont p32.Holds 6 213 107 1 170 228 573 := by
  intro B l hc hr hp hd
  have h0 := alt_at (r := p32) (off := 0) (a := .X) (d := 85) (q := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p32) (off := 170) (a := .D) (c := 213) c31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p33 : Poly := ⟨⟨1,221,222,10,11,67108864,134217727⟩,2,2,[]⟩
theorem c33 : Cont p33.Holds 6 215 107 1 0 57 (-1) := by
  intro B l hc hr hp hd
  have h0 := same_at (r := p33) (off := 0) (a := .W) (d := 57) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p34 : Poly := ⟨⟨1,221,222,16,17,67108864,134217727⟩,2,0,[]⟩
theorem c34 : Cont p34.Holds 6 211 107 1 0 56 (-1) := by
  intro B l hc hr hp hd
  have h0 := same_at (r := p34) (off := 0) (a := .W) (d := 56) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p35 : Poly := ⟨⟨1,443,444,10,11,33554432,67108863⟩,3,1,[⟨(-1),0,444,(-7)⟩,⟨0,1,(-10),(-2)⟩,⟨(-1),0,444,(-453)⟩,⟨(-1),2,424,(-215)⟩,⟨1,(-2),(-422),214⟩,⟨0,0,2,(-67108865)⟩]⟩
theorem c35 : Cont p35.Holds 6 208 107 1 57 113 (-1) := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p35) (off := 0) (a := .U) (c := 208) c33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p35) (off := 57) (a := .D) (c := 208) c34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p36 : Poly := ⟨⟨1,886,887,121,122,16777216,33554431⟩,0,2,[⟨(-1),2,644,(-327)⟩,⟨(-3),4,2176,(-1644)⟩,⟨3,(-4),(-2172),1641⟩,⟨0,0,4,(-67108867)⟩,⟨(-1),2,644,(-325)⟩,⟨0,0,2,(-33554433)⟩]⟩
theorem c36 : Cont p36.Holds 6 205 107 1 140 196 225 := by
  intro B l hc hr hp hd
  have h0 := alt_at (r := p36) (off := 0) (a := .X) (d := 83) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p36) (off := 83) (a := .D) (c := 205) c35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p37 : Poly := ⟨⟨16,28360,28361,1526,1527,8388608,16777215⟩,1,3,[⟨0,0,8,(-67108867)⟩,⟨0,0,4,(-33554433)⟩,⟨(-3),4,4936,(-3716)⟩,⟨0,0,8,(-67108871)⟩,⟨(-3),4,4936,(-3714)⟩,⟨0,0,4,(-33554435)⟩,⟨0,0,2,(-16777217)⟩]⟩
theorem c37 : Cont p37.Holds 6 202 107 1 368 424 1137 := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p37) (off := 0) (a := .V) (c := 202) c32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p37) (off := 228) (a := .D) (c := 202) c36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p38 : Poly := ⟨⟨256,907545,907546,44025,44026,4194304,8388607⟩,2,2,[⟨0,0,16,(-67108875)⟩,⟨0,0,8,(-33554437)⟩,⟨0,0,16,(-67108879)⟩,⟨0,0,8,(-33554439)⟩,⟨0,0,4,(-16777219)⟩,⟨0,0,2,(-8388609)⟩]⟩
theorem c38 : Cont p38.Holds 6 199 107 1 792 848 2833 := by
  intro B l hc hr hp hd
  have h0 := same_at (r := p38) (off := 0) (a := .W) (d := 53) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p38) (off := 424) (a := .D) (c := 199) c37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p39 : Poly := ⟨⟨1,221,222,11,12,67108864,134217727⟩,2,2,[]⟩
theorem c39 : Cont p39.Holds 6 219 107 1 0 58 (-1) := by
  intro B l hc hr hp hd
  have h0 := same_at (r := p39) (off := 0) (a := .W) (d := 58) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p40 : Poly := ⟨⟨1,221,222,21,22,67108864,134217727⟩,2,0,[]⟩
theorem c40 : Cont p40.Holds 6 215 107 1 0 57 (-1) := by
  intro B l hc hr hp hd
  have h0 := same_at (r := p40) (off := 0) (a := .W) (d := 57) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p41 : Poly := ⟨⟨1,443,444,11,12,33554432,67108863⟩,3,1,[⟨(-1),0,444,(-7)⟩,⟨0,1,(-11),(-2)⟩,⟨(-1),0,444,(-457)⟩,⟨(-1),2,422,(-214)⟩,⟨1,(-2),(-420),213⟩,⟨0,0,2,(-67108865)⟩]⟩
theorem c41 : Cont p41.Holds 6 212 107 1 58 115 (-1) := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p41) (off := 0) (a := .U) (c := 212) c39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p41) (off := 58) (a := .D) (c := 212) c40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p42 : Poly := ⟨⟨1,886,887,118,119,16777216,33554431⟩,0,2,[⟨(-1),2,650,(-330)⟩,⟨(-3),4,2188,(-1653)⟩,⟨3,(-4),(-2184),1650⟩,⟨0,0,4,(-67108867)⟩,⟨(-1),2,650,(-328)⟩,⟨0,0,2,(-33554433)⟩]⟩
theorem c42 : Cont p42.Holds 6 209 107 1 142 199 229 := by
  intro B l hc hr hp hd
  have h0 := alt_at (r := p42) (off := 0) (a := .X) (d := 84) (q := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p42) (off := 84) (a := .D) (c := 209) c41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p43 : Poly := ⟨⟨1,886,887,28,29,16777216,33554431⟩,0,2,[]⟩
theorem c43 : Cont p43.Holds 6 201 107 1 82 164 549 := by
  intro B l hc hr hp hd
  have h0 := alt_at (r := p43) (off := 0) (a := .X) (d := 82) (q := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0

def p44 : Poly := ⟨⟨1,1772,1773,118,119,8388608,16777215⟩,1,3,[⟨(-1),4,1300,(-357)⟩,⟨3,(-8),(-4368),1715⟩,⟨0,0,8,(-67108867)⟩,⟨(-1),4,1300,(-355)⟩,⟨0,0,4,(-33554433)⟩,⟨0,1,(-118),(-4)⟩,⟨(-1),2,1536,(-771)⟩,⟨0,0,2,(-16777217)⟩]⟩
theorem c44 : Cont p44.Holds 6 198 107 1 281 363 1345 := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p44) (off := 0) (a := .V) (c := 198) c42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p44) (off := 199) (a := .D) (c := 198) c43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p45 : Poly := ⟨⟨16,56721,56722,302,303,4194304,8388607⟩,2,0,[⟨0,0,16,(-67108875)⟩,⟨0,0,8,(-33554437)⟩,⟨0,0,4,(-16777219)⟩,⟨0,0,2,(-8388609)⟩]⟩
theorem c45 : Cont p45.Holds 6 195 107 1 749 831 3217 := by
  intro B l hc hr hp hd
  have h0 := same_at (r := p45) (off := 0) (a := .W) (d := 52) (q := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p45) (off := 468) (a := .D) (c := 195) c44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p46 : Poly := ⟨⟨4096,29041442,29041443,704413,704414,2097152,4194303⟩,3,1,[⟨0,0,32,(-67108875)⟩,⟨0,0,16,(-33554437)⟩,⟨0,0,32,(-67108879)⟩,⟨0,0,16,(-33554439)⟩,⟨0,0,8,(-16777219)⟩,⟨0,0,4,(-8388609)⟩,⟨0,0,32,(-67108891)⟩,⟨0,0,16,(-33554445)⟩,⟨0,0,8,(-16777223)⟩,⟨0,0,4,(-8388611)⟩,⟨0,0,2,(-4194305)⟩]⟩
theorem c46 : Cont p46.Holds 6 192 107 1 1597 1679 6609 := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p46) (off := 0) (a := .U) (c := 192) c38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p46) (off := 848) (a := .D) (c := 192) c45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p47 : Poly := ⟨⟨1,14180,14181,310,311,1048576,2097151⟩,0,2,[⟨0,0,64,(-67108907)⟩,⟨0,0,32,(-33554453)⟩,⟨0,0,64,(-67108911)⟩,⟨0,0,32,(-33554455)⟩,⟨0,0,16,(-16777227)⟩,⟨0,0,8,(-8388613)⟩,⟨0,0,64,(-67108923)⟩,⟨0,0,32,(-33554461)⟩,⟨0,0,16,(-16777231)⟩,⟨0,0,8,(-8388615)⟩,⟨0,0,4,(-4194307)⟩,⟨2048,0,(-29041442),28764561⟩,⟨(-4096),0,58082886,(-57529123)⟩,⟨(-4096),8192,55541958,(-27783267)⟩,⟨2048,(-4096),(-27770978),13891633⟩,⟨0,0,2,(-2097153)⟩]⟩
theorem c47 : Cont p47.Holds 6 189 107 1 3335 3417 13561 := by
  intro B l hc hr hp hd
  have h0 := alt_at (r := p47) (off := 0) (a := .X) (d := 79) (q := 22) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p47) (off := 1738) (a := .D) (c := 189) c46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p48 : Poly := ⟨⟨690211,19574889369,19574889369,5012685299,5012685299,690211,690211⟩,1,3,[]⟩
theorem c48 : Cont p48.Holds 6 186 107 1 5142 5224 20789 := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p48) (off := 0) (a := .V) (c := 186) c29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  have h1 := child_at (r := p48) (off := 1807) (a := .D) (c := 186) c47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using (rch_trans h0 h1)

def p49 : Poly := ⟨⟨1,56721,56722,35623,35624,262144,524287⟩,2,2,[⟨690211,0,(-39149778738),19576960002⟩,⟨(-690211),0,39149778738,(-19576960002)⟩,⟨(-690211),1380422,(-10025370598),5010614666⟩,⟨690211,(-1380422),10025370598,(-5010614666)⟩,⟨0,0,1,(-345106)⟩,⟨0,0,(-1),345106⟩]⟩
theorem c49 : Cont p49.Holds 6 183 107 1 5142 5224 20789 := by
  intro B l hc hr hp hd
  have h0 := child_at (r := p49) (off := 0) (a := .D) (c := 183) c48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hr hp hd
  simpa using h0
end H272ContPilot100
