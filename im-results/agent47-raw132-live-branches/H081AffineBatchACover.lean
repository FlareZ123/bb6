import H081AffineCover
import H081AffineBatchA

namespace BB6Coverage.Agent47H081.Affine
open BB6Coverage Agent31Pump

private theorem check_leaf (c : Cell) (cert : Certificate) (he : cert.cell=c) (hc : cert.check=true) :
    (CoverTree.leaf cert).check c=true := by simp [CoverTree.check,he,hc]
private theorem check_splitN (c : Cell) (lo hi : CoverTree)
    (hl : lo.check (c.splitN false)=true) (hh : hi.check (c.splitN true)=true) :
    (CoverTree.splitN lo hi).check c=true := by simp only [CoverTree.check,hl,hh,Bool.and_self]
private theorem check_splitM (c : Cell) (lo hi : CoverTree)
    (hl : lo.check (c.splitM false)=true) (hh : hi.check (c.splitM true)=true) :
    (CoverTree.splitM lo hi).check c=true := by simp only [CoverTree.check,hl,hh,Bool.and_self]

def batchNode0 : CoverTree := .leaf cert_0
theorem batchNode0_checked : batchNode0.check ⟨24,4,27,48⟩=true :=
  check_leaf _ _ rfl cert_0_checked

def batchNode1 : CoverTree := .leaf cert_18
theorem batchNode1_checked : batchNode1.check ⟨24,16,51,192⟩=true :=
  check_leaf _ _ rfl cert_18_checked

def batchNode2 : CoverTree := .splitM batchNode1 .openLeaf
theorem batchNode2_checked : batchNode2.check ⟨24,16,51,96⟩=true :=
  check_splitM _ _ _ (batchNode1_checked) (rfl)

def batchNode3 : CoverTree := .splitM batchNode2 .openLeaf
theorem batchNode3_checked : batchNode3.check ⟨24,16,51,48⟩=true :=
  check_splitM _ _ _ (batchNode2_checked) (rfl)

def batchNode4 : CoverTree := .leaf cert_19
theorem batchNode4_checked : batchNode4.check ⟨32,16,147,192⟩=true :=
  check_leaf _ _ rfl cert_19_checked

def batchNode5 : CoverTree := .splitM .openLeaf batchNode4
theorem batchNode5_checked : batchNode5.check ⟨32,16,51,96⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode4_checked)

def batchNode6 : CoverTree := .leaf cert_20
theorem batchNode6_checked : batchNode6.check ⟨32,16,99,192⟩=true :=
  check_leaf _ _ rfl cert_20_checked

def batchNode7 : CoverTree := .splitM batchNode6 .openLeaf
theorem batchNode7_checked : batchNode7.check ⟨32,16,99,96⟩=true :=
  check_splitM _ _ _ (batchNode6_checked) (rfl)

def batchNode8 : CoverTree := .splitM batchNode5 batchNode7
theorem batchNode8_checked : batchNode8.check ⟨32,16,51,48⟩=true :=
  check_splitM _ _ _ (batchNode5_checked) (batchNode7_checked)

def batchNode9 : CoverTree := .splitN batchNode3 batchNode8
theorem batchNode9_checked : batchNode9.check ⟨24,8,51,48⟩=true :=
  check_splitN _ _ _ (batchNode3_checked) (batchNode8_checked)

def batchNode10 : CoverTree := .leaf cert_6
theorem batchNode10_checked : batchNode10.check ⟨28,16,51,48⟩=true :=
  check_leaf _ _ rfl cert_6_checked

def batchNode11 : CoverTree := .leaf cert_7
theorem batchNode11_checked : batchNode11.check ⟨36,16,51,48⟩=true :=
  check_leaf _ _ rfl cert_7_checked

def batchNode12 : CoverTree := .splitN batchNode10 batchNode11
theorem batchNode12_checked : batchNode12.check ⟨28,8,51,48⟩=true :=
  check_splitN _ _ _ (batchNode10_checked) (batchNode11_checked)

def batchNode13 : CoverTree := .splitN batchNode9 batchNode12
theorem batchNode13_checked : batchNode13.check ⟨24,4,51,48⟩=true :=
  check_splitN _ _ _ (batchNode9_checked) (batchNode12_checked)

def batchNode14 : CoverTree := .splitM batchNode0 batchNode13
theorem batchNode14_checked : batchNode14.check ⟨24,4,27,24⟩=true :=
  check_splitM _ _ _ (batchNode0_checked) (batchNode13_checked)

def batchNode15 : CoverTree := .leaf cert_23
theorem batchNode15_checked : batchNode15.check ⟨32,16,87,192⟩=true :=
  check_leaf _ _ rfl cert_23_checked

def batchNode16 : CoverTree := .splitN .openLeaf batchNode15
theorem batchNode16_checked : batchNode16.check ⟨24,8,87,192⟩=true :=
  check_splitN _ _ _ (rfl) (batchNode15_checked)

def batchNode17 : CoverTree := .splitN batchNode16 .openLeaf
theorem batchNode17_checked : batchNode17.check ⟨24,4,87,192⟩=true :=
  check_splitN _ _ _ (batchNode16_checked) (rfl)

def batchNode18 : CoverTree := .leaf cert_10
theorem batchNode18_checked : batchNode18.check ⟨24,4,183,192⟩=true :=
  check_leaf _ _ rfl cert_10_checked

def batchNode19 : CoverTree := .splitM batchNode17 batchNode18
theorem batchNode19_checked : batchNode19.check ⟨24,4,87,96⟩=true :=
  check_splitM _ _ _ (batchNode17_checked) (batchNode18_checked)

def batchNode20 : CoverTree := .splitM .openLeaf batchNode19
theorem batchNode20_checked : batchNode20.check ⟨24,4,39,48⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode19_checked)

def batchNode21 : CoverTree := .leaf cert_12
theorem batchNode21_checked : batchNode21.check ⟨24,16,63,48⟩=true :=
  check_leaf _ _ rfl cert_12_checked

def batchNode22 : CoverTree := .splitN batchNode21 .openLeaf
theorem batchNode22_checked : batchNode22.check ⟨24,8,63,48⟩=true :=
  check_splitN _ _ _ (batchNode21_checked) (rfl)

def batchNode23 : CoverTree := .leaf cert_13
theorem batchNode23_checked : batchNode23.check ⟨28,16,63,48⟩=true :=
  check_leaf _ _ rfl cert_13_checked

def batchNode24 : CoverTree := .leaf cert_14
theorem batchNode24_checked : batchNode24.check ⟨36,16,63,48⟩=true :=
  check_leaf _ _ rfl cert_14_checked

def batchNode25 : CoverTree := .splitN batchNode23 batchNode24
theorem batchNode25_checked : batchNode25.check ⟨28,8,63,48⟩=true :=
  check_splitN _ _ _ (batchNode23_checked) (batchNode24_checked)

def batchNode26 : CoverTree := .splitN batchNode22 batchNode25
theorem batchNode26_checked : batchNode26.check ⟨24,4,63,48⟩=true :=
  check_splitN _ _ _ (batchNode22_checked) (batchNode25_checked)

def batchNode27 : CoverTree := .splitM batchNode20 batchNode26
theorem batchNode27_checked : batchNode27.check ⟨24,4,39,24⟩=true :=
  check_splitM _ _ _ (batchNode20_checked) (batchNode26_checked)

def batchNode28 : CoverTree := .splitM batchNode14 batchNode27
theorem batchNode28_checked : batchNode28.check ⟨24,4,27,12⟩=true :=
  check_splitM _ _ _ (batchNode14_checked) (batchNode27_checked)

def batchNode29 : CoverTree := .splitM .openLeaf batchNode28
theorem batchNode29_checked : batchNode29.check ⟨24,4,21,6⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode28_checked)

def batchNode30 : CoverTree := .leaf cert_24
theorem batchNode30_checked : batchNode30.check ⟨24,16,102,192⟩=true :=
  check_leaf _ _ rfl cert_24_checked

def batchNode31 : CoverTree := .splitM batchNode30 .openLeaf
theorem batchNode31_checked : batchNode31.check ⟨24,16,102,96⟩=true :=
  check_splitM _ _ _ (batchNode30_checked) (rfl)

def batchNode32 : CoverTree := .splitM .openLeaf batchNode31
theorem batchNode32_checked : batchNode32.check ⟨24,16,54,48⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode31_checked)

def batchNode33 : CoverTree := .splitM .openLeaf batchNode32
theorem batchNode33_checked : batchNode33.check ⟨24,16,30,24⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode32_checked)

def batchNode34 : CoverTree := .leaf cert_17
theorem batchNode34_checked : batchNode34.check ⟨24,16,42,48⟩=true :=
  check_leaf _ _ rfl cert_17_checked

def batchNode35 : CoverTree := .splitM batchNode34 .openLeaf
theorem batchNode35_checked : batchNode35.check ⟨24,16,42,24⟩=true :=
  check_splitM _ _ _ (batchNode34_checked) (rfl)

def batchNode36 : CoverTree := .splitM batchNode33 batchNode35
theorem batchNode36_checked : batchNode36.check ⟨24,16,30,12⟩=true :=
  check_splitM _ _ _ (batchNode33_checked) (batchNode35_checked)

def batchNode37 : CoverTree := .splitM .openLeaf batchNode36
theorem batchNode37_checked : batchNode37.check ⟨24,16,24,6⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode36_checked)

def batchNode38 : CoverTree := .splitN batchNode37 .openLeaf
theorem batchNode38_checked : batchNode38.check ⟨24,8,24,6⟩=true :=
  check_splitN _ _ _ (batchNode37_checked) (rfl)

def batchNode39 : CoverTree := .leaf cert_26
theorem batchNode39_checked : batchNode39.check ⟨28,64,42,48⟩=true :=
  check_leaf _ _ rfl cert_26_checked

def batchNode40 : CoverTree := .splitM batchNode39 .openLeaf
theorem batchNode40_checked : batchNode40.check ⟨28,64,42,24⟩=true :=
  check_splitM _ _ _ (batchNode39_checked) (rfl)

def batchNode41 : CoverTree := .splitM .openLeaf batchNode40
theorem batchNode41_checked : batchNode41.check ⟨28,64,30,12⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode40_checked)

def batchNode42 : CoverTree := .splitM .openLeaf batchNode41
theorem batchNode42_checked : batchNode42.check ⟨28,64,24,6⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode41_checked)

def batchNode43 : CoverTree := .leaf cert_27
theorem batchNode43_checked : batchNode43.check ⟨60,64,42,48⟩=true :=
  check_leaf _ _ rfl cert_27_checked

def batchNode44 : CoverTree := .splitM batchNode43 .openLeaf
theorem batchNode44_checked : batchNode44.check ⟨60,64,42,24⟩=true :=
  check_splitM _ _ _ (batchNode43_checked) (rfl)

def batchNode45 : CoverTree := .splitM .openLeaf batchNode44
theorem batchNode45_checked : batchNode45.check ⟨60,64,30,12⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode44_checked)

def batchNode46 : CoverTree := .splitM .openLeaf batchNode45
theorem batchNode46_checked : batchNode46.check ⟨60,64,24,6⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode45_checked)

def batchNode47 : CoverTree := .splitN batchNode42 batchNode46
theorem batchNode47_checked : batchNode47.check ⟨28,32,24,6⟩=true :=
  check_splitN _ _ _ (batchNode42_checked) (batchNode46_checked)

def batchNode48 : CoverTree := .leaf cert_28
theorem batchNode48_checked : batchNode48.check ⟨44,64,42,48⟩=true :=
  check_leaf _ _ rfl cert_28_checked

def batchNode49 : CoverTree := .splitM batchNode48 .openLeaf
theorem batchNode49_checked : batchNode49.check ⟨44,64,42,24⟩=true :=
  check_splitM _ _ _ (batchNode48_checked) (rfl)

def batchNode50 : CoverTree := .splitM .openLeaf batchNode49
theorem batchNode50_checked : batchNode50.check ⟨44,64,30,12⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode49_checked)

def batchNode51 : CoverTree := .splitM .openLeaf batchNode50
theorem batchNode51_checked : batchNode51.check ⟨44,64,24,6⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode50_checked)

def batchNode52 : CoverTree := .splitN batchNode51 .openLeaf
theorem batchNode52_checked : batchNode52.check ⟨44,32,24,6⟩=true :=
  check_splitN _ _ _ (batchNode51_checked) (rfl)

def batchNode53 : CoverTree := .splitN batchNode47 batchNode52
theorem batchNode53_checked : batchNode53.check ⟨28,16,24,6⟩=true :=
  check_splitN _ _ _ (batchNode47_checked) (batchNode52_checked)

def batchNode54 : CoverTree := .leaf cert_29
theorem batchNode54_checked : batchNode54.check ⟨36,64,42,48⟩=true :=
  check_leaf _ _ rfl cert_29_checked

def batchNode55 : CoverTree := .splitM batchNode54 .openLeaf
theorem batchNode55_checked : batchNode55.check ⟨36,64,42,24⟩=true :=
  check_splitM _ _ _ (batchNode54_checked) (rfl)

def batchNode56 : CoverTree := .splitM .openLeaf batchNode55
theorem batchNode56_checked : batchNode56.check ⟨36,64,30,12⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode55_checked)

def batchNode57 : CoverTree := .splitM .openLeaf batchNode56
theorem batchNode57_checked : batchNode57.check ⟨36,64,24,6⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode56_checked)

def batchNode58 : CoverTree := .leaf cert_30
theorem batchNode58_checked : batchNode58.check ⟨68,64,42,48⟩=true :=
  check_leaf _ _ rfl cert_30_checked

def batchNode59 : CoverTree := .splitM batchNode58 .openLeaf
theorem batchNode59_checked : batchNode59.check ⟨68,64,42,24⟩=true :=
  check_splitM _ _ _ (batchNode58_checked) (rfl)

def batchNode60 : CoverTree := .splitM .openLeaf batchNode59
theorem batchNode60_checked : batchNode60.check ⟨68,64,30,12⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode59_checked)

def batchNode61 : CoverTree := .splitM .openLeaf batchNode60
theorem batchNode61_checked : batchNode61.check ⟨68,64,24,6⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode60_checked)

def batchNode62 : CoverTree := .splitN batchNode57 batchNode61
theorem batchNode62_checked : batchNode62.check ⟨36,32,24,6⟩=true :=
  check_splitN _ _ _ (batchNode57_checked) (batchNode61_checked)

def batchNode63 : CoverTree := .leaf cert_31
theorem batchNode63_checked : batchNode63.check ⟨52,64,42,48⟩=true :=
  check_leaf _ _ rfl cert_31_checked

def batchNode64 : CoverTree := .splitM batchNode63 .openLeaf
theorem batchNode64_checked : batchNode64.check ⟨52,64,42,24⟩=true :=
  check_splitM _ _ _ (batchNode63_checked) (rfl)

def batchNode65 : CoverTree := .splitM .openLeaf batchNode64
theorem batchNode65_checked : batchNode65.check ⟨52,64,30,12⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode64_checked)

def batchNode66 : CoverTree := .splitM .openLeaf batchNode65
theorem batchNode66_checked : batchNode66.check ⟨52,64,24,6⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode65_checked)

def batchNode67 : CoverTree := .splitN batchNode66 .openLeaf
theorem batchNode67_checked : batchNode67.check ⟨52,32,24,6⟩=true :=
  check_splitN _ _ _ (batchNode66_checked) (rfl)

def batchNode68 : CoverTree := .splitN batchNode62 batchNode67
theorem batchNode68_checked : batchNode68.check ⟨36,16,24,6⟩=true :=
  check_splitN _ _ _ (batchNode62_checked) (batchNode67_checked)

def batchNode69 : CoverTree := .splitN batchNode53 batchNode68
theorem batchNode69_checked : batchNode69.check ⟨28,8,24,6⟩=true :=
  check_splitN _ _ _ (batchNode53_checked) (batchNode68_checked)

def batchNode70 : CoverTree := .splitN batchNode38 batchNode69
theorem batchNode70_checked : batchNode70.check ⟨24,4,24,6⟩=true :=
  check_splitN _ _ _ (batchNode38_checked) (batchNode69_checked)

def batchNode71 : CoverTree := .splitM batchNode29 batchNode70
theorem batchNode71_checked : batchNode71.check ⟨24,4,21,3⟩=true :=
  check_splitM _ _ _ (batchNode29_checked) (batchNode70_checked)

def batchNode72 : CoverTree := .leaf cert_2
theorem batchNode72_checked : batchNode72.check ⟨26,16,33,48⟩=true :=
  check_leaf _ _ rfl cert_2_checked

def batchNode73 : CoverTree := .splitM batchNode72 .openLeaf
theorem batchNode73_checked : batchNode73.check ⟨26,16,33,24⟩=true :=
  check_splitM _ _ _ (batchNode72_checked) (rfl)

def batchNode74 : CoverTree := .splitM .openLeaf batchNode73
theorem batchNode74_checked : batchNode74.check ⟨26,16,21,12⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode73_checked)

def batchNode75 : CoverTree := .leaf cert_3
theorem batchNode75_checked : batchNode75.check ⟨34,16,57,48⟩=true :=
  check_leaf _ _ rfl cert_3_checked

def batchNode76 : CoverTree := .splitM .openLeaf batchNode75
theorem batchNode76_checked : batchNode76.check ⟨34,16,33,24⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode75_checked)

def batchNode77 : CoverTree := .splitM .openLeaf batchNode76
theorem batchNode77_checked : batchNode77.check ⟨34,16,21,12⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode76_checked)

def batchNode78 : CoverTree := .splitN batchNode74 batchNode77
theorem batchNode78_checked : batchNode78.check ⟨26,8,21,12⟩=true :=
  check_splitN _ _ _ (batchNode74_checked) (batchNode77_checked)

def batchNode79 : CoverTree := .leaf cert_4
theorem batchNode79_checked : batchNode79.check ⟨30,16,45,48⟩=true :=
  check_leaf _ _ rfl cert_4_checked

def batchNode80 : CoverTree := .splitM .openLeaf batchNode79
theorem batchNode80_checked : batchNode80.check ⟨30,16,21,24⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode79_checked)

def batchNode81 : CoverTree := .splitM batchNode80 .openLeaf
theorem batchNode81_checked : batchNode81.check ⟨30,16,21,12⟩=true :=
  check_splitM _ _ _ (batchNode80_checked) (rfl)

def batchNode82 : CoverTree := .leaf cert_5
theorem batchNode82_checked : batchNode82.check ⟨38,16,21,48⟩=true :=
  check_leaf _ _ rfl cert_5_checked

def batchNode83 : CoverTree := .splitM batchNode82 .openLeaf
theorem batchNode83_checked : batchNode83.check ⟨38,16,21,24⟩=true :=
  check_splitM _ _ _ (batchNode82_checked) (rfl)

def batchNode84 : CoverTree := .splitM batchNode83 .openLeaf
theorem batchNode84_checked : batchNode84.check ⟨38,16,21,12⟩=true :=
  check_splitM _ _ _ (batchNode83_checked) (rfl)

def batchNode85 : CoverTree := .splitN batchNode81 batchNode84
theorem batchNode85_checked : batchNode85.check ⟨30,8,21,12⟩=true :=
  check_splitN _ _ _ (batchNode81_checked) (batchNode84_checked)

def batchNode86 : CoverTree := .splitN batchNode78 batchNode85
theorem batchNode86_checked : batchNode86.check ⟨26,4,21,12⟩=true :=
  check_splitN _ _ _ (batchNode78_checked) (batchNode85_checked)

def batchNode87 : CoverTree := .leaf cert_1
theorem batchNode87_checked : batchNode87.check ⟨26,4,27,48⟩=true :=
  check_leaf _ _ rfl cert_1_checked

def batchNode88 : CoverTree := .leaf cert_21
theorem batchNode88_checked : batchNode88.check ⟨26,16,195,192⟩=true :=
  check_leaf _ _ rfl cert_21_checked

def batchNode89 : CoverTree := .splitM .openLeaf batchNode88
theorem batchNode89_checked : batchNode89.check ⟨26,16,99,96⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode88_checked)

def batchNode90 : CoverTree := .splitM .openLeaf batchNode89
theorem batchNode90_checked : batchNode90.check ⟨26,16,51,48⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode89_checked)

def batchNode91 : CoverTree := .leaf cert_22
theorem batchNode91_checked : batchNode91.check ⟨34,16,99,192⟩=true :=
  check_leaf _ _ rfl cert_22_checked

def batchNode92 : CoverTree := .splitM batchNode91 .openLeaf
theorem batchNode92_checked : batchNode92.check ⟨34,16,99,96⟩=true :=
  check_splitM _ _ _ (batchNode91_checked) (rfl)

def batchNode93 : CoverTree := .splitM .openLeaf batchNode92
theorem batchNode93_checked : batchNode93.check ⟨34,16,51,48⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode92_checked)

def batchNode94 : CoverTree := .splitN batchNode90 batchNode93
theorem batchNode94_checked : batchNode94.check ⟨26,8,51,48⟩=true :=
  check_splitN _ _ _ (batchNode90_checked) (batchNode93_checked)

def batchNode95 : CoverTree := .leaf cert_8
theorem batchNode95_checked : batchNode95.check ⟨30,16,51,48⟩=true :=
  check_leaf _ _ rfl cert_8_checked

def batchNode96 : CoverTree := .leaf cert_9
theorem batchNode96_checked : batchNode96.check ⟨38,16,51,48⟩=true :=
  check_leaf _ _ rfl cert_9_checked

def batchNode97 : CoverTree := .splitN batchNode95 batchNode96
theorem batchNode97_checked : batchNode97.check ⟨30,8,51,48⟩=true :=
  check_splitN _ _ _ (batchNode95_checked) (batchNode96_checked)

def batchNode98 : CoverTree := .splitN batchNode94 batchNode97
theorem batchNode98_checked : batchNode98.check ⟨26,4,51,48⟩=true :=
  check_splitN _ _ _ (batchNode94_checked) (batchNode97_checked)

def batchNode99 : CoverTree := .splitM batchNode87 batchNode98
theorem batchNode99_checked : batchNode99.check ⟨26,4,27,24⟩=true :=
  check_splitM _ _ _ (batchNode87_checked) (batchNode98_checked)

def batchNode100 : CoverTree := .leaf cert_11
theorem batchNode100_checked : batchNode100.check ⟨26,4,183,192⟩=true :=
  check_leaf _ _ rfl cert_11_checked

def batchNode101 : CoverTree := .splitM .openLeaf batchNode100
theorem batchNode101_checked : batchNode101.check ⟨26,4,87,96⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode100_checked)

def batchNode102 : CoverTree := .splitM .openLeaf batchNode101
theorem batchNode102_checked : batchNode102.check ⟨26,4,39,48⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode101_checked)

def batchNode103 : CoverTree := .leaf cert_15
theorem batchNode103_checked : batchNode103.check ⟨26,16,63,48⟩=true :=
  check_leaf _ _ rfl cert_15_checked

def batchNode104 : CoverTree := .leaf cert_16
theorem batchNode104_checked : batchNode104.check ⟨34,16,63,48⟩=true :=
  check_leaf _ _ rfl cert_16_checked

def batchNode105 : CoverTree := .splitN batchNode103 batchNode104
theorem batchNode105_checked : batchNode105.check ⟨26,8,63,48⟩=true :=
  check_splitN _ _ _ (batchNode103_checked) (batchNode104_checked)

def batchNode106 : CoverTree := .splitN batchNode105 .openLeaf
theorem batchNode106_checked : batchNode106.check ⟨26,4,63,48⟩=true :=
  check_splitN _ _ _ (batchNode105_checked) (rfl)

def batchNode107 : CoverTree := .splitM batchNode102 batchNode106
theorem batchNode107_checked : batchNode107.check ⟨26,4,39,24⟩=true :=
  check_splitM _ _ _ (batchNode102_checked) (batchNode106_checked)

def batchNode108 : CoverTree := .splitM batchNode99 batchNode107
theorem batchNode108_checked : batchNode108.check ⟨26,4,27,12⟩=true :=
  check_splitM _ _ _ (batchNode99_checked) (batchNode107_checked)

def batchNode109 : CoverTree := .splitM batchNode86 batchNode108
theorem batchNode109_checked : batchNode109.check ⟨26,4,21,6⟩=true :=
  check_splitM _ _ _ (batchNode86_checked) (batchNode108_checked)

def batchNode110 : CoverTree := .leaf cert_25
theorem batchNode110_checked : batchNode110.check ⟨34,16,150,192⟩=true :=
  check_leaf _ _ rfl cert_25_checked

def batchNode111 : CoverTree := .splitM .openLeaf batchNode110
theorem batchNode111_checked : batchNode111.check ⟨34,16,54,96⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode110_checked)

def batchNode112 : CoverTree := .splitM batchNode111 .openLeaf
theorem batchNode112_checked : batchNode112.check ⟨34,16,54,48⟩=true :=
  check_splitM _ _ _ (batchNode111_checked) (rfl)

def batchNode113 : CoverTree := .splitM .openLeaf batchNode112
theorem batchNode113_checked : batchNode113.check ⟨34,16,30,24⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode112_checked)

def batchNode114 : CoverTree := .splitM batchNode113 .openLeaf
theorem batchNode114_checked : batchNode114.check ⟨34,16,30,12⟩=true :=
  check_splitM _ _ _ (batchNode113_checked) (rfl)

def batchNode115 : CoverTree := .splitM .openLeaf batchNode114
theorem batchNode115_checked : batchNode115.check ⟨34,16,24,6⟩=true :=
  check_splitM _ _ _ (rfl) (batchNode114_checked)

def batchNode116 : CoverTree := .splitN .openLeaf batchNode115
theorem batchNode116_checked : batchNode116.check ⟨26,8,24,6⟩=true :=
  check_splitN _ _ _ (rfl) (batchNode115_checked)

def batchNode117 : CoverTree := .splitN batchNode116 .openLeaf
theorem batchNode117_checked : batchNode117.check ⟨26,4,24,6⟩=true :=
  check_splitN _ _ _ (batchNode116_checked) (rfl)

def batchNode118 : CoverTree := .splitM batchNode109 batchNode117
theorem batchNode118_checked : batchNode118.check ⟨26,4,21,3⟩=true :=
  check_splitM _ _ _ (batchNode109_checked) (batchNode117_checked)

def batchNode119 : CoverTree := .splitN batchNode71 batchNode118
theorem batchNode119_checked : batchNode119.check ⟨24,2,21,3⟩=true :=
  check_splitN _ _ _ (batchNode71_checked) (batchNode118_checked)

def batchNode120 : CoverTree := .splitN .openLeaf batchNode119
theorem batchNode120_checked : batchNode120.check ⟨23,1,21,3⟩=true :=
  check_splitN _ _ _ (rfl) (batchNode119_checked)

def batchA : CoverTree := batchNode120
theorem batchA_checked : batchA.check rootCell=true := batchNode120_checked

theorem batchA_return (n m : Nat) (hb : BalancedPair n m)
    (hc : batchA.covered (n-23) ((m-21)/3)=true) : PairReturn n m :=
  root_covered_return batchA batchA_checked n m hb hc

#print axioms batchA_return
end BB6Coverage.Agent47H081.Affine
