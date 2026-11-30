import PackedPrefixAudit

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent3E1RAB1LongCycle
open BB6Coverage BB6Coverage.FAR BB6Coverage.Agent13PackedZipper
open BB6Coverage.Agent50SideCycle BB6.Agent3PackedCycle BB6.Agent48PackedPrefix
open BB6.Agent13BlankDelay

def ctr : PartialMachine := fromCodes [7,17,11,4,14,21,6,16,9,3,24,1]

/-- A side-bounded run composes exactly; no simulation oracle is assumed. -/
theorem window_add (p : PartialMachine) (right : Bool) (b : Int) (n k : Nat) (z : H) :
    windowH p right b (n+k) z =
      (windowH p right b n z).bind (windowH p right b k) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    by_cases hs : side right b z.h
    · simp only [windowH, if_pos hs]
      cases he : stepH p z with
      | none => rfl
      | some u => exact ih u
    · simp only [windowH, if_neg hs, Option.bind_none]

def z0 : H := startH

def z256 : H := ⟨⟨4,0x21270,0x0⟩,(8)⟩
theorem run_0_256 : runH ctr 256 z0 = some z256 := by decide +kernel
theorem prefix_256 : runH ctr 256 startH = some z256 := run_0_256
def z512 : H := ⟨⟨0,0x22a1,0x7e3⟩,(-2)⟩
theorem run_256_512 : runH ctr 256 z256 = some z512 := by decide +kernel
theorem prefix_512 : runH ctr 512 startH = some z512 := by
  rw [show (512 : Nat) = 256+256 by decide, runH_add, prefix_256]
  exact run_256_512
def z768 : H := ⟨⟨4,0x22a40345,0x7⟩,(14)⟩
theorem run_512_768 : runH ctr 256 z512 = some z768 := by decide +kernel
theorem prefix_768 : runH ctr 768 startH = some z768 := by
  rw [show (768 : Nat) = 512+256 by decide, runH_add, prefix_512]
  exact run_512_768
def z1024 : H := ⟨⟨1,0x22a4127,0x3f3f⟩,(10)⟩
theorem run_768_1024 : runH ctr 256 z768 = some z1024 := by decide +kernel
theorem prefix_1024 : runH ctr 1024 startH = some z1024 := by
  rw [show (1024 : Nat) = 768+256 by decide, runH_add, prefix_768]
  exact run_768_1024
def z1280 : H := ⟨⟨1,0x8,0x1f87e3f7e0⟩,(-12)⟩
theorem run_1024_1280 : runH ctr 256 z1024 = some z1280 := by decide +kernel
theorem prefix_1280 : runH ctr 1280 startH = some z1280 := by
  rw [show (1280 : Nat) = 1024+256 by decide, runH_add, prefix_1024]
  exact run_1024_1280
def z1536 : H := ⟨⟨3,0xc9c9c02065,0x1⟩,(24)⟩
theorem run_1280_1536 : runH ctr 256 z1280 = some z1536 := by decide +kernel
theorem prefix_1536 : runH ctr 1536 startH = some z1536 := by
  rw [show (1536 : Nat) = 1280+256 by decide, runH_add, prefix_1280]
  exact run_1280_1536
def z1792 : H := ⟨⟨4,0x32727040,0x73c2⟩,(14)⟩
theorem run_1536_1792 : runH ctr 256 z1536 = some z1792 := by decide +kernel
theorem prefix_1792 : runH ctr 1792 startH = some z1792 := by
  rw [show (1792 : Nat) = 1536+256 by decide, runH_add, prefix_1536]
  exact run_1536_1792
def z2048 : H := ⟨⟨2,0x3272705158a,0x3f⟩,(26)⟩
theorem run_1792_2048 : runH ctr 256 z1792 = some z2048 := by decide +kernel
theorem prefix_2048 : runH ctr 2048 startH = some z2048 := by
  rw [show (2048 : Nat) = 1792+256 by decide, runH_add, prefix_1792]
  exact run_1792_2048
def z2304 : H := ⟨⟨4,0x10,0x1f87dff3f3f⟩,(-14)⟩
theorem run_2048_2304 : runH ctr 256 z2048 = some z2304 := by decide +kernel
theorem prefix_2304 : runH ctr 2304 startH = some z2304 := by
  rw [show (2304 : Nat) = 2048+256 by decide, runH_add, prefix_2048]
  exact run_2048_2304
def z2560 : H := ⟨⟨0,0x405c5c548848,0x0⟩,(28)⟩
theorem run_2304_2560 : runH ctr 256 z2304 = some z2560 := by decide +kernel
theorem prefix_2560 : runH ctr 2560 startH = some z2560 := by
  rw [show (2560 : Nat) = 2304+256 by decide, runH_add, prefix_2304]
  exact run_2304_2560
def z2816 : H := ⟨⟨0,0x101717930931c8,0x0⟩,(34)⟩
theorem run_2560_2816 : runH ctr 256 z2560 = some z2816 := by decide +kernel
theorem prefix_2816 : runH ctr 2816 startH = some z2816 := by
  rw [show (2816 : Nat) = 2560+256 by decide, runH_add, prefix_2560]
  exact run_2560_2816
def z3072 : H := ⟨⟨0,0x405c5e4d15c556,0x1⟩,(36)⟩
theorem run_2816_3072 : runH ctr 256 z2816 = some z3072 := by decide +kernel
theorem prefix_3072 : runH ctr 3072 startH = some z3072 := by
  rw [show (3072 : Nat) = 2816+256 by decide, runH_add, prefix_2816]
  exact run_2816_3072
def z3328 : H := ⟨⟨3,0x42,0x1f87e1f9f9f⟩,(-12)⟩
theorem run_3072_3328 : runH ctr 256 z3072 = some z3328 := by decide +kernel
theorem prefix_3328 : runH ctr 3328 startH = some z3328 := by
  rw [show (3328 : Nat) = 3072+256 by decide, runH_add, prefix_3072]
  exact run_3072_3328
def z3584 : H := ⟨⟨2,0x0,0x7e1f8fc3f1f7f⟩,(-22)⟩
theorem run_3328_3584 : runH ctr 256 z3328 = some z3584 := by decide +kernel
theorem prefix_3584 : runH ctr 3584 startH = some z3584 := by
  rw [show (3584 : Nat) = 3328+256 by decide, runH_add, prefix_3328]
  exact run_3328_3584
def z3840 : H := ⟨⟨4,0x115201030,0x1f8fc0⟩,(8)⟩
theorem run_3584_3840 : runH ctr 256 z3584 = some z3840 := by decide +kernel
theorem prefix_3840 : runH ctr 3840 startH = some z3840 := by
  rw [show (3840 : Nat) = 3584+256 by decide, runH_add, prefix_3584]
  exact run_3584_3840
def z4096 : H := ⟨⟨1,0x4548202,0x7e3ee78⟩,(2)⟩
theorem run_3840_4096 : runH ctr 256 z3840 = some z4096 := by decide +kernel
theorem prefix_4096 : runH ctr 4096 startH = some z4096 := by
  rw [show (4096 : Nat) = 3840+256 by decide, runH_add, prefix_3840]
  exact run_3840_4096
def z4352 : H := ⟨⟨1,0x454821263840308,0x3⟩,(34)⟩
theorem run_4096_4352 : runH ctr 256 z4096 = some z4352 := by decide +kernel
theorem prefix_4352 : runH ctr 4352 startH = some z4352 := by
  rw [show (4352 : Nat) = 4096+256 by decide, runH_add, prefix_4096]
  exact run_4096_4352
def z4608 : H := ⟨⟨0,0x115208498e1049c9c8,0x0⟩,(44)⟩
theorem run_4352_4608 : runH ctr 256 z4352 = some z4608 := by decide +kernel
theorem prefix_4608 : runH ctr 4608 startH = some z4608 := by
  rw [show (4608 : Nat) = 4352+256 by decide, runH_add, prefix_4352]
  exact run_4352_4608
def z4864 : H := ⟨⟨1,0x45482126384c,0x7e1f8e⟩,(22)⟩
theorem run_4608_4864 : runH ctr 256 z4608 = some z4864 := by decide +kernel
theorem prefix_4864 : runH ctr 4864 startH = some z4864 := by
  rw [show (4864 : Nat) = 4608+256 by decide, runH_add, prefix_4608]
  exact run_4608_4864
def z5120 : H := ⟨⟨1,0x454821263b27008193,0x0⟩,(46)⟩
theorem run_4864_5120 : runH ctr 256 z4864 = some z5120 := by decide +kernel
theorem prefix_5120 : runH ctr 5120 startH = some z5120 := by
  rw [show (5120 : Nat) = 4864+256 by decide, runH_add, prefix_4864]
  exact run_4864_5120
def z5376 : H := ⟨⟨1,0x115208498ec9c101,0x1cf0⟩,(36)⟩
theorem run_5120_5376 : runH ctr 256 z5120 = some z5376 := by decide +kernel
theorem prefix_5376 : runH ctr 5376 startH = some z5376 := by
  rw [show (5376 : Nat) = 5120+256 by decide, runH_add, prefix_5120]
  exact run_5120_5376
def z5632 : H := ⟨⟨2,0x115208498ec9c145624,0xf⟩,(48)⟩
theorem run_5376_5632 : runH ctr 256 z5376 = some z5632 := by decide +kernel
theorem prefix_5632 : runH ctr 5632 startH = some z5632 := by
  rw [show (5632 : Nat) = 5376+256 by decide, runH_add, prefix_5376]
  exact run_5376_5632
def z5888 : H := ⟨⟨3,0x454821270,0x1f87dff3f1⟩,(10)⟩
theorem run_5632_5888 : runH ctr 256 z5632 = some z5888 := by decide +kernel
theorem prefix_5888 : runH ctr 5888 startH = some z5888 := by
  rw [show (5888 : Nat) = 5632+256 by decide, runH_add, prefix_5632]
  exact run_5632_5888
def z6144 : H := ⟨⟨3,0x454828ac5717152065,0x1⟩,(46)⟩
theorem run_5888_6144 : runH ctr 256 z5888 = some z6144 := by decide +kernel
theorem prefix_6144 : runH ctr 6144 startH = some z6144 := by
  rw [show (6144 : Nat) = 5888+256 by decide, runH_add, prefix_5888]
  exact run_5888_6144
def z6400 : H := ⟨⟨0,0x454828ac57179,0x1cfbf70⟩,(26)⟩
theorem run_6144_6400 : runH ctr 256 z6144 = some z6400 := by decide +kernel
theorem prefix_6400 : runH ctr 6400 startH = some z6400 := by
  rw [show (6400 : Nat) = 6144+256 by decide, runH_add, prefix_6144]
  exact run_6144_6400
def z6656 : H := ⟨⟨1,0x11520a2b15c5e4d1588,0x7⟩,(48)⟩
theorem run_6400_6656 : runH ctr 256 z6400 = some z6656 := by decide +kernel
theorem prefix_6656 : runH ctr 6656 startH = some z6656 := by
  rw [show (6656 : Nat) = 6400+256 by decide, runH_add, prefix_6400]
  exact run_6400_6656
def z6912 : H := ⟨⟨1,0x454828ac5793,0x7e1f87e⟩,(22)⟩
theorem run_6656_6912 : runH ctr 256 z6656 = some z6912 := by decide +kernel
theorem prefix_6912 : runH ctr 6912 startH = some z6912 := by
  rw [show (6912 : Nat) = 6656+256 by decide, runH_add, prefix_6656]
  exact run_6656_6912
def z7168 : H := ⟨⟨4,0x64c5,0x7e1f87e7e1f8f02⟩,(-10)⟩
theorem run_6912_7168 : runH ctr 256 z6912 = some z7168 := by decide +kernel
theorem prefix_7168 : runH ctr 7168 startH = some z7168 := by
  rw [show (7168 : Nat) = 6912+256 by decide, runH_add, prefix_6912]
  exact run_6912_7168
def z7424 : H := ⟨⟨2,0xa2b2,0x1f87e1f9f87e3c00⟩,(-12)⟩
theorem run_7168_7424 : runH ctr 256 z7168 = some z7424 := by decide +kernel
theorem prefix_7424 : runH ctr 7424 startH = some z7424 := by
  rw [show (7424 : Nat) = 7168+256 by decide, runH_add, prefix_7168]
  exact run_7168_7424
def z7680 : H := ⟨⟨2,0x8a9008132,0x7e1f87e7e1f8⟩,(2)⟩
theorem run_7424_7680 : runH ctr 256 z7424 = some z7680 := by decide +kernel
theorem prefix_7680 : runH ctr 7680 startH = some z7680 := by
  rw [show (7680 : Nat) = 7424+256 by decide, runH_add, prefix_7424]
  exact run_7424_7680
def z7936 : H := ⟨⟨3,0x8a90088bc9d,0x7e1f8fcfcf⟩,(10)⟩
theorem run_7680_7936 : runH ctr 256 z7680 = some z7936 := by decide +kernel
theorem prefix_7936 : runH ctr 7936 startH = some z7936 := by
  rw [show (7936 : Nat) = 7680+256 by decide, runH_add, prefix_7680]
  exact run_7680_7936
def z8192 : H := ⟨⟨1,0x22a4030171792,0x1f87e7e7e⟩,(16)⟩
theorem run_7936_8192 : runH ctr 256 z7936 = some z8192 := by decide +kernel
theorem prefix_8192 : runH ctr 8192 startH = some z8192 := by
  rw [show (8192 : Nat) = 7936+256 by decide, runH_add, prefix_7936]
  exact run_7936_8192
def z8448 : H := ⟨⟨1,0x8a900d158ae2e2e,0x7e3f07⟩,(26)⟩
theorem run_8192_8448 : runH ctr 256 z8192 = some z8448 := by decide +kernel
theorem prefix_8448 : runH ctr 8448 startH = some z8448 := by
  rw [show (8448 : Nat) = 8192+256 by decide, runH_add, prefix_8192]
  exact run_8192_8448
def z8704 : H := ⟨⟨1,0x22a403,0x1f8fcfcfcfc3f1f8⟩,(-12)⟩
theorem run_8448_8704 : runH ctr 256 z8448 = some z8704 := by decide +kernel
theorem prefix_8704 : runH ctr 8704 startH = some z8704 := by
  rw [show (8704 : Nat) = 8448+256 by decide, runH_add, prefix_8448]
  exact run_8448_8704
def z8960 : H := ⟨⟨0,0x22a48a,0x1f8fcfcfcfc7e1f9⟩,(-12)⟩
theorem run_8704_8960 : runH ctr 256 z8704 = some z8960 := by decide +kernel
theorem prefix_8960 : runH ctr 8960 startH = some z8960 := by
  rw [show (8960 : Nat) = 8704+256 by decide, runH_add, prefix_8704]
  exact run_8704_8960
def z9216 : H := ⟨⟨3,0xc9c9c006,0x7e3f3f3f3f3f3⟩,(-2)⟩
theorem run_8960_9216 : runH ctr 256 z8960 = some z9216 := by decide +kernel
theorem prefix_9216 : runH ctr 9216 startH = some z9216 := by
  rw [show (9216 : Nat) = 8960+256 by decide, runH_add, prefix_8960]
  exact run_8960_9216
def z9472 : H := ⟨⟨3,0x32727008115e5,0x1f9f9f9f9⟩,(16)⟩
theorem run_9216_9472 : runH ctr 256 z9216 = some z9472 := by decide +kernel
theorem prefix_9472 : runH ctr 9472 startH = some z9472 := by
  rw [show (9472 : Nat) = 9216+256 by decide, runH_add, prefix_9216]
  exact run_9216_9472
def z9728 : H := ⟨⟨2,0xc9c9c033,0x7e7e7e7e7dcfd⟩,(-2)⟩
theorem run_9472_9728 : runH ctr 256 z9472 = some z9728 := by decide +kernel
theorem prefix_9728 : runH ctr 9728 startH = some z9728 := by
  rw [show (9728 : Nat) = 9472+256 by decide, runH_add, prefix_9472]
  exact run_9472_9728
def z9984 : H := ⟨⟨4,0xc9c9c10931c062bc9,0xfcfe⟩,(34)⟩
theorem run_9728_9984 : runH ctr 256 z9728 = some z9984 := by decide +kernel
theorem prefix_9984 : runH ctr 9984 startH = some z9984 := by
  rw [show (9984 : Nat) = 9728+256 by decide, runH_add, prefix_9728]
  exact run_9728_9984
def z10240 : H := ⟨⟨2,0x327270424c764e1,0x3f3f3f3⟩,(24)⟩
theorem run_9984_10240 : runH ctr 256 z9984 = some z10240 := by decide +kernel
theorem prefix_10240 : runH ctr 10240 startH = some z10240 := by
  rw [show (10240 : Nat) = 9984+256 by decide, runH_add, prefix_9984]
  exact run_9984_10240
def z10496 : H := ⟨⟨1,0xc9c9c10931d938849,0x1f9f8⟩,(34)⟩
theorem run_10240_10496 : runH ctr 256 z10240 = some z10496 := by decide +kernel
theorem prefix_10496 : runH ctr 10496 startH = some z10496 := by
  rw [show (10496 : Nat) = 10240+256 by decide, runH_add, prefix_10240]
  exact run_10240_10496
def z10752 : H := ⟨⟨0,0xc9c9c14562a,0x1f9f73efc7e⟩,(10)⟩
theorem run_10496_10752 : runH ctr 256 z10496 = some z10752 := by decide +kernel
theorem prefix_10752 : runH ctr 10752 startH = some z10752 := by
  rw [show (10752 : Nat) = 10496+256 by decide, runH_add, prefix_10496]
  exact run_10496_10752
def z11008 : H := ⟨⟨3,0xd,0x1f9f73efcfc3f1f7fcfcf⟩,(-30)⟩
theorem run_10752_11008 : runH ctr 256 z10752 = some z11008 := by decide +kernel
theorem prefix_11008 : runH ctr 11008 startH = some z11008 := by
  rw [show (11008 : Nat) = 10752+256 by decide, runH_add, prefix_10752]
  exact run_10752_11008
def z11264 : H := ⟨⟨3,0x101717152003317931c2457,0x1⟩,(52)⟩
theorem run_11008_11264 : runH ctr 256 z11008 = some z11264 := by decide +kernel
theorem prefix_11264 : runH ctr 11264 startH = some z11264 := by
  rw [show (11264 : Nat) = 11008+256 by decide, runH_add, prefix_11008]
  exact run_11008_11264
def z11520 : H := ⟨⟨5,0x101717152003317931d93d,0xfd⟩,(48)⟩
theorem run_11264_11520 : runH ctr 256 z11264 = some z11520 := by decide +kernel
theorem prefix_11520 : runH ctr 11520 startH = some z11520 := by
  rw [show (11520 : Nat) = 11264+256 by decide, runH_add, prefix_11264]
  exact run_11264_11520
def z11776 : H := ⟨⟨2,0x405c5c54800cc6,0x39f81f9f9f8⟩,(18)⟩
theorem run_11520_11776 : runH ctr 256 z11520 = some z11776 := by decide +kernel
theorem prefix_11776 : runH ctr 11776 startH = some z11776 := by
  rw [show (11776 : Nat) = 11520+256 by decide, runH_add, prefix_11520]
  exact run_11520_11776
def z12032 : H := ⟨⟨1,0x10171715201022bc,0xe7e0fcfce⟩,(24)⟩
theorem run_11776_12032 : runH ctr 256 z11776 = some z12032 := by decide +kernel
theorem prefix_12032 : runH ctr 12032 startH = some z12032 := by
  rw [show (12032 : Nat) = 11776+256 by decide, runH_add, prefix_11776]
  exact run_11776_12032
def z12288 : H := ⟨⟨1,0x405c5c548064,0x39f83f3f3ee7c⟩,(10)⟩
theorem run_12032_12288 : runH ctr 256 z12032 = some z12288 := by decide +kernel
theorem prefix_12288 : runH ctr 12288 startH = some z12288 := by
  rw [show (12288 : Nat) = 12032+256 by decide, runH_add, prefix_12032]
  exact run_12032_12288
def z12544 : H := ⟨⟨3,0x10171715208498e123,0xe7e1f81⟩,(32)⟩
theorem run_12288_12544 : runH ctr 256 z12288 = some z12544 := by decide +kernel
theorem prefix_12544 : runH ctr 12544 startH = some z12544 := by
  rw [show (12544 : Nat) = 12288+256 by decide, runH_add, prefix_12288]
  exact run_12288_12544
def z12800 : H := ⟨⟨3,0x10171715208498ec9c40,0xe7e03⟩,(40)⟩
theorem run_12544_12800 : runH ctr 256 z12544 = some z12800 := by decide +kernel
theorem prefix_12800 : runH ctr 12800 startH = some z12800 := by
  rw [show (12800 : Nat) = 12544+256 by decide, runH_add, prefix_12544]
  exact run_12544_12800
def z13037 : H := ⟨⟨1,0x202e2e2a410931d938a,0x7e7e707⟩,(37)⟩
theorem run_12800_13037 : runH ctr 237 z12800 = some z13037 := by decide +kernel
theorem prefix_13037 : runH ctr 13037 startH = some z13037 := by
  rw [show (13037 : Nat) = 12800+237 by decide, runH_add, prefix_12800]
  exact run_12800_13037
def z13293 : H := ⟨⟨3,0x80b8b8a905158b,0x1f9f9cfbf3f1⟩,(19)⟩
theorem win_13037_13293 : windowH ctr false 67 256 z13037 = some z13293 := by decide +kernel
theorem period_256 : windowH ctr false 67 256 z13037 = some z13293 := win_13037_13293
def z13549 : H := ⟨⟨5,0x80b8bc9d,0x1f9f9cfbf3f0fc7801⟩,(-5)⟩
theorem win_13293_13549 : windowH ctr false 67 256 z13293 = some z13549 := by decide +kernel
theorem period_512 : windowH ctr false 67 512 z13037 = some z13549 := by
  rw [show (512 : Nat) = 256+256 by decide, window_add, period_256]
  exact win_13293_13549
def z13805 : H := ⟨⟨1,0xa2b15c7,0x1f9f9cfbf3f0fc781f8⟩,(-9)⟩
theorem win_13549_13805 : windowH ctr false 67 256 z13549 = some z13805 := by decide +kernel
theorem period_768 : windowH ctr false 67 768 z13037 = some z13805 := by
  rw [show (768 : Nat) = 512+256 by decide, window_add, period_512]
  exact win_13549_13805
def z14061 : H := ⟨⟨4,0x8a9001,0x7e7e73efcfc3f1e07e7e1⟩,(-19)⟩
theorem win_13805_14061 : windowH ctr false 67 256 z13805 = some z14061 := by decide +kernel
theorem period_1024 : windowH ctr false 67 1024 z13037 = some z14061 := by
  rw [show (1024 : Nat) = 768+256 by decide, window_add, period_768]
  exact win_13805_14061
def z14317 : H := ⟨⟨3,0x22a40204,0x1f9f9cfbf3f0fc787e03⟩,(-13)⟩
theorem win_14061_14317 : windowH ctr false 67 256 z14061 = some z14317 := by decide +kernel
theorem period_1280 : windowH ctr false 67 1280 z13037 = some z14317 := by
  rw [show (1280 : Nat) = 1024+256 by decide, window_add, period_1024]
  exact win_14061_14317
def z14573 : H := ⟨⟨4,0x8a90405,0x7e7e73efcfc3f1e1f73e⟩,(-15)⟩
theorem win_14317_14573 : windowH ctr false 67 256 z14317 = some z14573 := by decide +kernel
theorem period_1536 : windowH ctr false 67 1536 z13037 = some z14573 := by
  rw [show (1536 : Nat) = 1280+256 by decide, window_add, period_1280]
  exact win_14317_14573
def z14829 : H := ⟨⟨1,0x8a90424c708849,0x7e7e73efcfc3c⟩,(13)⟩
theorem win_14573_14829 : windowH ctr false 67 256 z14573 = some z14829 := by decide +kernel
theorem period_1792 : windowH ctr false 67 1792 z13037 = some z14829 := by
  rw [show (1792 : Nat) = 1536+256 by decide, window_add, period_1536]
  exact win_14573_14829
def z15085 : H := ⟨⟨1,0x8a90424c7424c7,0x7e7e73efcfc7e⟩,(13)⟩
theorem win_14829_15085 : windowH ctr false 67 256 z14829 = some z15085 := by decide +kernel
theorem period_2048 : windowH ctr false 67 2048 z13037 = some z15085 := by
  rw [show (2048 : Nat) = 1792+256 by decide, window_add, period_1792]
  exact win_14829_15085
def z15341 : H := ⟨⟨1,0x8a90424,0x7e7e73efcfc78fc7e1f8⟩,(-15)⟩
theorem win_15085_15341 : windowH ctr false 67 256 z15085 = some z15341 := by decide +kernel
theorem period_2304 : windowH ctr false 67 2304 z13037 = some z15341 := by
  rw [show (2304 : Nat) = 2048+256 by decide, window_add, period_2048]
  exact win_15085_15341
def z15597 : H := ⟨⟨0,0xc99,0x7e7e73efcfc78fc7e0fc7dff⟩,(-31)⟩
theorem win_15341_15597 : windowH ctr false 67 256 z15341 = some z15597 := by decide +kernel
theorem period_2560 : windowH ctr false 67 2560 z13037 = some z15597 := by
  rw [show (2560 : Nat) = 2304+256 by decide, window_add, period_2304]
  exact win_15341_15597
def z15853 : H := ⟨⟨0,0x5159,0x7e7e73efcfc78fc7e0fc781f⟩,(-31)⟩
theorem win_15597_15853 : windowH ctr false 67 256 z15597 = some z15853 := by decide +kernel
theorem period_2816 : windowH ctr false 67 2816 z13037 = some z15853 := by
  rw [show (2816 : Nat) = 2560+256 by decide, window_add, period_2560]
  exact win_15597_15853
def z16109 : H := ⟨⟨2,0x454800,0x1f9f9cfbf3f1e3f1f83f1e1d⟩,(-29)⟩
theorem win_15853_16109 : windowH ctr false 67 256 z15853 = some z16109 := by decide +kernel
theorem period_3072 : windowH ctr false 67 3072 z13037 = some z16109 := by
  rw [show (3072 : Nat) = 2816+256 by decide, window_add, period_2816]
  exact win_15853_16109
def z16365 : H := ⟨⟨2,0x4548061,0x1f9f9cfbf3f1e3f1f9f9f9f⟩,(-25)⟩
theorem win_16109_16365 : windowH ctr false 67 256 z16109 = some z16365 := by decide +kernel
theorem period_3328 : windowH ctr false 67 3328 z13037 = some z16365 := by
  rw [show (3328 : Nat) = 3072+256 by decide, window_add, period_3072]
  exact win_16109_16365
def z16621 : H := ⟨⟨1,0x115201a2a,0x7e7e73efcfc78fcfcfcff⟩,(-19)⟩
theorem win_16365_16621 : windowH ctr false 67 256 z16365 = some z16621 := by decide +kernel
theorem period_3584 : windowH ctr false 67 3584 z13037 = some z16621 := by
  rw [show (3584 : Nat) = 3328+256 by decide, window_add, period_3328]
  exact win_16365_16621
def z16877 : H := ⟨⟨1,0x4548068b,0x1f9f9cfbf3f1e7e7e7e1f8⟩,(-21)⟩
theorem win_16621_16877 : windowH ctr false 67 256 z16621 = some z16877 := by decide +kernel
theorem period_3840 : windowH ctr false 67 3840 z13037 = some z16877 := by
  rw [show (3840 : Nat) = 3584+256 by decide, window_add, period_3584]
  exact win_16621_16877
def z17133 : H := ⟨⟨0,0x4549158a,0x1f9f9cfbf3f1e7e7e7e3f1⟩,(-21)⟩
theorem win_16877_17133 : windowH ctr false 67 256 z16877 = some z17133 := by decide +kernel
theorem period_4096 : windowH ctr false 67 4096 z13037 = some z17133 := by
  rw [show (4096 : Nat) = 3840+256 by decide, window_add, period_3840]
  exact win_16877_17133
def z17389 : H := ⟨⟨1,0x64e4e003317,0x1f9f9cfbf3f1e7e7e7e⟩,(-9)⟩
theorem win_17133_17389 : windowH ctr false 67 256 z17133 = some z17389 := by decide +kernel
theorem period_4352 : windowH ctr false 67 4352 z13037 = some z17389 := by
  rw [show (4352 : Nat) = 4096+256 by decide, window_add, period_4096]
  exact win_17133_17389
def z17645 : H := ⟨⟨2,0x64e4e01022b8bc,0x1f9f9cfbf3efcfcf⟩,(3)⟩
theorem win_17389_17645 : windowH ctr false 67 256 z17389 = some z17645 := by decide +kernel
theorem period_4608 : windowH ctr false 67 4608 z13037 = some z17645 := by
  rw [show (4608 : Nat) = 4352+256 by decide, window_add, period_4352]
  exact win_17389_17645
def z17901 : H := ⟨⟨0,0x19393804592,0x7e7e73efcfbf3f3f3ef⟩,(-11)⟩
theorem win_17645_17901 : windowH ctr false 67 256 z17645 = some z17901 := by decide +kernel
theorem period_4864 : windowH ctr false 67 4864 z13037 = some z17901 := by
  rw [show (4864 : Nat) = 4608+256 by decide, window_add, period_4608]
  exact win_17645_17901
def z18157 : H := ⟨⟨4,0x1939382126380c5717931e4c722b8b,0x2⟩,(65)⟩
theorem win_17901_18157 : windowH ctr false 67 256 z17901 = some z18157 := by decide +kernel
theorem period_5120 : windowH ctr false 67 5120 z13037 = some z18157 := by
  rw [show (5120 : Nat) = 4864+256 by decide, window_add, period_4864]
  exact win_17901_18157
def z18413 : H := ⟨⟨1,0x64e4e08498e0315c5e4c79398a,0x3f00⟩,(51)⟩
theorem win_18157_18413 : windowH ctr false 67 256 z18157 = some z18413 := by decide +kernel
theorem period_5376 : windowH ctr false 67 5376 z13037 = some z18413 := by
  rw [show (5376 : Nat) = 5120+256 by decide, window_add, period_5120]
  exact win_18157_18413
def z18669 : H := ⟨⟨2,0x64e4e08498e13,0x3f00fce7df9f9f87f⟩,(-1)⟩
theorem win_18413_18669 : windowH ctr false 67 256 z18413 = some z18669 := by decide +kernel
theorem period_5632 : windowH ctr false 67 5632 z13037 = some z18669 := by
  rw [show (5632 : Nat) = 5376+256 by decide, window_add, period_5376]
  exact win_18413_18669
def z18925 : H := ⟨⟨2,0x64e4e08498ec9c08ae2f263916,0x3f00⟩,(51)⟩
theorem win_18669_18925 : windowH ctr false 67 256 z18669 = some z18925 := by decide +kernel
theorem period_5888 : windowH ctr false 67 5888 z13037 = some z18925 := by
  rw [show (5888 : Nat) = 5632+256 by decide, window_add, period_5632]
  exact win_18669_18925
def z19181 : H := ⟨⟨1,0x19393821263b27022b8bc9c,0xfc001f8⟩,(37)⟩
theorem win_18925_19181 : windowH ctr false 67 256 z18925 = some z19181 := by decide +kernel
theorem period_6144 : windowH ctr false 67 6144 z13037 = some z19181 := by
  rw [show (6144 : Nat) = 5888+256 by decide, window_add, period_5888]
  exact win_18925_19181
def z19437 : H := ⟨⟨2,0x64e4e08498ec9c52,0x3f0007e73f3ee0⟩,(11)⟩
theorem win_19181_19437 : windowH ctr false 67 256 z19181 = some z19437 := by decide +kernel
theorem period_6400 : windowH ctr false 67 6400 z13037 = some z19437 := by
  rw [show (6400 : Nat) = 6144+256 by decide, window_add, period_6144]
  exact win_19181_19437
def z19693 : H := ⟨⟨1,0x19393828ac57,0xfc001f9cfcfb9f7e7e⟩,(-7)⟩
theorem win_19437_19693 : windowH ctr false 67 256 z19437 = some z19693 := by decide +kernel
theorem period_6656 : windowH ctr false 67 6656 z13037 = some z19693 := by
  rw [show (6656 : Nat) = 6400+256 by decide, window_add, period_6400]
  exact win_19437_19693
def z19949 : H := ⟨⟨1,0x202e2e2a0,0x3f0007e73f3ee7df9f87dc⟩,(-21)⟩
theorem win_19693_19949 : windowH ctr false 67 256 z19693 = some z19949 := by decide +kernel
theorem period_6912 : windowH ctr false 67 6912 z13037 = some z19949 := by
  rw [show (6912 : Nat) = 6656+256 by decide, window_add, period_6656]
  exact win_19693_19949
def z20205 : H := ⟨⟨5,0x202e2e2a400662f26385,0x3f0003f71f9⟩,(23)⟩
theorem win_19949_20205 : windowH ctr false 67 256 z19949 = some z20205 := by decide +kernel
theorem period_7168 : windowH ctr false 67 7168 z13037 = some z20205 := by
  rw [show (7168 : Nat) = 6912+256 by decide, window_add, period_6912]
  exact win_19949_20205
def z20461 : H := ⟨⟨1,0x202e2e2a400662f263b263345,0x3f0038⟩,(43)⟩
theorem win_20205_20461 : windowH ctr false 67 256 z20205 = some z20461 := by decide +kernel
theorem period_7424 : windowH ctr false 67 7424 z13037 = some z20461 := by
  rw [show (7424 : Nat) = 7168+256 by decide, window_add, period_7168]
  exact win_20205_20461
def z20717 : H := ⟨⟨4,0x80b8b8a900198bc98ec9c45,0xfc0fcfc⟩,(37)⟩
theorem win_20461_20717 : windowH ctr false 67 256 z20461 = some z20717 := by decide +kernel
theorem period_7680 : windowH ctr false 67 7680 z13037 = some z20717 := by
  rw [show (7680 : Nat) = 7424+256 by decide, window_add, period_7424]
  exact win_20461_20717
def z20973 : H := ⟨⟨3,0x80b8b8a900198bc98ec9e02e2f2,0xfc3⟩,(53)⟩
theorem win_20717_20973 : windowH ctr false 67 256 z20717 = some z20973 := by decide +kernel
theorem period_7936 : windowH ctr false 67 7936 z13037 = some z20973 := by
  rw [show (7936 : Nat) = 7680+256 by decide, window_add, period_7680]
  exact win_20717_20973
def z21229 : H := ⟨⟨4,0x80b8b8a900198bc98ec9e8ae,0xfc7e1e⟩,(41)⟩
theorem win_20973_21229 : windowH ctr false 67 256 z20973 = some z21229 := by decide +kernel
theorem period_8192 : windowH ctr false 67 8192 z13037 = some z21229 := by
  rw [show (8192 : Nat) = 7936+256 by decide, window_add, period_7936]
  exact win_20973_21229
def z21485 : H := ⟨⟨1,0x202e2e2a40204571716,0x3f1f87e3f03f⟩,(19)⟩
theorem win_21229_21485 : windowH ctr false 67 256 z21229 = some z21485 := by decide +kernel
theorem period_8448 : windowH ctr false 67 8448 z13037 = some z21485 := by
  rw [show (8448 : Nat) = 8192+256 by decide, window_add, period_8192]
  exact win_21229_21485
def z21741 : H := ⟨⟨1,0x202e2e2a402203,0x3f1f87e3f07e7e7e0⟩,(-1)⟩
theorem win_21485_21741 : windowH ctr false 67 256 z21485 = some z21741 := by decide +kernel
theorem period_8704 : windowH ctr false 67 8704 z13037 = some z21741 := by
  rw [show (8704 : Nat) = 8448+256 by decide, window_add, period_8448]
  exact win_21485_21741
def z21997 : H := ⟨⟨2,0x80b8b8a90424c7018ae2e,0xfc7e1f8fc⟩,(29)⟩
theorem win_21741_21997 : windowH ctr false 67 256 z21741 = some z21997 := by decide +kernel
theorem period_8960 : windowH ctr false 67 8960 z13037 = some z21997 := by
  rw [show (8960 : Nat) = 8704+256 by decide, window_add, period_8704]
  exact win_21741_21997
def z22253 : H := ⟨⟨4,0x202e2e2a410931d931,0x3f1f87e3f0fc1⟩,(15)⟩
theorem win_21997_22253 : windowH ctr false 67 256 z21997 = some z22253 := by decide +kernel
theorem period_9216 : windowH ctr false 67 9216 z13037 = some z22253 := by
  rw [show (9216 : Nat) = 8960+256 by decide, window_add, period_8960]
  exact win_21997_22253
def z22509 : H := ⟨⟨1,0x202e2e2a410931d938a2b392,0x3f1f87e⟩,(39)⟩
theorem win_22253_22509 : windowH ctr false 67 256 z22253 = some z22509 := by decide +kernel
theorem period_9472 : windowH ctr false 67 9472 z13037 = some z22509 := by
  rw [show (9472 : Nat) = 9216+256 by decide, window_add, period_9216]
  exact win_22253_22509
def z22563 : H := ⟨⟨1,0x202e2e2a410931d938a,0x3f1f87e7e707⟩,(19)⟩
theorem win_22509_22563 : windowH ctr false 67 54 z22509 = some z22563 := by decide +kernel
theorem period_9526 : windowH ctr false 67 9526 z13037 = some z22563 := by
  rw [show (9526 : Nat) = 9472+54 by decide, window_add, period_9472]
  exact win_22509_22563

theorem checked : cycleH ctr 13037 9526 false 67 = true := by
  simp only [cycleH, prefix_13037, period_9526]
  decide +kernel

theorem never (m : Machine) (hm : compatible ctr m) : NeverHalts m :=
  cycleH_sound ctr 13037 9526 false 67 (by decide) checked m hm

theorem cover (B : Nat) : Cover (WeightedBound B) ctr :=
  .leaf _ (fun m hm => weighted_never B m (never m hm))

#print axioms checked
#print axioms never
#print axioms cover
end BB6.Agent3E1RAB1LongCycle

