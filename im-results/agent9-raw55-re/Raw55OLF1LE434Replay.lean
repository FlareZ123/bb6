import Raw55OLF1LE434Word
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent9Raw55OLF1LE434
open BB6Coverage BB6Coverage.Agent31Pump

theorem e0 : run0 table 20 (B 1 (W [])) = some (B 8 (W [])) :=
  pureSmall1

theorem e1 : run0 table 38 (B 8 (W [])) = some (B 4 (W [(2, 3)])) :=
  pure2W 1

theorem e2 : run0 table 31 (B 4 (W [(2, 3)])) = some (B 16 (W [])) :=
  pairEvenW 1 1 3 []

theorem e3 : run0 table 70 (B 16 (W [])) = some (B 4 (W [(5, 4)])) :=
  pure1W 4

theorem e4 : run0 table 86 (B 4 (W [(5, 4)])) = some (B 22 (W [(1, 4)])) :=
  pairOddW 1 2 4 []

theorem e5 : run0 table 106 (B 22 (W [(1, 4)])) = some (B 4 (W [(7, 10)])) :=
  secondary1W 6 1

theorem e6 : run0 table 165 (B 4 (W [(7, 10)])) = some (B 31 (W [(1, 10)])) :=
  pairOddW 1 3 10 []

theorem e7 : run0 table 152 (B 31 (W [(1, 10)])) = some (B 4 (W [(10, 16)])) :=
  secondary1W 9 3

theorem e8 : run0 table 395 (B 4 (W [(10, 16)])) = some (B 65 (W [])) :=
  pairEvenW 1 5 16 []

theorem e9 : run0 table 228 (B 65 (W [])) = some (B 4 (W [(21, 3)])) :=
  pure2W 20

theorem e10 : run0 table 1390 (B 4 (W [(21, 3)])) = some (B 94 (W [(1, 3)])) :=
  pairOddW 1 10 3 []

theorem e11 : run0 table 281 (B 94 (W [(1, 3)])) = some (B 98 (W [(1, 3)])) :=
  secondary0W 31 0

theorem e12 : run0 table 338 (B 98 (W [(1, 3)])) = some (B 4 (W [(32, 8)])) :=
  oneOnlyW 31 3 []

theorem e13 : run0 table 3376 (B 4 (W [(32, 8)])) = some (B 156 (W [])) :=
  pairEvenW 1 16 8 []

theorem e14 : run0 table 431 (B 156 (W [])) = some (B 161 (W [])) :=
  pure0W 52

theorem e15 : run0 table 548 (B 161 (W [])) = some (B 4 (W [(53, 3)])) :=
  pure2W 52

theorem e16 : run0 table 8606 (B 4 (W [(53, 3)])) = some (B 238 (W [(1, 3)])) :=
  pairOddW 1 26 3 []

theorem e17 : run0 table 665 (B 238 (W [(1, 3)])) = some (B 242 (W [(1, 3)])) :=
  secondary0W 79 0

theorem e18 : run0 table 818 (B 242 (W [(1, 3)])) = some (B 4 (W [(80, 8)])) :=
  oneOnlyW 79 3 []

theorem e19 : run0 table 19960 (B 4 (W [(80, 8)])) = some (B 372 (W [])) :=
  pairEvenW 1 40 8 []

theorem e20 : run0 table 1007 (B 372 (W [])) = some (B 377 (W [])) :=
  pure0W 124

theorem e21 : run0 table 1268 (B 377 (W [])) = some (B 4 (W [(125, 3)])) :=
  pure2W 124

theorem e22 : run0 table 47306 (B 4 (W [(125, 3)])) = some (B 562 (W [(1, 3)])) :=
  pairOddW 1 62 3 []

theorem e23 : run0 table 1529 (B 562 (W [(1, 3)])) = some (B 566 (W [(1, 3)])) :=
  secondary0W 187 0

theorem e24 : run0 table 1898 (B 566 (W [(1, 3)])) = some (B 4 (W [(188, 8)])) :=
  oneOnlyW 187 3 []

theorem e25 : run0 table 107818 (B 4 (W [(188, 8)])) = some (B 858 (W [])) :=
  pairEvenW 1 94 8 []

theorem e26 : run0 table 2303 (B 858 (W [])) = some (B 863 (W [])) :=
  pure0W 286

theorem e27 : run0 table 2888 (B 863 (W [])) = some (B 4 (W [(287, 3)])) :=
  pure2W 286

theorem e28 : run0 table 248105 (B 4 (W [(287, 3)])) = some (B 1291 (W [(1, 3)])) :=
  pairOddW 1 143 3 []

theorem e29 : run0 table 3473 (B 1291 (W [(1, 3)])) = some (B 1295 (W [(1, 3)])) :=
  secondary0W 430 0

theorem e30 : run0 table 4328 (B 1295 (W [(1, 3)])) = some (B 4 (W [(431, 8)])) :=
  oneOnlyW 430 3 []

theorem e31 : run0 table 558785 (B 4 (W [(431, 8)])) = some (B 1939 (W [(1, 8)])) :=
  pairOddW 1 215 8 []

theorem e32 : run0 table 5223 (B 1939 (W [(1, 8)])) = some (B 1943 (W [(3, 4)])) :=
  secondary2W 646 2

theorem e33 : run0 table 6488 (B 1943 (W [(3, 4)])) = some (B 4 (W [(647, 5), (2, 4)])) :=
  oneMultipleW 646 1 4 []

theorem e34 : run0 table 1258085 (B 4 (W [(647, 5), (2, 4)])) = some (B 2911 (W [(1, 5), (2, 4)])) :=
  pairOddW 1 323 5 [(2,4)]

theorem e35 : run0 table 9744 (B 2911 (W [(1, 5), (2, 4)])) = some (B 4 (W [(970, 19)])) :=
  specialW 969

theorem e36 : run0 table 2831915 (B 4 (W [(970, 19)])) = some (B 4388 (W [])) :=
  pairEvenW 1 485 19 []

theorem e37 : run0 table 14638 (B 4388 (W [])) = some (B 4 (W [(1462, 3)])) :=
  pure2W 1461

theorem e38 : run0 table 6426221 (B 4 (W [(1462, 3)])) = some (B 6586 (W [])) :=
  pairEvenW 1 731 3 []

theorem e39 : run0 table 21970 (B 6586 (W [])) = some (B 4 (W [(2195, 4)])) :=
  pure1W 2194

theorem e40 : run0 table 14461751 (B 4 (W [(2195, 4)])) = some (B 9877 (W [(1, 4)])) :=
  pairOddW 1 1097 4 []

theorem e41 : run0 table 32956 (B 9877 (W [(1, 4)])) = some (B 4 (W [(3292, 10)])) :=
  secondary1W 3291 1

theorem e42 : run0 table 32543066 (B 4 (W [(3292, 10)])) = some (B 14828 (W [])) :=
  pairEvenW 1 1646 10 []

theorem e43 : run0 table 49438 (B 14828 (W [])) = some (B 4 (W [(4942, 3)])) :=
  pure2W 4941

theorem e44 : run0 table 73317041 (B 4 (W [(4942, 3)])) = some (B 22246 (W [])) :=
  pairEvenW 1 2471 3 []

theorem e45 : run0 table 74170 (B 22246 (W [])) = some (B 4 (W [(7415, 4)])) :=
  pure1W 7414

theorem e46 : run0 table 164972621 (B 4 (W [(7415, 4)])) = some (B 33367 (W [(1, 4)])) :=
  pairOddW 1 3707 4 []

theorem e47 : run0 table 111256 (B 33367 (W [(1, 4)])) = some (B 4 (W [(11122, 10)])) :=
  secondary1W 11121 1

theorem e48 : run0 table 371202311 (B 4 (W [(11122, 10)])) = some (B 50063 (W [])) :=
  pairEvenW 1 5561 10 []

theorem e49 : run0 table 166888 (B 50063 (W [])) = some (B 4 (W [(16687, 3)])) :=
  pure2W 16686

theorem e50 : run0 table 835426305 (B 4 (W [(16687, 3)])) = some (B 75091 (W [(1, 3)])) :=
  pairOddW 1 8343 3 []

theorem e51 : run0 table 200273 (B 75091 (W [(1, 3)])) = some (B 75095 (W [(1, 3)])) :=
  secondary0W 25030 0

theorem e52 : run0 table 250328 (B 75095 (W [(1, 3)])) = some (B 4 (W [(25031, 8)])) :=
  oneOnlyW 25030 3 []

theorem e53 : run0 table 1879740485 (B 4 (W [(25031, 8)])) = some (B 112639 (W [(1, 8)])) :=
  pairOddW 1 12515 8 []

theorem e54 : run0 table 300423 (B 112639 (W [(1, 8)])) = some (B 112643 (W [(3, 4)])) :=
  secondary2W 37546 2

theorem e55 : run0 table 375488 (B 112643 (W [(3, 4)])) = some (B 4 (W [(37547, 5), (2, 4)])) :=
  oneMultipleW 37546 1 4 []

theorem e56 : run0 table 4229463035 (B 4 (W [(37547, 5), (2, 4)])) = some (B 168961 (W [(1, 5), (2, 4)])) :=
  pairOddW 1 18773 5 [(2,4)]

theorem e57 : run0 table 563244 (B 168961 (W [(1, 5), (2, 4)])) = some (B 4 (W [(56320, 19)])) :=
  specialW 56319

theorem e58 : run0 table 9516362240 (B 4 (W [(56320, 19)])) = some (B 253463 (W [])) :=
  pairEvenW 1 28160 19 []

theorem e59 : run0 table 844888 (B 253463 (W [])) = some (B 4 (W [(84487, 3)])) :=
  pure2W 84486

theorem e60 : run0 table 21414455205 (B 4 (W [(84487, 3)])) = some (B 380191 (W [(1, 3)])) :=
  pairOddW 1 42243 3 []

theorem e61 : run0 table 1013873 (B 380191 (W [(1, 3)])) = some (B 380195 (W [(1, 3)])) :=
  secondary0W 126730 0

theorem e62 : run0 table 1267328 (B 380195 (W [(1, 3)])) = some (B 4 (W [(126731, 8)])) :=
  oneOnlyW 126730 3 []

theorem e63 : run0 table 48182682635 (B 4 (W [(126731, 8)])) = some (B 570289 (W [(1, 8)])) :=
  pairOddW 1 63365 8 []

theorem e64 : run0 table 1520823 (B 570289 (W [(1, 8)])) = some (B 570293 (W [(3, 4)])) :=
  secondary2W 190096 2

theorem e65 : run0 table 1900988 (B 570293 (W [(3, 4)])) = some (B 4 (W [(190097, 5), (2, 4)])) :=
  oneMultipleW 190096 1 4 []

theorem e66 : run0 table 108411273560 (B 4 (W [(190097, 5), (2, 4)])) = some (B 855436 (W [(1, 5), (2, 4)])) :=
  pairOddW 1 95048 5 [(2,4)]

theorem e67 : run0 table 2851494 (B 855436 (W [(1, 5), (2, 4)])) = some (B 4 (W [(285145, 19)])) :=
  specialW 285144

theorem e68 : run0 table 243924011076 (B 4 (W [(285145, 19)])) = some (B 1283152 (W [(1, 19)])) :=
  pairOddW 1 142572 19 []

theorem e69 : run0 table 4277246 (B 1283152 (W [(1, 19)])) = some (B 4 (W [(427717, 25)])) :=
  secondary1W 427716 6

theorem e70 : run0 table 548826993270 (B 4 (W [(427717, 25)])) = some (B 1924726 (W [(1, 25)])) :=
  pairOddW 1 213858 25 []

theorem e71 : run0 table 6415842 (B 1924726 (W [(1, 25)])) = some (B 4 (W [(641575, 31)])) :=
  secondary1W 641574 8

theorem e72 : run0 table 1234857687381 (B 4 (W [(641575, 31)])) = some (B 2887087 (W [(1, 31)])) :=
  pairOddW 1 320787 31 []

theorem e73 : run0 table 9623728 (B 2887087 (W [(1, 31)])) = some (B 4 (W [(962362, 37)])) :=
  secondary1W 962361 10

theorem e74 : run0 table 2778430999571 (B 4 (W [(962362, 37)])) = some (B 4330670 (W [])) :=
  pairEvenW 1 481181 37 []

theorem e75 : run0 table 14435578 (B 4330670 (W [])) = some (B 4 (W [(1443556, 3)])) :=
  pure2W 1443555

theorem e76 : run0 table 6251575489190 (B 4 (W [(1443556, 3)])) = some (B 6496009 (W [])) :=
  pairEvenW 1 721778 3 []

theorem e77 : run0 table 21653380 (B 6496009 (W [])) = some (B 4 (W [(2165336, 4)])) :=
  pure1W 2165335

theorem e78 : run0 table 14066060549380 (B 4 (W [(2165336, 4)])) = some (B 9744020 (W [])) :=
  pairEvenW 1 1082668 4 []

theorem e79 : run0 table 32480078 (B 9744020 (W [])) = some (B 4 (W [(3248006, 3)])) :=
  pure2W 3248005

theorem e80 : run0 table 31648659784165 (B 4 (W [(3248006, 3)])) = some (B 14616034 (W [])) :=
  pairEvenW 1 1624003 3 []

theorem e81 : run0 table 48720130 (B 14616034 (W [])) = some (B 4 (W [(4872011, 4)])) :=
  pure1W 4872010

theorem e82 : run0 table 71209490604395 (B 4 (W [(4872011, 4)])) = some (B 21924049 (W [(1, 4)])) :=
  pairOddW 1 2436005 4 []

theorem e83 : run0 table 73080196 (B 21924049 (W [(1, 4)])) = some (B 4 (W [(7308016, 10)])) :=
  secondary1W 7308015 1

theorem e84 : run0 table 160221362994920 (B 4 (W [(7308016, 10)])) = some (B 32886086 (W [])) :=
  pairEvenW 1 3654008 10 []

theorem e85 : run0 table 109620298 (B 32886086 (W [])) = some (B 4 (W [(10962028, 3)])) :=
  pure2W 10962027

theorem e86 : run0 table 360498277757618 (B 4 (W [(10962028, 3)])) = some (B 49329133 (W [])) :=
  pairEvenW 1 5481014 3 []

theorem e87 : run0 table 164430460 (B 49329133 (W [])) = some (B 4 (W [(16443044, 4)])) :=
  pure1W 16443043

theorem e88 : run0 table 811121244166726 (B 4 (W [(16443044, 4)])) = some (B 73993706 (W [])) :=
  pairEvenW 1 8221522 4 []

theorem e89 : run0 table 246645698 (B 73993706 (W [])) = some (B 4 (W [(24664568, 3)])) :=
  pure2W 24664567

theorem e90 : run0 table 1825022978193268 (B 4 (W [(24664568, 3)])) = some (B 110990563 (W [])) :=
  pairEvenW 1 12332284 3 []

theorem e91 : run0 table 369968560 (B 110990563 (W [])) = some (B 4 (W [(36996854, 4)])) :=
  pure1W 36996853

theorem e92 : run0 table 4106301969162061 (B 4 (W [(36996854, 4)])) = some (B 166485851 (W [])) :=
  pairEvenW 1 18498427 4 []

theorem e93 : run0 table 554952848 (B 166485851 (W [])) = some (B 4 (W [(55495283, 3)])) :=
  pure2W 55495282

theorem e94 : run0 table 9239179499983751 (B 4 (W [(55495283, 3)])) = some (B 249728773 (W [(1, 3)])) :=
  pairOddW 1 27747641 3 []

theorem e95 : run0 table 665943425 (B 249728773 (W [(1, 3)])) = some (B 249728777 (W [(1, 3)])) :=
  secondary0W 83242924 0

theorem e96 : run0 table 832429268 (B 249728777 (W [(1, 3)])) = some (B 4 (W [(83242925, 8)])) :=
  oneOnlyW 83242924 3 []

theorem e97 : run0 table 20788153979017106 (B 4 (W [(83242925, 8)])) = some (B 374593162 (W [(1, 8)])) :=
  pairOddW 1 41621462 8 []

theorem e98 : run0 table 998915151 (B 374593162 (W [(1, 8)])) = some (B 374593166 (W [(3, 4)])) :=
  secondary2W 124864387 2

theorem e99 : run0 table 1248643898 (B 374593166 (W [(3, 4)])) = some (B 4 (W [(124864388, 5), (2, 4)])) :=
  oneMultipleW 124864387 1 4 []

theorem e100 : run0 table 46773347358055318 (B 4 (W [(124864388, 5), (2, 4)])) = some (B 561889755 (W [(2, 4)])) :=
  pairEvenW 1 62432194 5 [(2,4)]

theorem joinAt {n k t : Nat} {a b c : Z0}
    (ht : n+k=t) (h : run0 table n a=some b) (g : run0 table k b=some c) :
    run0 table t a=some c := ht ▸ join0 h g
theorem p0 : run0 table 21 ⟨0,[],[]⟩ = some (B 8 (W [])) :=
  joinAt (by decide : 1+20=21) entry e0
theorem p1 : run0 table 59 ⟨0,[],[]⟩ = some (B 4 (W [(2, 3)])) :=
  joinAt (by decide : 21+38=59) p0 e1
theorem p2 : run0 table 90 ⟨0,[],[]⟩ = some (B 16 (W [])) :=
  joinAt (by decide : 59+31=90) p1 e2
theorem p3 : run0 table 160 ⟨0,[],[]⟩ = some (B 4 (W [(5, 4)])) :=
  joinAt (by decide : 90+70=160) p2 e3
theorem p4 : run0 table 246 ⟨0,[],[]⟩ = some (B 22 (W [(1, 4)])) :=
  joinAt (by decide : 160+86=246) p3 e4
theorem p5 : run0 table 352 ⟨0,[],[]⟩ = some (B 4 (W [(7, 10)])) :=
  joinAt (by decide : 246+106=352) p4 e5
theorem p6 : run0 table 517 ⟨0,[],[]⟩ = some (B 31 (W [(1, 10)])) :=
  joinAt (by decide : 352+165=517) p5 e6
theorem p7 : run0 table 669 ⟨0,[],[]⟩ = some (B 4 (W [(10, 16)])) :=
  joinAt (by decide : 517+152=669) p6 e7
theorem p8 : run0 table 1064 ⟨0,[],[]⟩ = some (B 65 (W [])) :=
  joinAt (by decide : 669+395=1064) p7 e8
theorem p9 : run0 table 1292 ⟨0,[],[]⟩ = some (B 4 (W [(21, 3)])) :=
  joinAt (by decide : 1064+228=1292) p8 e9
theorem p10 : run0 table 2682 ⟨0,[],[]⟩ = some (B 94 (W [(1, 3)])) :=
  joinAt (by decide : 1292+1390=2682) p9 e10
theorem p11 : run0 table 2963 ⟨0,[],[]⟩ = some (B 98 (W [(1, 3)])) :=
  joinAt (by decide : 2682+281=2963) p10 e11
theorem p12 : run0 table 3301 ⟨0,[],[]⟩ = some (B 4 (W [(32, 8)])) :=
  joinAt (by decide : 2963+338=3301) p11 e12
theorem p13 : run0 table 6677 ⟨0,[],[]⟩ = some (B 156 (W [])) :=
  joinAt (by decide : 3301+3376=6677) p12 e13
theorem p14 : run0 table 7108 ⟨0,[],[]⟩ = some (B 161 (W [])) :=
  joinAt (by decide : 6677+431=7108) p13 e14
theorem p15 : run0 table 7656 ⟨0,[],[]⟩ = some (B 4 (W [(53, 3)])) :=
  joinAt (by decide : 7108+548=7656) p14 e15
theorem p16 : run0 table 16262 ⟨0,[],[]⟩ = some (B 238 (W [(1, 3)])) :=
  joinAt (by decide : 7656+8606=16262) p15 e16
theorem p17 : run0 table 16927 ⟨0,[],[]⟩ = some (B 242 (W [(1, 3)])) :=
  joinAt (by decide : 16262+665=16927) p16 e17
theorem p18 : run0 table 17745 ⟨0,[],[]⟩ = some (B 4 (W [(80, 8)])) :=
  joinAt (by decide : 16927+818=17745) p17 e18
theorem p19 : run0 table 37705 ⟨0,[],[]⟩ = some (B 372 (W [])) :=
  joinAt (by decide : 17745+19960=37705) p18 e19
theorem p20 : run0 table 38712 ⟨0,[],[]⟩ = some (B 377 (W [])) :=
  joinAt (by decide : 37705+1007=38712) p19 e20
theorem p21 : run0 table 39980 ⟨0,[],[]⟩ = some (B 4 (W [(125, 3)])) :=
  joinAt (by decide : 38712+1268=39980) p20 e21
theorem p22 : run0 table 87286 ⟨0,[],[]⟩ = some (B 562 (W [(1, 3)])) :=
  joinAt (by decide : 39980+47306=87286) p21 e22
theorem p23 : run0 table 88815 ⟨0,[],[]⟩ = some (B 566 (W [(1, 3)])) :=
  joinAt (by decide : 87286+1529=88815) p22 e23
theorem p24 : run0 table 90713 ⟨0,[],[]⟩ = some (B 4 (W [(188, 8)])) :=
  joinAt (by decide : 88815+1898=90713) p23 e24
theorem p25 : run0 table 198531 ⟨0,[],[]⟩ = some (B 858 (W [])) :=
  joinAt (by decide : 90713+107818=198531) p24 e25
theorem p26 : run0 table 200834 ⟨0,[],[]⟩ = some (B 863 (W [])) :=
  joinAt (by decide : 198531+2303=200834) p25 e26
theorem p27 : run0 table 203722 ⟨0,[],[]⟩ = some (B 4 (W [(287, 3)])) :=
  joinAt (by decide : 200834+2888=203722) p26 e27
theorem p28 : run0 table 451827 ⟨0,[],[]⟩ = some (B 1291 (W [(1, 3)])) :=
  joinAt (by decide : 203722+248105=451827) p27 e28
theorem p29 : run0 table 455300 ⟨0,[],[]⟩ = some (B 1295 (W [(1, 3)])) :=
  joinAt (by decide : 451827+3473=455300) p28 e29
theorem p30 : run0 table 459628 ⟨0,[],[]⟩ = some (B 4 (W [(431, 8)])) :=
  joinAt (by decide : 455300+4328=459628) p29 e30
theorem p31 : run0 table 1018413 ⟨0,[],[]⟩ = some (B 1939 (W [(1, 8)])) :=
  joinAt (by decide : 459628+558785=1018413) p30 e31
theorem p32 : run0 table 1023636 ⟨0,[],[]⟩ = some (B 1943 (W [(3, 4)])) :=
  joinAt (by decide : 1018413+5223=1023636) p31 e32
theorem p33 : run0 table 1030124 ⟨0,[],[]⟩ = some (B 4 (W [(647, 5), (2, 4)])) :=
  joinAt (by decide : 1023636+6488=1030124) p32 e33
theorem p34 : run0 table 2288209 ⟨0,[],[]⟩ = some (B 2911 (W [(1, 5), (2, 4)])) :=
  joinAt (by decide : 1030124+1258085=2288209) p33 e34
theorem p35 : run0 table 2297953 ⟨0,[],[]⟩ = some (B 4 (W [(970, 19)])) :=
  joinAt (by decide : 2288209+9744=2297953) p34 e35
theorem p36 : run0 table 5129868 ⟨0,[],[]⟩ = some (B 4388 (W [])) :=
  joinAt (by decide : 2297953+2831915=5129868) p35 e36
theorem p37 : run0 table 5144506 ⟨0,[],[]⟩ = some (B 4 (W [(1462, 3)])) :=
  joinAt (by decide : 5129868+14638=5144506) p36 e37
theorem p38 : run0 table 11570727 ⟨0,[],[]⟩ = some (B 6586 (W [])) :=
  joinAt (by decide : 5144506+6426221=11570727) p37 e38
theorem p39 : run0 table 11592697 ⟨0,[],[]⟩ = some (B 4 (W [(2195, 4)])) :=
  joinAt (by decide : 11570727+21970=11592697) p38 e39
theorem p40 : run0 table 26054448 ⟨0,[],[]⟩ = some (B 9877 (W [(1, 4)])) :=
  joinAt (by decide : 11592697+14461751=26054448) p39 e40
theorem p41 : run0 table 26087404 ⟨0,[],[]⟩ = some (B 4 (W [(3292, 10)])) :=
  joinAt (by decide : 26054448+32956=26087404) p40 e41
theorem p42 : run0 table 58630470 ⟨0,[],[]⟩ = some (B 14828 (W [])) :=
  joinAt (by decide : 26087404+32543066=58630470) p41 e42
theorem p43 : run0 table 58679908 ⟨0,[],[]⟩ = some (B 4 (W [(4942, 3)])) :=
  joinAt (by decide : 58630470+49438=58679908) p42 e43
theorem p44 : run0 table 131996949 ⟨0,[],[]⟩ = some (B 22246 (W [])) :=
  joinAt (by decide : 58679908+73317041=131996949) p43 e44
theorem p45 : run0 table 132071119 ⟨0,[],[]⟩ = some (B 4 (W [(7415, 4)])) :=
  joinAt (by decide : 131996949+74170=132071119) p44 e45
theorem p46 : run0 table 297043740 ⟨0,[],[]⟩ = some (B 33367 (W [(1, 4)])) :=
  joinAt (by decide : 132071119+164972621=297043740) p45 e46
theorem p47 : run0 table 297154996 ⟨0,[],[]⟩ = some (B 4 (W [(11122, 10)])) :=
  joinAt (by decide : 297043740+111256=297154996) p46 e47
theorem p48 : run0 table 668357307 ⟨0,[],[]⟩ = some (B 50063 (W [])) :=
  joinAt (by decide : 297154996+371202311=668357307) p47 e48
theorem p49 : run0 table 668524195 ⟨0,[],[]⟩ = some (B 4 (W [(16687, 3)])) :=
  joinAt (by decide : 668357307+166888=668524195) p48 e49
theorem p50 : run0 table 1503950500 ⟨0,[],[]⟩ = some (B 75091 (W [(1, 3)])) :=
  joinAt (by decide : 668524195+835426305=1503950500) p49 e50
theorem p51 : run0 table 1504150773 ⟨0,[],[]⟩ = some (B 75095 (W [(1, 3)])) :=
  joinAt (by decide : 1503950500+200273=1504150773) p50 e51
theorem p52 : run0 table 1504401101 ⟨0,[],[]⟩ = some (B 4 (W [(25031, 8)])) :=
  joinAt (by decide : 1504150773+250328=1504401101) p51 e52
theorem p53 : run0 table 3384141586 ⟨0,[],[]⟩ = some (B 112639 (W [(1, 8)])) :=
  joinAt (by decide : 1504401101+1879740485=3384141586) p52 e53
theorem p54 : run0 table 3384442009 ⟨0,[],[]⟩ = some (B 112643 (W [(3, 4)])) :=
  joinAt (by decide : 3384141586+300423=3384442009) p53 e54
theorem p55 : run0 table 3384817497 ⟨0,[],[]⟩ = some (B 4 (W [(37547, 5), (2, 4)])) :=
  joinAt (by decide : 3384442009+375488=3384817497) p54 e55
theorem p56 : run0 table 7614280532 ⟨0,[],[]⟩ = some (B 168961 (W [(1, 5), (2, 4)])) :=
  joinAt (by decide : 3384817497+4229463035=7614280532) p55 e56
theorem p57 : run0 table 7614843776 ⟨0,[],[]⟩ = some (B 4 (W [(56320, 19)])) :=
  joinAt (by decide : 7614280532+563244=7614843776) p56 e57
theorem p58 : run0 table 17131206016 ⟨0,[],[]⟩ = some (B 253463 (W [])) :=
  joinAt (by decide : 7614843776+9516362240=17131206016) p57 e58
theorem p59 : run0 table 17132050904 ⟨0,[],[]⟩ = some (B 4 (W [(84487, 3)])) :=
  joinAt (by decide : 17131206016+844888=17132050904) p58 e59
theorem p60 : run0 table 38546506109 ⟨0,[],[]⟩ = some (B 380191 (W [(1, 3)])) :=
  joinAt (by decide : 17132050904+21414455205=38546506109) p59 e60
theorem p61 : run0 table 38547519982 ⟨0,[],[]⟩ = some (B 380195 (W [(1, 3)])) :=
  joinAt (by decide : 38546506109+1013873=38547519982) p60 e61
theorem p62 : run0 table 38548787310 ⟨0,[],[]⟩ = some (B 4 (W [(126731, 8)])) :=
  joinAt (by decide : 38547519982+1267328=38548787310) p61 e62
theorem p63 : run0 table 86731469945 ⟨0,[],[]⟩ = some (B 570289 (W [(1, 8)])) :=
  joinAt (by decide : 38548787310+48182682635=86731469945) p62 e63
theorem p64 : run0 table 86732990768 ⟨0,[],[]⟩ = some (B 570293 (W [(3, 4)])) :=
  joinAt (by decide : 86731469945+1520823=86732990768) p63 e64
theorem p65 : run0 table 86734891756 ⟨0,[],[]⟩ = some (B 4 (W [(190097, 5), (2, 4)])) :=
  joinAt (by decide : 86732990768+1900988=86734891756) p64 e65
theorem p66 : run0 table 195146165316 ⟨0,[],[]⟩ = some (B 855436 (W [(1, 5), (2, 4)])) :=
  joinAt (by decide : 86734891756+108411273560=195146165316) p65 e66
theorem p67 : run0 table 195149016810 ⟨0,[],[]⟩ = some (B 4 (W [(285145, 19)])) :=
  joinAt (by decide : 195146165316+2851494=195149016810) p66 e67
theorem p68 : run0 table 439073027886 ⟨0,[],[]⟩ = some (B 1283152 (W [(1, 19)])) :=
  joinAt (by decide : 195149016810+243924011076=439073027886) p67 e68
theorem p69 : run0 table 439077305132 ⟨0,[],[]⟩ = some (B 4 (W [(427717, 25)])) :=
  joinAt (by decide : 439073027886+4277246=439077305132) p68 e69
theorem p70 : run0 table 987904298402 ⟨0,[],[]⟩ = some (B 1924726 (W [(1, 25)])) :=
  joinAt (by decide : 439077305132+548826993270=987904298402) p69 e70
theorem p71 : run0 table 987910714244 ⟨0,[],[]⟩ = some (B 4 (W [(641575, 31)])) :=
  joinAt (by decide : 987904298402+6415842=987910714244) p70 e71
theorem p72 : run0 table 2222768401625 ⟨0,[],[]⟩ = some (B 2887087 (W [(1, 31)])) :=
  joinAt (by decide : 987910714244+1234857687381=2222768401625) p71 e72
theorem p73 : run0 table 2222778025353 ⟨0,[],[]⟩ = some (B 4 (W [(962362, 37)])) :=
  joinAt (by decide : 2222768401625+9623728=2222778025353) p72 e73
theorem p74 : run0 table 5001209024924 ⟨0,[],[]⟩ = some (B 4330670 (W [])) :=
  joinAt (by decide : 2222778025353+2778430999571=5001209024924) p73 e74
theorem p75 : run0 table 5001223460502 ⟨0,[],[]⟩ = some (B 4 (W [(1443556, 3)])) :=
  joinAt (by decide : 5001209024924+14435578=5001223460502) p74 e75
theorem p76 : run0 table 11252798949692 ⟨0,[],[]⟩ = some (B 6496009 (W [])) :=
  joinAt (by decide : 5001223460502+6251575489190=11252798949692) p75 e76
theorem p77 : run0 table 11252820603072 ⟨0,[],[]⟩ = some (B 4 (W [(2165336, 4)])) :=
  joinAt (by decide : 11252798949692+21653380=11252820603072) p76 e77
theorem p78 : run0 table 25318881152452 ⟨0,[],[]⟩ = some (B 9744020 (W [])) :=
  joinAt (by decide : 11252820603072+14066060549380=25318881152452) p77 e78
theorem p79 : run0 table 25318913632530 ⟨0,[],[]⟩ = some (B 4 (W [(3248006, 3)])) :=
  joinAt (by decide : 25318881152452+32480078=25318913632530) p78 e79
theorem p80 : run0 table 56967573416695 ⟨0,[],[]⟩ = some (B 14616034 (W [])) :=
  joinAt (by decide : 25318913632530+31648659784165=56967573416695) p79 e80
theorem p81 : run0 table 56967622136825 ⟨0,[],[]⟩ = some (B 4 (W [(4872011, 4)])) :=
  joinAt (by decide : 56967573416695+48720130=56967622136825) p80 e81
theorem p82 : run0 table 128177112741220 ⟨0,[],[]⟩ = some (B 21924049 (W [(1, 4)])) :=
  joinAt (by decide : 56967622136825+71209490604395=128177112741220) p81 e82
theorem p83 : run0 table 128177185821416 ⟨0,[],[]⟩ = some (B 4 (W [(7308016, 10)])) :=
  joinAt (by decide : 128177112741220+73080196=128177185821416) p82 e83
theorem p84 : run0 table 288398548816336 ⟨0,[],[]⟩ = some (B 32886086 (W [])) :=
  joinAt (by decide : 128177185821416+160221362994920=288398548816336) p83 e84
theorem p85 : run0 table 288398658436634 ⟨0,[],[]⟩ = some (B 4 (W [(10962028, 3)])) :=
  joinAt (by decide : 288398548816336+109620298=288398658436634) p84 e85
theorem p86 : run0 table 648896936194252 ⟨0,[],[]⟩ = some (B 49329133 (W [])) :=
  joinAt (by decide : 288398658436634+360498277757618=648896936194252) p85 e86
theorem p87 : run0 table 648897100624712 ⟨0,[],[]⟩ = some (B 4 (W [(16443044, 4)])) :=
  joinAt (by decide : 648896936194252+164430460=648897100624712) p86 e87
theorem p88 : run0 table 1460018344791438 ⟨0,[],[]⟩ = some (B 73993706 (W [])) :=
  joinAt (by decide : 648897100624712+811121244166726=1460018344791438) p87 e88
theorem p89 : run0 table 1460018591437136 ⟨0,[],[]⟩ = some (B 4 (W [(24664568, 3)])) :=
  joinAt (by decide : 1460018344791438+246645698=1460018591437136) p88 e89
theorem p90 : run0 table 3285041569630404 ⟨0,[],[]⟩ = some (B 110990563 (W [])) :=
  joinAt (by decide : 1460018591437136+1825022978193268=3285041569630404) p89 e90
theorem p91 : run0 table 3285041939598964 ⟨0,[],[]⟩ = some (B 4 (W [(36996854, 4)])) :=
  joinAt (by decide : 3285041569630404+369968560=3285041939598964) p90 e91
theorem p92 : run0 table 7391343908761025 ⟨0,[],[]⟩ = some (B 166485851 (W [])) :=
  joinAt (by decide : 3285041939598964+4106301969162061=7391343908761025) p91 e92
theorem p93 : run0 table 7391344463713873 ⟨0,[],[]⟩ = some (B 4 (W [(55495283, 3)])) :=
  joinAt (by decide : 7391343908761025+554952848=7391344463713873) p92 e93
theorem p94 : run0 table 16630523963697624 ⟨0,[],[]⟩ = some (B 249728773 (W [(1, 3)])) :=
  joinAt (by decide : 7391344463713873+9239179499983751=16630523963697624) p93 e94
theorem p95 : run0 table 16630524629641049 ⟨0,[],[]⟩ = some (B 249728777 (W [(1, 3)])) :=
  joinAt (by decide : 16630523963697624+665943425=16630524629641049) p94 e95
theorem p96 : run0 table 16630525462070317 ⟨0,[],[]⟩ = some (B 4 (W [(83242925, 8)])) :=
  joinAt (by decide : 16630524629641049+832429268=16630525462070317) p95 e96
theorem p97 : run0 table 37418679441087423 ⟨0,[],[]⟩ = some (B 374593162 (W [(1, 8)])) :=
  joinAt (by decide : 16630525462070317+20788153979017106=37418679441087423) p96 e97
theorem p98 : run0 table 37418680440002574 ⟨0,[],[]⟩ = some (B 374593166 (W [(3, 4)])) :=
  joinAt (by decide : 37418679441087423+998915151=37418680440002574) p97 e98
theorem p99 : run0 table 37418681688646472 ⟨0,[],[]⟩ = some (B 4 (W [(124864388, 5), (2, 4)])) :=
  joinAt (by decide : 37418680440002574+1248643898=37418681688646472) p98 e99
theorem p100 : run0 table 84192029046701790 ⟨0,[],[]⟩ = some (B 561889755 (W [(2, 4)])) :=
  joinAt (by decide : 37418681688646472+46773347358055318=84192029046701790) p99 e100

def last : Z0 :=
  ⟨0,true::true::W [(1,4)],false::(rep packet 187296585++endPacket)⟩
theorem lastPhase : run0 table 936482933 (B 561889755 (W [(2,4)])) = some last := by
  exact finalQuery 187296585 (W [(1,4)])
theorem lastReached : run0 table 84192029983184723 ⟨0,[],[]⟩ = some last :=
  joinAt (by decide : 84192029046701790+936482933=84192029983184723) p100 lastPhase
theorem lastUndefined : step0 table last = none := by rfl
theorem afterUndefined (n : Nat) (z : Z0)
    (h : run0 table n ⟨0,[],[]⟩ = some z) (hu : step0 table z = none) :
    run0 table (n+1) ⟨0,[],[]⟩ = none := by
  rw [run0_add,h]
  simp [run0,hu]
theorem nextUndefined : run0 table 84192029983184724 ⟨0,[],[]⟩ = none :=
  afterUndefined _ _ lastReached lastUndefined
#print axioms lastReached
#print axioms nextUndefined
end BB6.Agent9Raw55OLF1LE434
