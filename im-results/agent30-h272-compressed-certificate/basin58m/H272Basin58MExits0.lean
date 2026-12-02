import H272BackwardBasin
import H272Basin58MWords0
namespace H272Basin58M
open H272Region H272BackwardBasin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem g0 : Good 2166395068749415480946728244 0 := good_zero _
theorem g141 : Good 2166395068749415480946728244 141 :=
  repeated_exit (lo := 132) (hi := 187) (d := 141) (q := 1) sw132 (by decide +kernel) g0
theorem g213 : Good 2166395068749415480946728244 213 :=
  repeated_exit (lo := 202) (hi := 215) (d := 213) (q := 1) sw202 (by decide +kernel) g0
theorem g284 : Good 2166395068749415480946728244 284 :=
  repeated_exit (lo := 244) (hi := 299) (d := 143) (q := 1) sw244 (by decide +kernel) g141
theorem g421 : Good 2166395068749415480946728244 421 :=
  repeated_exit (lo := 300) (hi := 523) (d := 208) (q := 1) sw300 (by decide +kernel) g213
theorem g492 : Good 2166395068749415480946728244 492 :=
  repeated_exit (lo := 300) (hi := 523) (d := 208) (q := 1) sw300 (by decide +kernel) g284
theorem g1314 : Good 2166395068749415480946728244 1314 :=
  repeated_exit (lo := 524) (hi := 1419) (d := 137) (q := 6) sw524 (by decide +kernel) g492
theorem g1380 : Good 2166395068749415480946728244 1380 :=
  repeated_exit (lo := 524) (hi := 1419) (d := 137) (q := 7) sw524 (by decide +kernel) g421
theorem g4814 : Good 2166395068749415480946728244 4814 :=
  repeated_exit (lo := 1420) (hi := 5003) (d := 202) (q := 17) sw1420 (by decide +kernel) g1380
theorem g4950 : Good 2166395068749415480946728244 4950 :=
  repeated_exit (lo := 1420) (hi := 5003) (d := 202) (q := 18) sw1420 (by decide +kernel) g1314
theorem g5032 : Good 2166395068749415480946728244 5032 :=
  repeated_exit (lo := 5032) (hi := 5032) (d := 218) (q := 1) sw5032 (by decide +kernel) g4814
theorem g5162 : Good 2166395068749415480946728244 5162 :=
  repeated_exit (lo := 5158) (hi := 5171) (d := 212) (q := 1) sw5158 (by decide +kernel) g4950
theorem g5173 : Good 2166395068749415480946728244 5173 :=
  repeated_exit (lo := 5172) (hi := 5227) (d := 141) (q := 1) sw5172 (by decide +kernel) g5032
theorem g5368 : Good 2166395068749415480946728244 5368 :=
  repeated_exit (lo := 5228) (hi := 5451) (d := 206) (q := 1) sw5228 (by decide +kernel) g5162
theorem g5379 : Good 2166395068749415480946728244 5379 :=
  repeated_exit (lo := 5228) (hi := 5451) (d := 206) (q := 1) sw5228 (by decide +kernel) g5173
theorem g5519 : Good 2166395068749415480946728244 5519 :=
  repeated_exit (lo := 5508) (hi := 5563) (d := 140) (q := 1) sw5508 (by decide +kernel) g5379
theorem g5580 : Good 2166395068749415480946728244 5580 :=
  repeated_exit (lo := 5578) (hi := 5591) (d := 212) (q := 1) sw5578 (by decide +kernel) g5368
theorem g5661 : Good 2166395068749415480946728244 5661 :=
  repeated_exit (lo := 5620) (hi := 5675) (d := 142) (q := 1) sw5620 (by decide +kernel) g5519
theorem g5787 : Good 2166395068749415480946728244 5787 :=
  repeated_exit (lo := 5676) (hi := 5899) (d := 207) (q := 1) sw5676 (by decide +kernel) g5580
theorem g5868 : Good 2166395068749415480946728244 5868 :=
  repeated_exit (lo := 5676) (hi := 5899) (d := 207) (q := 1) sw5676 (by decide +kernel) g5661
theorem g6684 : Good 2166395068749415480946728244 6684 :=
  repeated_exit (lo := 5900) (hi := 6795) (d := 136) (q := 6) sw5900 (by decide +kernel) g5868
theorem g6739 : Good 2166395068749415480946728244 6739 :=
  repeated_exit (lo := 5900) (hi := 6795) (d := 136) (q := 7) sw5900 (by decide +kernel) g5787
theorem g6829 : Good 2166395068749415480946728244 6829 :=
  repeated_exit (lo := 6827) (hi := 6830) (d := 145) (q := 1) sw6827 (by decide +kernel) g6684
theorem g6953 : Good 2166395068749415480946728244 6953 :=
  repeated_exit (lo := 6950) (hi := 6963) (d := 214) (q := 1) sw6950 (by decide +kernel) g6739
theorem g6972 : Good 2166395068749415480946728244 6972 :=
  repeated_exit (lo := 6964) (hi := 7019) (d := 143) (q := 1) sw6964 (by decide +kernel) g6829
theorem g7161 : Good 2166395068749415480946728244 7161 :=
  repeated_exit (lo := 7020) (hi := 7243) (d := 208) (q := 1) sw7020 (by decide +kernel) g6953
theorem g7180 : Good 2166395068749415480946728244 7180 :=
  repeated_exit (lo := 7020) (hi := 7243) (d := 208) (q := 1) sw7020 (by decide +kernel) g6972
theorem g7322 : Good 2166395068749415480946728244 7322 :=
  repeated_exit (lo := 7300) (hi := 7355) (d := 142) (q := 1) sw7300 (by decide +kernel) g7180
theorem g7384 : Good 2166395068749415480946728244 7384 :=
  repeated_exit (lo := 7384) (hi := 7384) (d := 223) (q := 1) sw7384 (by decide +kernel) g7161
theorem g7466 : Good 2166395068749415480946728244 7466 :=
  repeated_exit (lo := 7412) (hi := 7467) (d := 144) (q := 1) sw7412 (by decide +kernel) g7322
theorem g7593 : Good 2166395068749415480946728244 7593 :=
  repeated_exit (lo := 7468) (hi := 7691) (d := 209) (q := 1) sw7468 (by decide +kernel) g7384
theorem g7675 : Good 2166395068749415480946728244 7675 :=
  repeated_exit (lo := 7468) (hi := 7691) (d := 209) (q := 1) sw7468 (by decide +kernel) g7466
theorem g8421 : Good 2166395068749415480946728244 8421 :=
  repeated_exit (lo := 7692) (hi := 8587) (d := 138) (q := 6) sw7692 (by decide +kernel) g7593
theorem g8503 : Good 2166395068749415480946728244 8503 :=
  repeated_exit (lo := 7692) (hi := 8587) (d := 138) (q := 6) sw7692 (by decide +kernel) g7675
theorem g12075 : Good 2166395068749415480946728244 12075 :=
  repeated_exit (lo := 8588) (hi := 12171) (d := 203) (q := 18) sw8588 (by decide +kernel) g8421
theorem g12157 : Good 2166395068749415480946728244 12157 :=
  repeated_exit (lo := 8588) (hi := 12171) (d := 203) (q := 18) sw8588 (by decide +kernel) g8503
theorem g26413 : Good 2166395068749415480946728244 26413 :=
  repeated_exit (lo := 12172) (hi := 26507) (d := 132) (q := 108) sw12172 (by decide +kernel) g12157
theorem g26463 : Good 2166395068749415480946728244 26463 :=
  repeated_exit (lo := 12172) (hi := 26507) (d := 132) (q := 109) sw12172 (by decide +kernel) g12075
theorem g83740 : Good 2166395068749415480946728244 83740 :=
  repeated_exit (lo := 26508) (hi := 83851) (d := 197) (q := 291) sw26508 (by decide +kernel) g26413
theorem g83790 : Good 2166395068749415480946728244 83790 :=
  repeated_exit (lo := 26508) (hi := 83851) (d := 197) (q := 291) sw26508 (by decide +kernel) g26463
theorem g83889 : Good 2166395068749415480946728244 83889 :=
  repeated_exit (lo := 83889) (hi := 83889) (d := 149) (q := 1) sw83889 (by decide +kernel) g83740
theorem g83927 : Good 2166395068749415480946728244 83927 :=
  repeated_exit (lo := 83908) (hi := 83963) (d := 137) (q := 1) sw83908 (by decide +kernel) g83790
theorem g84028 : Good 2166395068749415480946728244 84028 :=
  repeated_exit (lo := 84020) (hi := 84075) (d := 139) (q := 1) sw84020 (by decide +kernel) g83889
theorem g84066 : Good 2166395068749415480946728244 84066 :=
  repeated_exit (lo := 84020) (hi := 84075) (d := 139) (q := 1) sw84020 (by decide +kernel) g83927
theorem g84232 : Good 2166395068749415480946728244 84232 :=
  repeated_exit (lo := 84076) (hi := 84299) (d := 204) (q := 1) sw84076 (by decide +kernel) g84028
theorem g84270 : Good 2166395068749415480946728244 84270 :=
  repeated_exit (lo := 84076) (hi := 84299) (d := 204) (q := 1) sw84076 (by decide +kernel) g84066
theorem g84297 : Good 2166395068749415480946728244 84297 :=
  repeated_exit (lo := 84076) (hi := 84299) (d := 204) (q := 2) sw84076 (by decide +kernel) g83889
theorem g84421 : Good 2166395068749415480946728244 84421 :=
  repeated_exit (lo := 84421) (hi := 84421) (d := 151) (q := 1) sw84421 (by decide +kernel) g84270
theorem g84448 : Good 2166395068749415480946728244 84448 :=
  repeated_exit (lo := 84448) (hi := 84448) (d := 216) (q := 1) sw84448 (by decide +kernel) g84232
theorem g84449 : Good 2166395068749415480946728244 84449 :=
  repeated_exit (lo := 84449) (hi := 84449) (d := 152) (q := 1) sw84449 (by decide +kernel) g84297
theorem g84626 : Good 2166395068749415480946728244 84626 :=
  repeated_exit (lo := 84524) (hi := 84747) (d := 205) (q := 1) sw84524 (by decide +kernel) g84421
theorem g84653 : Good 2166395068749415480946728244 84653 :=
  repeated_exit (lo := 84524) (hi := 84747) (d := 205) (q := 1) sw84524 (by decide +kernel) g84448
theorem g84654 : Good 2166395068749415480946728244 84654 :=
  repeated_exit (lo := 84524) (hi := 84747) (d := 205) (q := 1) sw84524 (by decide +kernel) g84449
theorem g85564 : Good 2166395068749415480946728244 85564 :=
  repeated_exit (lo := 84748) (hi := 85643) (d := 134) (q := 7) sw84748 (by decide +kernel) g84626
theorem g85591 : Good 2166395068749415480946728244 85591 :=
  repeated_exit (lo := 84748) (hi := 85643) (d := 134) (q := 7) sw84748 (by decide +kernel) g84653
theorem g85592 : Good 2166395068749415480946728244 85592 :=
  repeated_exit (lo := 84748) (hi := 85643) (d := 134) (q := 7) sw84748 (by decide +kernel) g84654
theorem g85703 : Good 2166395068749415480946728244 85703 :=
  repeated_exit (lo := 85700) (hi := 85755) (d := 139) (q := 1) sw85700 (by decide +kernel) g85564
theorem g85803 : Good 2166395068749415480946728244 85803 :=
  repeated_exit (lo := 85798) (hi := 85811) (d := 212) (q := 1) sw85798 (by decide +kernel) g85591
theorem g85804 : Good 2166395068749415480946728244 85804 :=
  repeated_exit (lo := 85798) (hi := 85811) (d := 212) (q := 1) sw85798 (by decide +kernel) g85592
theorem g85909 : Good 2166395068749415480946728244 85909 :=
  repeated_exit (lo := 85868) (hi := 86091) (d := 206) (q := 1) sw85868 (by decide +kernel) g85703
theorem g86009 : Good 2166395068749415480946728244 86009 :=
  repeated_exit (lo := 85868) (hi := 86091) (d := 206) (q := 1) sw85868 (by decide +kernel) g85803
theorem g86010 : Good 2166395068749415480946728244 86010 :=
  repeated_exit (lo := 85868) (hi := 86091) (d := 206) (q := 1) sw85868 (by decide +kernel) g85804
theorem g86119 : Good 2166395068749415480946728244 86119 :=
  repeated_exit (lo := 86106) (hi := 86119) (d := 210) (q := 1) sw86106 (by decide +kernel) g85909
theorem g86221 : Good 2166395068749415480946728244 86221 :=
  repeated_exit (lo := 86218) (hi := 86231) (d := 212) (q := 1) sw86218 (by decide +kernel) g86009
theorem g86222 : Good 2166395068749415480946728244 86222 :=
  repeated_exit (lo := 86218) (hi := 86231) (d := 212) (q := 1) sw86218 (by decide +kernel) g86010
theorem g86261 : Good 2166395068749415480946728244 86261 :=
  repeated_exit (lo := 86260) (hi := 86315) (d := 142) (q := 1) sw86260 (by decide +kernel) g86119
theorem g86428 : Good 2166395068749415480946728244 86428 :=
  repeated_exit (lo := 86316) (hi := 86539) (d := 207) (q := 1) sw86316 (by decide +kernel) g86221
theorem g86429 : Good 2166395068749415480946728244 86429 :=
  repeated_exit (lo := 86316) (hi := 86539) (d := 207) (q := 1) sw86316 (by decide +kernel) g86222
theorem g86468 : Good 2166395068749415480946728244 86468 :=
  repeated_exit (lo := 86316) (hi := 86539) (d := 207) (q := 1) sw86316 (by decide +kernel) g86261
theorem g87244 : Good 2166395068749415480946728244 87244 :=
  repeated_exit (lo := 86540) (hi := 87435) (d := 136) (q := 6) sw86540 (by decide +kernel) g86428
theorem g87245 : Good 2166395068749415480946728244 87245 :=
  repeated_exit (lo := 86540) (hi := 87435) (d := 136) (q := 6) sw86540 (by decide +kernel) g86429
theorem g87420 : Good 2166395068749415480946728244 87420 :=
  repeated_exit (lo := 86540) (hi := 87435) (d := 136) (q := 7) sw86540 (by decide +kernel) g86468
theorem g90837 : Good 2166395068749415480946728244 90837 :=
  repeated_exit (lo := 87436) (hi := 91019) (d := 201) (q := 17) sw87436 (by decide +kernel) g87420
theorem g90862 : Good 2166395068749415480946728244 90862 :=
  repeated_exit (lo := 87436) (hi := 91019) (d := 201) (q := 18) sw87436 (by decide +kernel) g87244
theorem g90863 : Good 2166395068749415480946728244 90863 :=
  repeated_exit (lo := 87436) (hi := 91019) (d := 201) (q := 18) sw87436 (by decide +kernel) g87245
theorem g91049 : Good 2166395068749415480946728244 91049 :=
  repeated_exit (lo := 91049) (hi := 91049) (d := 212) (q := 1) sw91049 (by decide +kernel) g90837
theorem g91071 : Good 2166395068749415480946728244 91071 :=
  repeated_exit (lo := 91062) (hi := 91075) (d := 209) (q := 1) sw91062 (by decide +kernel) g90862
theorem g91072 : Good 2166395068749415480946728244 91072 :=
  repeated_exit (lo := 91062) (hi := 91075) (d := 209) (q := 1) sw91062 (by decide +kernel) g90863
theorem g91189 : Good 2166395068749415480946728244 91189 :=
  repeated_exit (lo := 91188) (hi := 91243) (d := 140) (q := 1) sw91188 (by decide +kernel) g91049
theorem g91211 : Good 2166395068749415480946728244 91211 :=
  repeated_exit (lo := 91188) (hi := 91243) (d := 140) (q := 1) sw91188 (by decide +kernel) g91071
theorem g91212 : Good 2166395068749415480946728244 91212 :=
  repeated_exit (lo := 91188) (hi := 91243) (d := 140) (q := 1) sw91188 (by decide +kernel) g91072
theorem g91394 : Good 2166395068749415480946728244 91394 :=
  repeated_exit (lo := 91244) (hi := 91467) (d := 205) (q := 1) sw91244 (by decide +kernel) g91189
theorem g91416 : Good 2166395068749415480946728244 91416 :=
  repeated_exit (lo := 91244) (hi := 91467) (d := 205) (q := 1) sw91244 (by decide +kernel) g91211
theorem g91417 : Good 2166395068749415480946728244 91417 :=
  repeated_exit (lo := 91244) (hi := 91467) (d := 205) (q := 1) sw91244 (by decide +kernel) g91212
theorem g91609 : Good 2166395068749415480946728244 91609 :=
  repeated_exit (lo := 91609) (hi := 91609) (d := 215) (q := 1) sw91609 (by decide +kernel) g91394
theorem g91628 : Good 2166395068749415480946728244 91628 :=
  repeated_exit (lo := 91622) (hi := 91635) (d := 212) (q := 1) sw91622 (by decide +kernel) g91416
theorem g91629 : Good 2166395068749415480946728244 91629 :=
  repeated_exit (lo := 91622) (hi := 91635) (d := 212) (q := 1) sw91622 (by decide +kernel) g91417
theorem g91815 : Good 2166395068749415480946728244 91815 :=
  repeated_exit (lo := 91692) (hi := 91915) (d := 206) (q := 1) sw91692 (by decide +kernel) g91609
theorem g91834 : Good 2166395068749415480946728244 91834 :=
  repeated_exit (lo := 91692) (hi := 91915) (d := 206) (q := 1) sw91692 (by decide +kernel) g91628
theorem g91835 : Good 2166395068749415480946728244 91835 :=
  repeated_exit (lo := 91692) (hi := 91915) (d := 206) (q := 1) sw91692 (by decide +kernel) g91629
theorem g92625 : Good 2166395068749415480946728244 92625 :=
  repeated_exit (lo := 91916) (hi := 92811) (d := 135) (q := 6) sw91916 (by decide +kernel) g91815
theorem g92644 : Good 2166395068749415480946728244 92644 :=
  repeated_exit (lo := 91916) (hi := 92811) (d := 135) (q := 6) sw91916 (by decide +kernel) g91834
theorem g92645 : Good 2166395068749415480946728244 92645 :=
  repeated_exit (lo := 91916) (hi := 92811) (d := 135) (q := 6) sw91916 (by decide +kernel) g91835
theorem g92835 : Good 2166395068749415480946728244 92835 :=
  repeated_exit (lo := 92826) (hi := 92839) (d := 210) (q := 1) sw92826 (by decide +kernel) g92625
theorem g92855 : Good 2166395068749415480946728244 92855 :=
  repeated_exit (lo := 92854) (hi := 92867) (d := 211) (q := 1) sw92854 (by decide +kernel) g92644
theorem g92856 : Good 2166395068749415480946728244 92856 :=
  repeated_exit (lo := 92854) (hi := 92867) (d := 211) (q := 1) sw92854 (by decide +kernel) g92645
theorem g92997 : Good 2166395068749415480946728244 92997 :=
  repeated_exit (lo := 92980) (hi := 93035) (d := 142) (q := 1) sw92980 (by decide +kernel) g92855
theorem g92998 : Good 2166395068749415480946728244 92998 :=
  repeated_exit (lo := 92980) (hi := 93035) (d := 142) (q := 1) sw92980 (by decide +kernel) g92856
theorem g93204 : Good 2166395068749415480946728244 93204 :=
  repeated_exit (lo := 93036) (hi := 93259) (d := 207) (q := 1) sw93036 (by decide +kernel) g92997
theorem g93205 : Good 2166395068749415480946728244 93205 :=
  repeated_exit (lo := 93036) (hi := 93259) (d := 207) (q := 1) sw93036 (by decide +kernel) g92998
theorem g93249 : Good 2166395068749415480946728244 93249 :=
  repeated_exit (lo := 93036) (hi := 93259) (d := 207) (q := 2) sw93036 (by decide +kernel) g92835
end H272Basin58M
