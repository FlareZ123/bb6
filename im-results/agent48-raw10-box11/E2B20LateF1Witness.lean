import E2B20LateF1Jumps

namespace BB6.Agent48LateF1
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def w0 : Word := initial
theorem chk0 : run0 table 6 ⟨0,[],[]⟩ = some (frame .a [] (decode w0)) := seed
def w1 : Word := [⟨false,[],0⟩,⟨true,[false,false],249⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],59⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],12⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],1⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,false],1⟩,⟨true,[false,false,false],0⟩,⟨true,[false,true],0⟩]
theorem chk1 : run0 table 406748 ⟨0,[],[]⟩ = some (frame .a [] (decode w1)) := by
  have h : jumps 500 w0 6 = .reset 406748 w1 := by decide +kernel
  have hs := jumps_sound 500 w0 6 chk0
  rw [h] at hs
  exact hs

def w2 : Word := [⟨false,[],0⟩,⟨true,[false,false],499⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],122⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],28⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],5⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,false],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,true],0⟩]
theorem chk2 : run0 table 1613310 ⟨0,[],[]⟩ = some (frame .a [] (decode w2)) := by
  have h : jumps 500 w1 406748 = .reset 1613310 w2 := by decide +kernel
  have hs := jumps_sound 500 w1 406748 chk1
  rw [h] at hs
  exact hs

def w3 : Word := [⟨false,[],0⟩,⟨true,[false,false],749⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],184⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],44⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],9⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩]
theorem chk3 : run0 table 3620182 ⟨0,[],[]⟩ = some (frame .a [] (decode w3)) := by
  have h : jumps 500 w2 1613310 = .reset 3620182 w3 := by decide +kernel
  have hs := jumps_sound 500 w2 1613310 chk2
  rw [h] at hs
  exact hs

def w4 : Word := [⟨false,[],0⟩,⟨true,[false,false],999⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],247⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],59⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],13⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],1⟩,⟨true,[false,true],0⟩,⟨true,[false,false],1⟩,⟨true,[false,false,false],1⟩,⟨true,[false,true],0⟩]
theorem chk4 : run0 table 6426836 ⟨0,[],[]⟩ = some (frame .a [] (decode w4)) := by
  have h : jumps 500 w3 3620182 = .reset 6426836 w4 := by decide +kernel
  have hs := jumps_sound 500 w3 3620182 chk3
  rw [h] at hs
  exact hs

def w5 : Word := [⟨false,[],0⟩,⟨true,[false,false],1249⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],309⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],75⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],17⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],2⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,false],0⟩,⟨true,[false,false,false],1⟩,⟨true,[false,true],0⟩]
theorem chk5 : run0 table 10033424 ⟨0,[],[]⟩ = some (frame .a [] (decode w5)) := by
  have h : jumps 500 w4 6426836 = .reset 10033424 w5 := by decide +kernel
  have hs := jumps_sound 500 w4 6426836 chk4
  rw [h] at hs
  exact hs

def w6 : Word := [⟨false,[],0⟩,⟨true,[false,false],1499⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],372⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],90⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],21⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],3⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],1⟩,⟨true,[false,true],0⟩]
theorem chk6 : run0 table 14439984 ⟨0,[],[]⟩ = some (frame .a [] (decode w6)) := by
  have h : jumps 500 w5 10033424 = .reset 14439984 w6 := by decide +kernel
  have hs := jumps_sound 500 w5 10033424 chk5
  rw [h] at hs
  exact hs

def w7 : Word := [⟨false,[],0⟩,⟨true,[false,false],1749⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],434⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],106⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],25⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],4⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],1⟩,⟨true,[false,true],0⟩]
theorem chk7 : run0 table 19647158 ⟨0,[],[]⟩ = some (frame .a [] (decode w7)) := by
  have h : jumps 500 w6 14439984 = .reset 19647158 w7 := by decide +kernel
  have hs := jumps_sound 500 w6 14439984 chk6
  rw [h] at hs
  exact hs

def w8 : Word := [⟨false,[],0⟩,⟨true,[false,false],1999⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],497⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],122⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],28⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],5⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],1⟩,⟨true,[false,true],0⟩]
theorem chk8 : run0 table 25653534 ⟨0,[],[]⟩ = some (frame .a [] (decode w8)) := by
  have h : jumps 500 w7 19647158 = .reset 25653534 w8 := by decide +kernel
  have hs := jumps_sound 500 w7 19647158 chk7
  rw [h] at hs
  exact hs

def w9 : Word := [⟨false,[],0⟩,⟨true,[false,false],2249⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],559⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],137⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],32⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],6⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],1⟩,⟨true,[false,true],0⟩]
theorem chk9 : run0 table 32460050 ⟨0,[],[]⟩ = some (frame .a [] (decode w9)) := by
  have h : jumps 500 w8 25653534 = .reset 32460050 w9 := by decide +kernel
  have hs := jumps_sound 500 w8 25653534 chk8
  rw [h] at hs
  exact hs

def w10 : Word := [⟨false,[],0⟩,⟨true,[false,false],2499⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],622⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],153⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],36⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],7⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,false],0⟩,⟨true,[false],0⟩,⟨true,[false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk10 : run0 table 40066542 ⟨0,[],[]⟩ = some (frame .a [] (decode w10)) := by
  have h : jumps 500 w9 32460050 = .reset 40066542 w10 := by decide +kernel
  have hs := jumps_sound 500 w9 32460050 chk9
  rw [h] at hs
  exact hs

def w11 : Word := [⟨false,[],0⟩,⟨true,[false,false],2749⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],684⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],169⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],40⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],8⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,false],0⟩,⟨true,[false],0⟩,⟨true,[false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk11 : run0 table 48474008 ⟨0,[],[]⟩ = some (frame .a [] (decode w11)) := by
  have h : jumps 500 w10 40066542 = .reset 48474008 w11 := by decide +kernel
  have hs := jumps_sound 500 w10 40066542 chk10
  rw [h] at hs
  exact hs

def w12 : Word := [⟨false,[],0⟩,⟨true,[false,false],2999⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],747⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],184⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],44⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],9⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],0⟩,⟨true,[false],0⟩,⟨true,[false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk12 : run0 table 57680504 ⟨0,[],[]⟩ = some (frame .a [] (decode w12)) := by
  have h : jumps 500 w11 48474008 = .reset 57680504 w12 := by decide +kernel
  have hs := jumps_sound 500 w11 48474008 chk11
  rw [h] at hs
  exact hs

def w13 : Word := [⟨false,[],0⟩,⟨true,[false,false],3249⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],809⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],200⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],48⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],9⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],0⟩,⟨true,[false],0⟩,⟨true,[false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk13 : run0 table 67686564 ⟨0,[],[]⟩ = some (frame .a [] (decode w13)) := by
  have h : jumps 500 w12 57680504 = .reset 67686564 w13 := by decide +kernel
  have hs := jumps_sound 500 w12 57680504 chk12
  rw [h] at hs
  exact hs

def w14 : Word := [⟨false,[],0⟩,⟨true,[false,false],3499⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],872⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],215⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],52⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],10⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk14 : run0 table 78492980 ⟨0,[],[]⟩ = some (frame .a [] (decode w14)) := by
  have h : jumps 500 w13 67686564 = .reset 78492980 w14 := by decide +kernel
  have hs := jumps_sound 500 w13 67686564 chk13
  rw [h] at hs
  exact hs

def w15 : Word := [⟨false,[],0⟩,⟨true,[false,false],3749⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],934⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],231⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],56⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],11⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk15 : run0 table 90100732 ⟨0,[],[]⟩ = some (frame .a [] (decode w15)) := by
  have h : jumps 500 w14 78492980 = .reset 90100732 w15 := by decide +kernel
  have hs := jumps_sound 500 w14 78492980 chk14
  rw [h] at hs
  exact hs

def w16 : Word := [⟨false,[],0⟩,⟨true,[false,false],3999⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],997⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],247⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],60⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],12⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],1⟩,⟨true,[false,true],0⟩,⟨true,[false,false],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk16 : run0 table 102507134 ⟨0,[],[]⟩ = some (frame .a [] (decode w16)) := by
  have h : jumps 500 w15 90100732 = .reset 102507134 w16 := by decide +kernel
  have hs := jumps_sound 500 w15 90100732 chk15
  rw [h] at hs
  exact hs

def w17 : Word := [⟨false,[],0⟩,⟨true,[false,false],4249⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1059⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],262⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],64⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],13⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1⟩,⟨true,[false,true],0⟩,⟨true,[false,false],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk17 : run0 table 115713502 ⟨0,[],[]⟩ = some (frame .a [] (decode w17)) := by
  have h : jumps 500 w16 102507134 = .reset 115713502 w17 := by decide +kernel
  have hs := jumps_sound 500 w16 102507134 chk16
  rw [h] at hs
  exact hs

def w18 : Word := [⟨false,[],0⟩,⟨true,[false,false],4499⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1122⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],278⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],67⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],14⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],1⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk18 : run0 table 129719422 ⟨0,[],[]⟩ = some (frame .a [] (decode w18)) := by
  have h : jumps 500 w17 115713502 = .reset 129719422 w18 := by decide +kernel
  have hs := jumps_sound 500 w17 115713502 chk17
  rw [h] at hs
  exact hs

def w19 : Word := [⟨false,[],0⟩,⟨true,[false,false],4749⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1184⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],294⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],71⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],15⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk19 : run0 table 144527466 ⟨0,[],[]⟩ = some (frame .a [] (decode w19)) := by
  have h : jumps 500 w18 129719422 = .reset 144527466 w19 := by decide +kernel
  have hs := jumps_sound 500 w18 129719422 chk18
  rw [h] at hs
  exact hs

def w20 : Word := [⟨false,[],0⟩,⟨true,[false,false],4999⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1247⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],309⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],75⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],16⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],2⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk20 : run0 table 160133802 ⟨0,[],[]⟩ = some (frame .a [] (decode w20)) := by
  have h : jumps 500 w19 144527466 = .reset 160133802 w20 := by decide +kernel
  have hs := jumps_sound 500 w19 144527466 chk19
  rw [h] at hs
  exact hs

def w21 : Word := [⟨false,[],0⟩,⟨true,[false,false],5249⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1309⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],325⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],79⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],17⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],2⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk21 : run0 table 176540076 ⟨0,[],[]⟩ = some (frame .a [] (decode w21)) := by
  have h : jumps 500 w20 160133802 = .reset 176540076 w21 := by decide +kernel
  have hs := jumps_sound 500 w20 160133802 chk20
  rw [h] at hs
  exact hs

def w22 : Word := [⟨false,[],0⟩,⟨true,[false,false],5499⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1372⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],340⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],83⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],18⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],2⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk22 : run0 table 193746360 ⟨0,[],[]⟩ = some (frame .a [] (decode w22)) := by
  have h : jumps 500 w21 176540076 = .reset 193746360 w22 := by decide +kernel
  have hs := jumps_sound 500 w21 176540076 chk21
  rw [h] at hs
  exact hs

def w23 : Word := [⟨false,[],0⟩,⟨true,[false,false],5749⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1434⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],356⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],87⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],19⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],2⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk23 : run0 table 211754720 ⟨0,[],[]⟩ = some (frame .a [] (decode w23)) := by
  have h : jumps 500 w22 193746360 = .reset 211754720 w23 := by decide +kernel
  have hs := jumps_sound 500 w22 193746360 chk22
  rw [h] at hs
  exact hs

def w24 : Word := [⟨false,[],0⟩,⟨true,[false,false],5999⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1497⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],372⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],91⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],20⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],3⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk24 : run0 table 230560420 ⟨0,[],[]⟩ = some (frame .a [] (decode w24)) := by
  have h : jumps 500 w23 211754720 = .reset 230560420 w24 := by decide +kernel
  have hs := jumps_sound 500 w23 211754720 chk23
  rw [h] at hs
  exact hs

def w25 : Word := [⟨false,[],0⟩,⟨true,[false,false],6249⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1559⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],387⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],95⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],21⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],3⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk25 : run0 table 250166622 ⟨0,[],[]⟩ = some (frame .a [] (decode w25)) := by
  have h : jumps 500 w24 230560420 = .reset 250166622 w25 := by decide +kernel
  have hs := jumps_sound 500 w24 230560420 chk24
  rw [h] at hs
  exact hs

def w26 : Word := [⟨false,[],0⟩,⟨true,[false,false],6499⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1622⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],403⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],99⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],22⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],3⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk26 : run0 table 270572808 ⟨0,[],[]⟩ = some (frame .a [] (decode w26)) := by
  have h : jumps 500 w25 250166622 = .reset 270572808 w26 := by decide +kernel
  have hs := jumps_sound 500 w25 250166622 chk25
  rw [h] at hs
  exact hs

def w27 : Word := [⟨false,[],0⟩,⟨true,[false,false],6749⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1684⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],419⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],103⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],23⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],3⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk27 : run0 table 291781460 ⟨0,[],[]⟩ = some (frame .a [] (decode w27)) := by
  have h : jumps 500 w26 270572808 = .reset 291781460 w27 := by decide +kernel
  have hs := jumps_sound 500 w26 270572808 chk26
  rw [h] at hs
  exact hs

def w28 : Word := [⟨false,[],0⟩,⟨true,[false,false],6999⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1747⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],434⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],107⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],24⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],4⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk28 : run0 table 313787666 ⟨0,[],[]⟩ = some (frame .a [] (decode w28)) := by
  have h : jumps 500 w27 291781460 = .reset 313787666 w28 := by decide +kernel
  have hs := jumps_sound 500 w27 291781460 chk27
  rw [h] at hs
  exact hs

def w29 : Word := [⟨false,[],0⟩,⟨true,[false,false],7249⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1809⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],450⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],110⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],25⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],4⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk29 : run0 table 336593120 ⟨0,[],[]⟩ = some (frame .a [] (decode w29)) := by
  have h : jumps 500 w28 313787666 = .reset 336593120 w29 := by decide +kernel
  have hs := jumps_sound 500 w28 313787666 chk28
  rw [h] at hs
  exact hs

def w30 : Word := [⟨false,[],0⟩,⟨true,[false,false],7499⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1872⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],465⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],114⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],26⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],4⟩,⟨true,[false,false,false],1⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk30 : run0 table 360199246 ⟨0,[],[]⟩ = some (frame .a [] (decode w30)) := by
  have h : jumps 500 w29 336593120 = .reset 360199246 w30 := by decide +kernel
  have hs := jumps_sound 500 w29 336593120 chk29
  rw [h] at hs
  exact hs

def w31 : Word := [⟨false,[],0⟩,⟨true,[false,false],7749⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1934⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],481⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],118⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],27⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],4⟩,⟨true,[false,false,false],1⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk31 : run0 table 384608190 ⟨0,[],[]⟩ = some (frame .a [] (decode w31)) := by
  have h : jumps 500 w30 360199246 = .reset 384608190 w31 := by decide +kernel
  have hs := jumps_sound 500 w30 360199246 chk30
  rw [h] at hs
  exact hs

def w32 : Word := [⟨false,[],0⟩,⟨true,[false,false],7999⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],1997⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],497⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],122⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],28⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],5⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk32 : run0 table 409814308 ⟨0,[],[]⟩ = some (frame .a [] (decode w32)) := by
  have h : jumps 500 w31 384608190 = .reset 409814308 w32 := by decide +kernel
  have hs := jumps_sound 500 w31 384608190 chk31
  rw [h] at hs
  exact hs

def w33 : Word := [⟨false,[],0⟩,⟨true,[false,false],8249⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],2059⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],512⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],126⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],29⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],5⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk33 : run0 table 435820368 ⟨0,[],[]⟩ = some (frame .a [] (decode w33)) := by
  have h : jumps 500 w32 409814308 = .reset 435820368 w33 := by decide +kernel
  have hs := jumps_sound 500 w32 409814308 chk32
  rw [h] at hs
  exact hs

def w34 : Word := [⟨false,[],0⟩,⟨true,[false,false],8499⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],2122⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],528⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],130⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],30⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],5⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk34 : run0 table 462625356 ⟨0,[],[]⟩ = some (frame .a [] (decode w34)) := by
  have h : jumps 500 w33 435820368 = .reset 462625356 w34 := by decide +kernel
  have hs := jumps_sound 500 w33 435820368 chk33
  rw [h] at hs
  exact hs

def w35 : Word := [⟨false,[],0⟩,⟨true,[false,false],8749⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],2184⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],544⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],134⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],31⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],5⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk35 : run0 table 490234642 ⟨0,[],[]⟩ = some (frame .a [] (decode w35)) := by
  have h : jumps 500 w34 462625356 = .reset 490234642 w35 := by decide +kernel
  have hs := jumps_sound 500 w34 462625356 chk34
  rw [h] at hs
  exact hs

def w36 : Word := [⟨false,[],0⟩,⟨true,[false,false],8999⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],2247⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],559⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],138⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],32⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],5⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk36 : run0 table 518640640 ⟨0,[],[]⟩ = some (frame .a [] (decode w36)) := by
  have h : jumps 500 w35 490234642 = .reset 518640640 w36 := by decide +kernel
  have hs := jumps_sound 500 w35 490234642 chk35
  rw [h] at hs
  exact hs

def w37 : Word := [⟨false,[],0⟩,⟨true,[false,false],9249⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],2309⟩,⟨true,[false,false,false,false],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],575⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],142⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],33⟩,⟨true,[false,true],0⟩,⟨true,[false,false,false],0⟩,⟨true,[false,false],6⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk37 : run0 table 547846648 ⟨0,[],[]⟩ = some (frame .a [] (decode w37)) := by
  have h : jumps 500 w36 518640640 = .reset 547846648 w37 := by decide +kernel
  have hs := jumps_sound 500 w36 518640640 chk36
  rw [h] at hs
  exact hs

def w38 : Word := [⟨false,[],0⟩,⟨true,[false,false],9499⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],2372⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],590⟩,⟨true,[false,false,false],1⟩,⟨true,[false,false],146⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],34⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,false],6⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨false,[],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩,⟨true,[false,true],0⟩]
theorem chk38 : run0 table 577852570 ⟨0,[],[]⟩ = some (frame .a [] (decode w38)) := by
  have h : jumps 500 w37 547846648 = .reset 577852570 w38 := by decide +kernel
  have hs := jumps_sound 500 w37 547846648 chk37
  rw [h] at hs
  exact hs

theorem exact_first_hole : ∃ z : Z0, run0 table 580812719 ⟨0,[],[]⟩ = some z ∧ z.q=5 ∧ z.l.headD false=true := by
  have h : jumps 49 w38 577852570 = .hole 580812719 := by decide +kernel
  have hs := jumps_sound 49 w38 577852570 chk38
  rw [h] at hs
  exact hs

#print axioms exact_first_hole
end BB6.Agent48LateF1
