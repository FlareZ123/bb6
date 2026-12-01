import H1142CoreRound
import H1142Phase2

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

theorem beforeRows_tail (rs : List Row) (u : List Bool) :
    beforeRows rs u = beforeRows rs [] ++ u := by
  induction rs generalizing u with
  | nil => rfl
  | cons r rs ih =>
    change beforeRows rs (r.before::u) = beforeRows rs [r.before] ++ u
    rw [ih (r.before::u), ih [r.before]]
    simp

theorem afterRows_tail (rs : List Row) (u : List Bool) :
    afterRows rs u = afterRows rs [] ++ u := by
  induction rs generalizing u with
  | nil => rfl
  | cons r rs ih =>
    change afterRows rs (r.after::u) = afterRows rs [r.after] ++ u
    rw [ih (r.after::u), ih [r.after]]
    simp

theorem rightChain_repeat (fuel : Nat) (rs : List Row) (w : List Pair)
    (hc : rightChainCheck fuel w rs w = true) (n : Nat) {u v : List Bool}
    (h : RScript w u v) : RScript w (rep (beforeRows rs []) n ++ u) (rep (afterRows rs []) n ++ v) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have he := rightChain_sound fuel rs w w hc ih
    rw [beforeRows_tail,afterRows_tail] at he
    simpa only [rep,List.append_assoc] using he

theorem RScript.append {w x : List Pair} {u v t : List Bool}
    (h : RScript w u v) (g : RScript x v t) : RScript (w++x) u t := by
  induction h with
  | nil => exact g
  | cons he _ ih => exact RScript.cons he (ih g)

def scriptRep (w : List Pair) : Nat → List Pair
  | 0 => []
  | n+1 => w ++ scriptRep w n

def blankBaseWord : List Pair := decodePairs "DEBCEBDBCCEB".toList
def blankBaseRows0 : List Row := [
  row false true "EB",
  row false false "EBCCDE",
  row false true "DEBCEBDBCCEB"]
theorem blankBaseRows0_checked : rightChainCheck 200 (decodePairs "".toList) blankBaseRows0 (decodePairs "DEBCEBDBCCEB".toList) = true := by decide +kernel
theorem blankBase (tail : List Bool) :
    RScript blankBaseWord (bits "000" ++ tail) (bits "101" ++ tail) := by
  have h0 := RScript.nil tail
  have h1 := rightChain_sound 200 blankBaseRows0 (decodePairs "".toList) (decodePairs "DEBCEBDBCCEB".toList) blankBaseRows0_checked h0
  rw [beforeRows_tail blankBaseRows0,afterRows_tail blankBaseRows0] at h1
  rw [show beforeRows blankBaseRows0 [] = bits "000" by rfl,show afterRows blankBaseRows0 [] = bits "101" by rfl] at h1
  simpa only [blankBaseWord,List.append_assoc] using h1

#print axioms blankBase

def blankGrowWord : List Pair := decodePairs "BEACACDEDCACDEDCACDEBCEBDBCCEB".toList
def blankGrowRows0 : List Row := [
  row false false "ADEDDBCCCDDDEDDBCCEBCCCDDDEDDBCCACDECDDCDE",
  row true true "ECBCEBCCDEBCBCEBEDDBCCBDDBCCEB",
  row false false "DCACDEBCEBDBCCEBBEACACDEDCACDE",
  row true true "CCCDDDEDDBCCACDECDDCDEADEDDBCCCDDDEDDBCCEB",
  row false false "BCBCEBEDDBCCBDDBCCEBECBCEBCCDE",
  row true true "BEACACDEDCACDEDCACDEBCEBDBCCEB"]
theorem blankGrowRows0_checked : rightChainCheck 200 (decodePairs "BEACACDEDCACDEDCACDEBCEBDBCCEB".toList) blankGrowRows0 (decodePairs "BEACACDEDCACDEDCACDEBCEBDBCCEB".toList) = true := by decide +kernel
def blankGrowRows1 : List Row := [
  row false true "EB",
  row false false "EBCCDE",
  row false true "DEBCEBDBCCEB",
  row false false "EBCCCDDBCCACDECDDCDE",
  row false true "EBCCDEBCBCEBEDDBCCBDDBCCEB",
  row false false "DEBCEBDBCCEBBEACACDEDCACDE",
  row true true "CCCDDBCCACDECDDCDEADEDDBCCCDDDEDDBCCEB",
  row false false "BCBCEBEDDBCCBDDBCCEBECBCEBCCDE",
  row true true "BEACACDEDCACDEDCACDEBCEBDBCCEB"]
theorem blankGrowRows1_checked : rightChainCheck 200 (decodePairs "".toList) blankGrowRows1 (decodePairs "BEACACDEDCACDEDCACDEBCEBDBCCEB".toList) = true := by decide +kernel
theorem blankGrow (a : Nat) (tail : List Bool) :
    RScript blankGrowWord (rep (bits "101010") a ++ bits "101000000" ++ tail) (rep (bits "101010") a ++ bits "101010101" ++ tail) := by
  have h0 := RScript.nil tail
  have h1 := rightChain_sound 200 blankGrowRows1 (decodePairs "".toList) (decodePairs "BEACACDEDCACDEDCACDEBCEBDBCCEB".toList) blankGrowRows1_checked h0
  rw [beforeRows_tail blankGrowRows1,afterRows_tail blankGrowRows1] at h1
  rw [show beforeRows blankGrowRows1 [] = bits "101000000" by rfl,show afterRows blankGrowRows1 [] = bits "101010101" by rfl] at h1
  have h2 := rightChain_repeat 200 blankGrowRows0 (decodePairs "BEACACDEDCACDEDCACDEBCEBDBCCEB".toList) blankGrowRows0_checked a h1
  rw [show beforeRows blankGrowRows0 [] = bits "101010" by rfl,show afterRows blankGrowRows0 [] = bits "101010" by rfl] at h2
  simpa only [blankGrowWord,List.append_assoc] using h2

#print axioms blankGrow

def blankEvenWord : List Pair := decodePairs "BEACACDEDCACDE".toList
def blankEvenRows0 : List Row := [
  row false true "ADEDDBCCCDDDEDDBCCEB",
  row true false "ECBCEBCCDE",
  row false true "DCACDEBCEBDBCCEB",
  row true false "CCCDDDEDDBCCACDECDDCDE",
  row false true "BCBCEBEDDBCCBDDBCCEB",
  row true false "BEACACDEDCACDE"]
theorem blankEvenRows0_checked : rightChainCheck 200 (decodePairs "BEACACDEDCACDE".toList) blankEvenRows0 (decodePairs "BEACACDEDCACDE".toList) = true := by decide +kernel
def blankEvenRows1 : List Row := [
  row false true "EB",
  row false false "EBCCDE",
  row false true "DEBCEBDBCCEB",
  row true false "CCCDDBCCACDECDDCDE",
  row false true "BCBCEBEDDBCCBDDBCCEB",
  row true false "BEACACDEDCACDE"]
theorem blankEvenRows1_checked : rightChainCheck 200 (decodePairs "".toList) blankEvenRows1 (decodePairs "BEACACDEDCACDE".toList) = true := by decide +kernel
theorem blankEven (a : Nat) (tail : List Bool) :
    RScript blankEvenWord (rep (bits "101010") a ++ bits "101000" ++ tail) (rep (bits "010101") a ++ bits "010101" ++ tail) := by
  have h0 := RScript.nil tail
  have h1 := rightChain_sound 200 blankEvenRows1 (decodePairs "".toList) (decodePairs "BEACACDEDCACDE".toList) blankEvenRows1_checked h0
  rw [beforeRows_tail blankEvenRows1,afterRows_tail blankEvenRows1] at h1
  rw [show beforeRows blankEvenRows1 [] = bits "101000" by rfl,show afterRows blankEvenRows1 [] = bits "010101" by rfl] at h1
  have h2 := rightChain_repeat 200 blankEvenRows0 (decodePairs "BEACACDEDCACDE".toList) blankEvenRows0_checked a h1
  rw [show beforeRows blankEvenRows0 [] = bits "101010" by rfl,show afterRows blankEvenRows0 [] = bits "010101" by rfl] at h2
  simpa only [blankEvenWord,List.append_assoc] using h2

#print axioms blankEven

def blankDefectWord : List Pair := decodePairs "EBCCDCACDE".toList
def blankDefectRows0 : List Row := [
  row false false "ADEDDBCCCDDDEDDBCC",
  row true true "ECBCEB",
  row false false "EBCCDCACDE"]
theorem blankDefectRows0_checked : rightChainCheck 200 (decodePairs "BEACACDEDCACDE".toList) blankDefectRows0 (decodePairs "EBCCDCACDE".toList) = true := by decide +kernel
def blankDefectRows1 : List Row := [
  row false true "ADEDDBCCCDDDEDDBCCEB",
  row true false "ECBCEBCCDE",
  row false true "DCACDEBCEBDBCCEB",
  row true false "CCCDDDEDDBCCACDECDDCDE",
  row false true "BCBCEBEDDBCCBDDBCCEB",
  row true false "BEACACDEDCACDE"]
theorem blankDefectRows1_checked : rightChainCheck 200 (decodePairs "BEACACDEDCACDE".toList) blankDefectRows1 (decodePairs "BEACACDEDCACDE".toList) = true := by decide +kernel
def blankDefectRows2 : List Row := [
  row false true "EB",
  row false false "EBCCDE",
  row false true "DEBCEBDBCCEB",
  row true false "CCCDDBCCACDECDDCDE",
  row false true "BCBCEBEDDBCCBDDBCCEB",
  row true false "BEACACDEDCACDE"]
theorem blankDefectRows2_checked : rightChainCheck 200 (decodePairs "".toList) blankDefectRows2 (decodePairs "BEACACDEDCACDE".toList) = true := by decide +kernel
theorem blankDefect (a : Nat) (tail : List Bool) :
    RScript blankDefectWord (bits "010" ++ rep (bits "101010") a ++ bits "101000" ++ tail) (bits "010" ++ rep (bits "010101") a ++ bits "010101" ++ tail) := by
  have h0 := RScript.nil tail
  have h1 := rightChain_sound 200 blankDefectRows2 (decodePairs "".toList) (decodePairs "BEACACDEDCACDE".toList) blankDefectRows2_checked h0
  rw [beforeRows_tail blankDefectRows2,afterRows_tail blankDefectRows2] at h1
  rw [show beforeRows blankDefectRows2 [] = bits "101000" by rfl,show afterRows blankDefectRows2 [] = bits "010101" by rfl] at h1
  have h2 := rightChain_repeat 200 blankDefectRows1 (decodePairs "BEACACDEDCACDE".toList) blankDefectRows1_checked a h1
  rw [show beforeRows blankDefectRows1 [] = bits "101010" by rfl,show afterRows blankDefectRows1 [] = bits "010101" by rfl] at h2
  have h3 := rightChain_sound 200 blankDefectRows0 (decodePairs "BEACACDEDCACDE".toList) (decodePairs "EBCCDCACDE".toList) blankDefectRows0_checked h2
  rw [beforeRows_tail blankDefectRows0,afterRows_tail blankDefectRows0] at h3
  rw [show beforeRows blankDefectRows0 [] = bits "010" by rfl,show afterRows blankDefectRows0 [] = bits "010" by rfl] at h3
  simpa only [blankDefectWord,List.append_assoc] using h3

#print axioms blankDefect

def blankGrowDefectWord : List Pair := decodePairs "BCBCEBEDDBCCBDDBCCEBECBCEBCCDE".toList
def blankGrowDefectRows0 : List Row := [
  row true true "BEACACDEDCACDEDCACDEBCEBDBCCEB",
  row false false "ADEDDBCCCDDDEDDBCCEBCCCDDDEDDBCCACDECDDCDE",
  row true true "ECBCEBCCDEBCBCEBEDDBCCBDDBCCEB",
  row false false "DCACDEBCEBDBCCEBBEACACDEDCACDE",
  row true true "CCCDDDEDDBCCACDECDDCDEADEDDBCCCDDDEDDBCCEB",
  row false false "BCBCEBEDDBCCBDDBCCEBECBCEBCCDE"]
theorem blankGrowDefectRows0_checked : rightChainCheck 200 (decodePairs "BCBCEBEDDBCCBDDBCCEBECBCEBCCDE".toList) blankGrowDefectRows0 (decodePairs "BCBCEBEDDBCCBDDBCCEBECBCEBCCDE".toList) = true := by decide +kernel
def blankGrowDefectRows1 : List Row := [
  row true false "CCCDDDEDDBCCACDECDDCDEADEDDBCCCDDDEDDBCC",
  row false true "BCBCEBEDDBCCBDDBCCEBECBCEB",
  row true false "BEACACDEDCACDEEBCCDCACDE",
  row false true "ADEDDBCCCDDDEDDBCCDEBCEBDDEDDBCCEB",
  row true false "ECBCEBCCCDDBCCACDECDDCDE",
  row false true "EBCCDCACDEBCBCEBEDDBCCBDDBCCEB",
  row false false "DEBCEBDDEDDBCCEBBEACACDEDCACDE",
  row true true "CCCDDBCCACDECDDCDEADEDDBCCCDDDEDDBCCEB",
  row false false "BCBCEBEDDBCCBDDBCCEBECBCEBCCDE"]
theorem blankGrowDefectRows1_checked : rightChainCheck 200 (decodePairs "DCACDEBCEBDBCCEBBEACACDEDCACDE".toList) blankGrowDefectRows1 (decodePairs "BCBCEBEDDBCCBDDBCCEBECBCEBCCDE".toList) = true := by decide +kernel
def blankGrowDefectRows2 : List Row := [
  row true true "CCCDDDEDDBCCACDECDDCDEADEDDBCCCDDDEDDBCCEB",
  row false false "BCBCEBEDDBCCBDDBCCEBECBCEBCCDE",
  row true true "BEACACDEDCACDEDCACDEBCEBDBCCEB",
  row false false "ADEDDBCCCDDDEDDBCCEBCCCDDDEDDBCCACDECDDCDE",
  row true true "ECBCEBCCDEBCBCEBEDDBCCBDDBCCEB",
  row false false "DCACDEBCEBDBCCEBBEACACDEDCACDE"]
theorem blankGrowDefectRows2_checked : rightChainCheck 200 (decodePairs "DCACDEBCEBDBCCEBBEACACDEDCACDE".toList) blankGrowDefectRows2 (decodePairs "DCACDEBCEBDBCCEBBEACACDEDCACDE".toList) = true := by decide +kernel
def blankGrowDefectRows3 : List Row := [
  row false true "EB",
  row false false "EBCCDE",
  row false true "DEBCEBDBCCEB",
  row false false "EBCCCDDBCCACDECDDCDE",
  row false true "EBCCDEBCBCEBEDDBCCBDDBCCEB",
  row false false "DEBCEBDBCCEBBEACACDEDCACDE",
  row true true "CCCDDBCCACDECDDCDEADEDDBCCCDDDEDDBCCEB",
  row false false "BCBCEBEDDBCCBDDBCCEBECBCEBCCDE",
  row true true "BEACACDEDCACDEDCACDEBCEBDBCCEB",
  row false false "ADEDDBCCCDDDEDDBCCEBCCCDDDEDDBCCACDECDDCDE",
  row true true "ECBCEBCCDEBCBCEBEDDBCCBDDBCCEB",
  row false false "DCACDEBCEBDBCCEBBEACACDEDCACDE"]
theorem blankGrowDefectRows3_checked : rightChainCheck 200 (decodePairs "".toList) blankGrowDefectRows3 (decodePairs "DCACDEBCEBDBCCEBBEACACDEDCACDE".toList) = true := by decide +kernel
theorem blankGrowDefect (a : Nat) (b : Nat) (tail : List Bool) :
    RScript blankGrowDefectWord (rep (bits "010101") a ++ bits "010010101" ++ rep (bits "010101") b ++ bits "010101000000" ++ tail) (rep (bits "010101") a ++ bits "010101010" ++ rep (bits "010101") b ++ bits "010101010101" ++ tail) := by
  have h0 := RScript.nil tail
  have h1 := rightChain_sound 200 blankGrowDefectRows3 (decodePairs "".toList) (decodePairs "DCACDEBCEBDBCCEBBEACACDEDCACDE".toList) blankGrowDefectRows3_checked h0
  rw [beforeRows_tail blankGrowDefectRows3,afterRows_tail blankGrowDefectRows3] at h1
  rw [show beforeRows blankGrowDefectRows3 [] = bits "010101000000" by rfl,show afterRows blankGrowDefectRows3 [] = bits "010101010101" by rfl] at h1
  have h2 := rightChain_repeat 200 blankGrowDefectRows2 (decodePairs "DCACDEBCEBDBCCEBBEACACDEDCACDE".toList) blankGrowDefectRows2_checked b h1
  rw [show beforeRows blankGrowDefectRows2 [] = bits "010101" by rfl,show afterRows blankGrowDefectRows2 [] = bits "010101" by rfl] at h2
  have h3 := rightChain_sound 200 blankGrowDefectRows1 (decodePairs "DCACDEBCEBDBCCEBBEACACDEDCACDE".toList) (decodePairs "BCBCEBEDDBCCBDDBCCEBECBCEBCCDE".toList) blankGrowDefectRows1_checked h2
  rw [beforeRows_tail blankGrowDefectRows1,afterRows_tail blankGrowDefectRows1] at h3
  rw [show beforeRows blankGrowDefectRows1 [] = bits "010010101" by rfl,show afterRows blankGrowDefectRows1 [] = bits "010101010" by rfl] at h3
  have h4 := rightChain_repeat 200 blankGrowDefectRows0 (decodePairs "BCBCEBEDDBCCBDDBCCEBECBCEBCCDE".toList) blankGrowDefectRows0_checked a h3
  rw [show beforeRows blankGrowDefectRows0 [] = bits "010101" by rfl,show afterRows blankGrowDefectRows0 [] = bits "010101" by rfl] at h4
  simpa only [blankGrowDefectWord,List.append_assoc] using h4

#print axioms blankGrowDefect

def blankFinishDefectWord : List Pair := decodePairs "BCBCEBEDDBCCBDDBCCEB".toList
def blankFinishDefectRows0 : List Row := [
  row true false "BEACACDEDCACDE",
  row false true "ADEDDBCCCDDDEDDBCCEB",
  row true false "ECBCEBCCDE",
  row false true "DCACDEBCEBDBCCEB",
  row true false "CCCDDDEDDBCCACDECDDCDE",
  row false true "BCBCEBEDDBCCBDDBCCEB"]
theorem blankFinishDefectRows0_checked : rightChainCheck 200 (decodePairs "BCBCEBEDDBCCBDDBCCEB".toList) blankFinishDefectRows0 (decodePairs "BCBCEBEDDBCCBDDBCCEB".toList) = true := by decide +kernel
def blankFinishDefectRows1 : List Row := [
  row false false "ADEDDBCCCDDDEDDBCC",
  row true true "ECBCEB",
  row false false "EBCCDCACDE",
  row false true "DEBCEBDDEDDBCCEB",
  row true false "CCCDDBCCACDECDDCDE",
  row false true "BCBCEBEDDBCCBDDBCCEB"]
theorem blankFinishDefectRows1_checked : rightChainCheck 200 (decodePairs "BEACACDEDCACDE".toList) blankFinishDefectRows1 (decodePairs "BCBCEBEDDBCCBDDBCCEB".toList) = true := by decide +kernel
def blankFinishDefectRows2 : List Row := [
  row false true "ADEDDBCCCDDDEDDBCCEB",
  row true false "ECBCEBCCDE",
  row false true "DCACDEBCEBDBCCEB",
  row true false "CCCDDDEDDBCCACDECDDCDE",
  row false true "BCBCEBEDDBCCBDDBCCEB",
  row true false "BEACACDEDCACDE"]
theorem blankFinishDefectRows2_checked : rightChainCheck 200 (decodePairs "BEACACDEDCACDE".toList) blankFinishDefectRows2 (decodePairs "BEACACDEDCACDE".toList) = true := by decide +kernel
def blankFinishDefectRows3 : List Row := [
  row false true "EB",
  row false false "EBCCDE",
  row false true "DEBCEBDBCCEB",
  row true false "CCCDDBCCACDECDDCDE",
  row false true "BCBCEBEDDBCCBDDBCCEB",
  row true false "BEACACDEDCACDE"]
theorem blankFinishDefectRows3_checked : rightChainCheck 200 (decodePairs "".toList) blankFinishDefectRows3 (decodePairs "BEACACDEDCACDE".toList) = true := by decide +kernel
theorem blankFinishDefect (a : Nat) (b : Nat) (tail : List Bool) :
    RScript blankFinishDefectWord (rep (bits "010101") a ++ bits "010010" ++ rep (bits "101010") b ++ bits "101000" ++ tail) (rep (bits "101010") a ++ bits "101010" ++ rep (bits "010101") b ++ bits "010101" ++ tail) := by
  have h0 := RScript.nil tail
  have h1 := rightChain_sound 200 blankFinishDefectRows3 (decodePairs "".toList) (decodePairs "BEACACDEDCACDE".toList) blankFinishDefectRows3_checked h0
  rw [beforeRows_tail blankFinishDefectRows3,afterRows_tail blankFinishDefectRows3] at h1
  rw [show beforeRows blankFinishDefectRows3 [] = bits "101000" by rfl,show afterRows blankFinishDefectRows3 [] = bits "010101" by rfl] at h1
  have h2 := rightChain_repeat 200 blankFinishDefectRows2 (decodePairs "BEACACDEDCACDE".toList) blankFinishDefectRows2_checked b h1
  rw [show beforeRows blankFinishDefectRows2 [] = bits "101010" by rfl,show afterRows blankFinishDefectRows2 [] = bits "010101" by rfl] at h2
  have h3 := rightChain_sound 200 blankFinishDefectRows1 (decodePairs "BEACACDEDCACDE".toList) (decodePairs "BCBCEBEDDBCCBDDBCCEB".toList) blankFinishDefectRows1_checked h2
  rw [beforeRows_tail blankFinishDefectRows1,afterRows_tail blankFinishDefectRows1] at h3
  rw [show beforeRows blankFinishDefectRows1 [] = bits "010010" by rfl,show afterRows blankFinishDefectRows1 [] = bits "101010" by rfl] at h3
  have h4 := rightChain_repeat 200 blankFinishDefectRows0 (decodePairs "BCBCEBEDDBCCBDDBCCEB".toList) blankFinishDefectRows0_checked a h3
  rw [show beforeRows blankFinishDefectRows0 [] = bits "010101" by rfl,show afterRows blankFinishDefectRows0 [] = bits "101010" by rfl] at h4
  simpa only [blankFinishDefectWord,List.append_assoc] using h4

#print axioms blankFinishDefect

end BB6.Agent6H1142.Interaction
