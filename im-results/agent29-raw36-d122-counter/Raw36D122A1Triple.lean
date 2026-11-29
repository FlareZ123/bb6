import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent7D122A1Triple
open BB6Coverage BB6Coverage.Agent31Pump
open Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

/-- Exact residual 1RB---_1RC0LB_0RD1LB_0LD1RE_1LC1RF_0RE0RA. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,2⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨false,true,4⟩)
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨3,(w "0011010110110110110110110110")++rep (w "110110110110110110") n++(w "111011101110")++rep (w "1110") n++(w "1"),[]⟩

theorem entry : run0 table 727 ⟨0,[],[]⟩ = some (family 0) := rfl

private theorem shift (a b : List Bool) (n : Nat) :
    a ++ rep (b++a) n = rep (a++b) n ++ a := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep] at *
    calc
      a ++ ((b ++ a) ++ rep (b ++ a) n) = (a ++ b) ++ (a ++ rep (b ++ a) n) := by simp only [List.append_assoc]
      _ = (a ++ b) ++ (rep (a ++ b) n ++ a) := by rw [ih]
      _ = _ := by simp only [List.append_assoc]

private theorem one1 (L R : List Bool) : run0 table 54 ⟨1,(w "0110110110110110110110110")++(w "110110110110110110")++L,(w "00")++R⟩ = some ⟨1,(w "0110110110110110110110110")++L,(w "00")++(w "110110110110110110")++R⟩ := rfl
private theorem one3 (L R : List Bool) : run0 table 10 ⟨1,(w "110111011101110")++(w "1110")++L,[]++R⟩ = some ⟨1,(w "110111011101110")++L,[]++(w "0110")++R⟩ := rfl
private theorem one5 (L R : List Bool) : run0 table 20 ⟨4,(w "1")++L,(w "01100110")++(w "0110")++R⟩ = some ⟨4,(w "1")++(w "1011")++L,(w "01100110")++R⟩ := rfl
private theorem one7 (L R : List Bool) : run0 table 60 ⟨5,(w "110")++L,(w "0110110110110110110110110")++(w "110110110110110110")++R⟩ = some ⟨5,(w "110")++(w "101101101101101101")++L,(w "0110110110110110110110110")++R⟩ := rfl
private theorem one10 (L R : List Bool) : run0 table 54 ⟨1,(w "1101101101101101101101101")++(w "101101101101101101")++L,[]++R⟩ = some ⟨1,(w "1101101101101101101101101")++L,[]++(w "110110110110110110")++R⟩ := rfl
private theorem one12 (L R : List Bool) : run0 table 10 ⟨1,(w "110111011")++(w "1011")++L,[]++R⟩ = some ⟨1,(w "110111011")++L,[]++(w "0110")++R⟩ := rfl
private theorem one14 (L R : List Bool) : run0 table 20 ⟨4,(w "1")++L,(w "01100110")++(w "0110")++R⟩ = some ⟨4,(w "1")++(w "1011")++L,(w "01100110")++R⟩ := rfl
private theorem one16 (L R : List Bool) : run0 table 60 ⟨4,(w "1")++L,(w "0110110110110110110110110")++(w "110110110110110110")++R⟩ = some ⟨4,(w "1")++(w "011011011011011011")++L,(w "0110110110110110110110110")++R⟩ := rfl
private theorem one19 (L R : List Bool) : run0 table 54 ⟨1,(w "1011011011011011011011011")++(w "011011011011011011")++L,(w "0")++R⟩ = some ⟨1,(w "1011011011011011011011011")++L,(w "0")++(w "110110110110110110")++R⟩ := rfl
private theorem one21 (L R : List Bool) : run0 table 10 ⟨1,(w "110111011")++(w "1011")++L,[]++R⟩ = some ⟨1,(w "110111011")++L,[]++(w "0110")++R⟩ := rfl
private theorem one23 (L R : List Bool) : run0 table 20 ⟨2,(w "111010")++L,(w "100110")++(w "0110")++R⟩ = some ⟨2,(w "111010")++(w "1101")++L,(w "100110")++R⟩ := rfl
private theorem one25 (L R : List Bool) : run0 table 60 ⟨4,(w "1")++L,(w "0110110110110110110110110")++(w "110110110110110110")++R⟩ = some ⟨4,(w "1")++(w "011011011011011011")++L,(w "0110110110110110110110110")++R⟩ := rfl

private theorem step0 (n : Nat) : run0 table 21 ⟨3,(w "0011010110110110110110110110")++rep (w "110110110110110110") n++(w "111011101110")++rep (w "1110") n++(w "1"),[]⟩ = some ⟨1,(w "0110110110110110110110110")++rep (w "110110110110110110") n++(w "111011101110")++rep (w "1110") n++(w "1"),(w "00011")⟩ := rfl
private theorem step1 (n : Nat) : run0 table (54*n) ⟨1,(w "0110110110110110110110110")++rep (w "110110110110110110") n++(w "111011101110")++rep (w "1110") n++(w "1"),(w "00011")⟩ = some ⟨1,(w "0110110110110110110110110111011101110")++rep (w "1110") n++(w "1"),(w "00")++rep (w "110110110110110110") n++(w "011")⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 1 (w "0110110110110110110110110") (w "00") (w "110110110110110110") (w "110110110110110110") 54 one1 n ((w "111011101110")++rep (w "1110") n++(w "1")) ((w "011"))
private theorem step2 (n : Nat) : run0 table 70 ⟨1,(w "0110110110110110110110110111011101110")++rep (w "1110") n++(w "1"),(w "00")++rep (w "110110110110110110") n++(w "011")⟩ = some ⟨1,(w "110111011101110")++rep (w "1110") n++(w "1"),(w "110110110110110110110110")++rep (w "110110110110110110") n++(w "011")⟩ := rfl
private theorem step3 (n : Nat) : run0 table (10*n) ⟨1,(w "110111011101110")++rep (w "1110") n++(w "1"),(w "110110110110110110110110")++rep (w "110110110110110110") n++(w "011")⟩ = some ⟨1,(w "1101110111011101"),rep (w "0110") n++(w "110110110110110110110110")++rep (w "110110110110110110") n++(w "011")⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 1 (w "110111011101110") [] (w "1110") (w "0110") 10 one3 n ((w "1")) ((w "110110110110110110110110")++rep (w "110110110110110110") n++(w "011"))
private theorem step4 (n : Nat) : run0 table 104 ⟨1,(w "1101110111011101"),rep (w "0110") n++(w "110110110110110110110110")++rep (w "110110110110110110") n++(w "011")⟩ = some ⟨4,(w "1011011101"),(w "01100110")++rep (w "0110") n++(w "110110110110110110110110")++rep (w "110110110110110110") n++(w "011")⟩ := rfl
private theorem step5 (n : Nat) : run0 table (20*n) ⟨4,(w "1011011101"),(w "01100110")++rep (w "0110") n++(w "110110110110110110110110")++rep (w "110110110110110110") n++(w "011")⟩ = some ⟨4,(w "1")++rep (w "1011") n++(w "011011101"),(w "01100110110110110110110110110110")++rep (w "110110110110110110") n++(w "011")⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 4 (w "1") (w "01100110") (w "0110") (w "1011") 20 one5 n ((w "011011101")) ((w "110110110110110110110110")++rep (w "110110110110110110") n++(w "011"))
private theorem step6 (n : Nat) : run0 table 23 ⟨4,(w "1")++rep (w "1011") n++(w "011011101"),(w "01100110110110110110110110110110")++rep (w "110110110110110110") n++(w "011")⟩ = some ⟨5,(w "11011011")++rep (w "1011") n++(w "011011101"),(w "0110110110110110110110110")++rep (w "110110110110110110") n++(w "011")⟩ := rfl
private theorem step7 (n : Nat) : run0 table (60*n) ⟨5,(w "11011011")++rep (w "1011") n++(w "011011101"),(w "0110110110110110110110110")++rep (w "110110110110110110") n++(w "011")⟩ = some ⟨5,(w "110")++rep (w "101101101101101101") n++(w "11011")++rep (w "1011") n++(w "011011101"),(w "0110110110110110110110110011")⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 5 (w "110") (w "0110110110110110110110110") (w "110110110110110110") (w "101101101101101101") 60 one7 n ((w "11011")++rep (w "1011") n++(w "011011101")) ((w "011"))
private theorem step8 (n : Nat) : run0 table 104 ⟨5,(w "110")++rep (w "101101101101101101") n++(w "11011")++rep (w "1011") n++(w "011011101"),(w "0110110110110110110110110011")⟩ = some ⟨3,(w "00110101101101101101101101101101101")++rep (w "101101101101101101") n++(w "11011")++rep (w "1011") n++(w "011011101"),[]⟩ := rfl
private theorem step9 (n : Nat) : run0 table 46 ⟨3,(w "00110101101101101101101101101101101")++rep (w "101101101101101101") n++(w "11011")++rep (w "1011") n++(w "011011101"),[]⟩ = some ⟨1,(w "1101101101101101101101101")++rep (w "101101101101101101") n++(w "11011")++rep (w "1011") n++(w "011011101"),(w "110110110011")⟩ := rfl
private theorem step10 (n : Nat) : run0 table (54*n) ⟨1,(w "1101101101101101101101101")++rep (w "101101101101101101") n++(w "11011")++rep (w "1011") n++(w "011011101"),(w "110110110011")⟩ = some ⟨1,(w "110110110110110110110110111011")++rep (w "1011") n++(w "011011101"),rep (w "110110110110110110") n++(w "110110110011")⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 1 (w "1101101101101101101101101") [] (w "101101101101101101") (w "110110110110110110") 54 one10 n ((w "11011")++rep (w "1011") n++(w "011011101")) ((w "110110110011"))
private theorem step11 (n : Nat) : run0 table 63 ⟨1,(w "110110110110110110110110111011")++rep (w "1011") n++(w "011011101"),rep (w "110110110110110110") n++(w "110110110011")⟩ = some ⟨1,(w "110111011")++rep (w "1011") n++(w "011011101"),(w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110011")⟩ := rfl
private theorem step12 (n : Nat) : run0 table (10*n) ⟨1,(w "110111011")++rep (w "1011") n++(w "011011101"),(w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110011")⟩ = some ⟨1,(w "110111011011011101"),rep (w "0110") n++(w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110011")⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 1 (w "110111011") [] (w "1011") (w "0110") 10 one12 n ((w "011011101")) ((w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110011"))
private theorem step13 (n : Nat) : run0 table 112 ⟨1,(w "110111011011011101"),rep (w "0110") n++(w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110011")⟩ = some ⟨4,(w "101011011101"),(w "01100110")++rep (w "0110") n++(w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110011")⟩ := rfl
private theorem step14 (n : Nat) : run0 table (20*n) ⟨4,(w "101011011101"),(w "01100110")++rep (w "0110") n++(w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110011")⟩ = some ⟨4,(w "1")++rep (w "1011") n++(w "01011011101"),(w "01100110110110110110110110110")++rep (w "110110110110110110") n++(w "110110110011")⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 4 (w "1") (w "01100110") (w "0110") (w "1011") 20 one14 n ((w "01011011101")) ((w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110011"))
private theorem step15 (n : Nat) : run0 table 20 ⟨4,(w "1")++rep (w "1011") n++(w "01011011101"),(w "01100110110110110110110110110")++rep (w "110110110110110110") n++(w "110110110011")⟩ = some ⟨4,(w "11011")++rep (w "1011") n++(w "01011011101"),(w "0110110110110110110110110")++rep (w "110110110110110110") n++(w "110110110011")⟩ := rfl
private theorem step16 (n : Nat) : run0 table (60*n) ⟨4,(w "11011")++rep (w "1011") n++(w "01011011101"),(w "0110110110110110110110110")++rep (w "110110110110110110") n++(w "110110110011")⟩ = some ⟨4,(w "1")++rep (w "011011011011011011") n++(w "1011")++rep (w "1011") n++(w "01011011101"),(w "0110110110110110110110110110110110011")⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 4 (w "1") (w "0110110110110110110110110") (w "110110110110110110") (w "011011011011011011") 60 one16 n ((w "1011")++rep (w "1011") n++(w "01011011101")) ((w "110110110011"))
private theorem step17 (n : Nat) : run0 table 127 ⟨4,(w "1")++rep (w "011011011011011011") n++(w "1011")++rep (w "1011") n++(w "01011011101"),(w "0110110110110110110110110110110110011")⟩ = some ⟨3,(w "001101011011011011011011011011011011011011")++rep (w "011011011011011011") n++(w "1011")++rep (w "1011") n++(w "01011011101"),[]⟩ := rfl
private theorem step18 (n : Nat) : run0 table 65 ⟨3,(w "001101011011011011011011011011011011011011")++rep (w "011011011011011011") n++(w "1011")++rep (w "1011") n++(w "01011011101"),[]⟩ = some ⟨1,(w "1011011011011011011011011")++rep (w "011011011011011011") n++(w "1011")++rep (w "1011") n++(w "01011011101"),(w "0110110110110110011")⟩ := rfl
private theorem step19 (n : Nat) : run0 table (54*n) ⟨1,(w "1011011011011011011011011")++rep (w "011011011011011011") n++(w "1011")++rep (w "1011") n++(w "01011011101"),(w "0110110110110110011")⟩ = some ⟨1,(w "10110110110110110110110111011")++rep (w "1011") n++(w "01011011101"),(w "0")++rep (w "110110110110110110") n++(w "110110110110110011")⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 1 (w "1011011011011011011011011") (w "0") (w "011011011011011011") (w "110110110110110110") 54 one19 n ((w "1011")++rep (w "1011") n++(w "01011011101")) ((w "110110110110110011"))
private theorem step20 (n : Nat) : run0 table 62 ⟨1,(w "10110110110110110110110111011")++rep (w "1011") n++(w "01011011101"),(w "0")++rep (w "110110110110110110") n++(w "110110110110110011")⟩ = some ⟨1,(w "110111011")++rep (w "1011") n++(w "01011011101"),(w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110110110011")⟩ := rfl
private theorem step21 (n : Nat) : run0 table (10*n) ⟨1,(w "110111011")++rep (w "1011") n++(w "01011011101"),(w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110110110011")⟩ = some ⟨1,(w "11011101101011011101"),rep (w "0110") n++(w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110110110011")⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 1 (w "110111011") [] (w "1011") (w "0110") 10 one21 n ((w "01011011101")) ((w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110110110011"))
private theorem step22 (n : Nat) : run0 table 18 ⟨1,(w "11011101101011011101"),rep (w "0110") n++(w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110110110011")⟩ = some ⟨2,(w "11101011011101"),(w "100110")++rep (w "0110") n++(w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110110110011")⟩ := rfl
private theorem step23 (n : Nat) : run0 table (20*n) ⟨2,(w "11101011011101"),(w "100110")++rep (w "0110") n++(w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110110110011")⟩ = some ⟨2,(w "111010")++rep (w "1101") n++(w "11011101"),(w "100110110110110110110110110")++rep (w "110110110110110110") n++(w "110110110110110011")⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 2 (w "111010") (w "100110") (w "0110") (w "1101") 20 one23 n ((w "11011101")) ((w "110110110110110110110")++rep (w "110110110110110110") n++(w "110110110110110011"))
private theorem step24 (n : Nat) : run0 table 34 ⟨2,(w "111010")++rep (w "1101") n++(w "11011101"),(w "100110110110110110110110110")++rep (w "110110110110110110") n++(w "110110110110110011")⟩ = some ⟨4,(w "11011101")++rep (w "1101") n++(w "11011101"),(w "0110110110110110110110110")++rep (w "110110110110110110") n++(w "110110110110110011")⟩ := rfl
private theorem step25 (n : Nat) : run0 table (60*n) ⟨4,(w "11011101")++rep (w "1101") n++(w "11011101"),(w "0110110110110110110110110")++rep (w "110110110110110110") n++(w "110110110110110011")⟩ = some ⟨4,(w "1")++rep (w "011011011011011011") n++(w "1011101")++rep (w "1101") n++(w "11011101"),(w "0110110110110110110110110110110110110110011")⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 4 (w "1") (w "0110110110110110110110110") (w "110110110110110110") (w "011011011011011011") 60 one25 n ((w "1011101")++rep (w "1101") n++(w "11011101")) ((w "110110110110110011"))
private theorem step26 (n : Nat) : run0 table 147 ⟨4,(w "1")++rep (w "011011011011011011") n++(w "1011101")++rep (w "1101") n++(w "11011101"),(w "0110110110110110110110110110110110110110011")⟩ = some ⟨3,(w "001101011011011011011011011011011011011011011011")++rep (w "011011011011011011") n++(w "1011101")++rep (w "1101") n++(w "11011101"),[]⟩ := rfl
private theorem end_eq (n : Nat) : ⟨3,(w "001101011011011011011011011011011011011011011011")++rep (w "011011011011011011") n++(w "1011101")++rep (w "1101") n++(w "11011101"),[]⟩ = family (n+1) := by
  unfold family
  congr 1
  calc
    _ = (w "0011010110110110110110110110110110110110110110") ++ ((w "11") ++ rep (w "011011011011011011") n) ++ (w "101110") ++ ([true] ++ rep (w "1101") n) ++ (w "11011101") := by simp only [List.append_assoc]; rfl
    _ = (w "0011010110110110110110110110110110110110110110") ++ (rep (w "110110110110110110") n ++ (w "11")) ++ (w "101110") ++ (rep (w "1110") n ++ [true]) ++ (w "11011101") := by rw [show (w "11") ++ rep (w "011011011011011011") n = rep (w "110110110110110110") n ++ (w "11") from shift (w "11") (w "0110110110110110") n, show [true] ++ rep (w "1101") n = rep (w "1110") n ++ [true] from shift [true] (w "110") n]
    _ = (w "0011010110110110110110110110") ++ ((w "110110110110110110") ++ rep (w "110110110110110110") n) ++ (w "11101110") ++ rep (w "1110") n ++ (w "111011101") := by simp only [List.append_assoc]; rfl
    _ = _ := by
      rw [show (w "110110110110110110") ++ rep (w "110110110110110110") n = rep (w "110110110110110110") (n+1) from rfl]
      have h : rep (w "1110") n ++ (w "11101110") = (w "11101110") ++ rep (w "1110") n := by
        induction n with
        | zero => rfl
        | succ n ih => simp only [rep,List.append_assoc]; rw [ih]; rfl
      have h2 : rep (w "1110") n ++ (w "111011101") = (w "11101110") ++ rep (w "1110") n ++ [true] := by
        rw [show (w "111011101") = (w "11101110") ++ [true] by rfl, ← List.append_assoc, h]
      simp only [List.append_assoc]
      rw [h2]
      rfl

theorem growth (n : Nat) : run0 table (1016+432*n) (family n) = some (family (n+1)) := by
  have h0 := step0 n
  have h1 := join0 h0 (step1 n)
  have h2 := join0 h1 (step2 n)
  have h3 := join0 h2 (step3 n)
  have h4 := join0 h3 (step4 n)
  have h5 := join0 h4 (step5 n)
  have h6 := join0 h5 (step6 n)
  have h7 := join0 h6 (step7 n)
  have h8 := join0 h7 (step8 n)
  have h9 := join0 h8 (step9 n)
  have h10 := join0 h9 (step10 n)
  have h11 := join0 h10 (step11 n)
  have h12 := join0 h11 (step12 n)
  have h13 := join0 h12 (step13 n)
  have h14 := join0 h13 (step14 n)
  have h15 := join0 h14 (step15 n)
  have h16 := join0 h15 (step16 n)
  have h17 := join0 h16 (step17 n)
  have h18 := join0 h17 (step18 n)
  have h19 := join0 h18 (step19 n)
  have h20 := join0 h19 (step20 n)
  have h21 := join0 h20 (step21 n)
  have h22 := join0 h21 (step22 n)
  have h23 := join0 h22 (step23 n)
  have h24 := join0 h23 (step24 n)
  have h25 := join0 h24 (step25 n)
  have h26 := join0 h25 (step26 n)
  rw [end_eq n] at h26
  have hcost : 21+54*n+70+10*n+104+20*n+23+60*n+104+46+54*n+63+10*n+112+20*n+20+60*n+127+65+54*n+62+10*n+18+20*n+34+60*n+147 = 1016+432*n := by omega
  rw [hcost] at h26
  exact h26

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 727 (fun n => 1016+432*n) entry (by intro; omega) growth m hm
#print axioms never
end BB6.Agent7D122A1Triple
