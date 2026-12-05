import SweepPumping
namespace BB6.Agent32Raw30OneREOneRDR49
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨false,true,1⟩)
  | 5,true => none
  | _,_ => none
def F : List Bool := [true,true,false,true,true,false,true,true,true,true,false,false,true,true]
def K : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,false,true,true]
def A : List Bool := [false,true,false]
def B : List Bool := [true,true,false,true,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]
def J : List Bool := [true,true,false,true,true,true,false,true,false,true,true,false,true]
def s0 : List Bool := [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true]
def s1 : List Bool := [false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true]
def s2 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true]
def s3 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true]
def s4 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true]
def s5 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true]
def s6 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true]
def s7 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
def s8 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true]
def s9 : List Bool := K++s0

theorem enter (L : List Bool) :
    run0 table 50 ⟨3,F++L,[]⟩ = some ⟨3,L,A++J⟩ := by rfl
theorem leftPacket (L R : List Bool) :
    run0 table 54 ⟨3,K++L,R⟩ = some ⟨3,L,(A++B)++R⟩ := by rfl
theorem rightPacket (L R : List Bool) :
    run0 table 126 ⟨4,[false]++L,(B++A)++R⟩ = some ⟨4,[false]++K++L,R⟩ := by rfl
theorem finish (L : List Bool) :
    run0 table 61 ⟨4,[false]++L,J⟩ = some ⟨3,F++L,[]⟩ := by rfl
theorem rotatePackets (n : Nat) :
    rep (A++B) n ++ A = A ++ rep (B++A) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc] at *
    rw [ih]

def C (n : Nat) (s : List Bool) : Z0 := ⟨3,F++rep K n++s,[]⟩
theorem phase (n m : Nat) (s s' : List Bool)
    (mid : ∀ R : List Bool, run0 table m ⟨3,s,A++R⟩ = some ⟨4,[false]++s',R⟩) :
    run0 table (180*n+111+m) (C n s) = some (C n s') := by
  have h1 := enter (rep K n++s)
  have h2 := sweepL table 3 [] [] K (A++B) 54 leftPacket n s (A++J)
  have h3 := mid (rep (B++A) n++J)
  have h4 := sweepR table 4 [false] [] (B++A) K 126 rightPacket n s' J
  have h5 := finish (rep K n++s')
  simp only [List.nil_append] at h2 h4
  rw [← List.append_assoc, rotatePackets] at h2
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  have h := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show 180*n+111+m=50+54*n+m+126*n+61 by omega]
  simpa only [C,List.append_assoc] using h

theorem mid0 (R : List Bool) :
    run0 table 77 ⟨3,s0,A++R⟩ = some ⟨4,[false]++s1,R⟩ := by rfl

theorem mid1 (R : List Bool) :
    run0 table 113 ⟨3,s1,A++R⟩ = some ⟨4,[false]++s2,R⟩ := by rfl

theorem mid2 (R : List Bool) :
    run0 table 225 ⟨3,s2,A++R⟩ = some ⟨4,[false]++s3,R⟩ := by rfl

theorem mid3 (R : List Bool) :
    run0 table 239 ⟨3,s3,A++R⟩ = some ⟨4,[false]++s4,R⟩ := by rfl

theorem mid4 (R : List Bool) :
    run0 table 111 ⟨3,s4,A++R⟩ = some ⟨4,[false]++s5,R⟩ := by rfl

theorem mid5 (R : List Bool) :
    run0 table 149 ⟨3,s5,A++R⟩ = some ⟨4,[false]++s6,R⟩ := by rfl

theorem mid6 (R : List Bool) :
    run0 table 185 ⟨3,s6,A++R⟩ = some ⟨4,[false]++s7,R⟩ := by rfl

theorem mid7 (R : List Bool) :
    run0 table 291 ⟨3,s7,A++R⟩ = some ⟨4,[false]++s8,R⟩ := by rfl

theorem mid8 (R : List Bool) :
    run0 table 245 ⟨3,s8,A++R⟩ = some ⟨4,[false]++s9,R⟩ := by rfl

def family (n : Nat) : Z0 := C n s0
def cost (n : Nat) : Nat := 2634+1620*n
theorem seed : run0 table 1140 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have h0 := phase n 77 s0 s1 mid0
  have h1 := phase n 113 s1 s2 mid1
  have h2 := phase n 225 s2 s3 mid2
  have h3 := phase n 239 s3 s4 mid3
  have h4 := phase n 111 s4 s5 mid4
  have h5 := phase n 149 s5 s6 mid5
  have h6 := phase n 185 s6 s7 mid6
  have h7 := phase n 291 s7 s8 mid7
  have h8 := phase n 245 s8 s9 mid8
  have h := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0) h1) h2) h3) h4) h5) h6) h7) h8
  unfold cost family
  rw [show 2634+1620*n=(180*n+111+77)+(180*n+111+113)+(180*n+111+225)+(180*n+111+239)+(180*n+111+111)+(180*n+111+149)+(180*n+111+185)+(180*n+111+291)+(180*n+111+245) by omega]
  have hEq : C n s9 = C (n+1) s0 := by
    simp only [C,s9,rep,List.append_assoc]
    rw [← List.append_assoc (rep K n) K s0, rep_snoc]
    simp only [List.append_assoc]
  rw [← hEq]
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 1140 cost seed (by intro n; unfold cost; omega) growth m hm

#print axioms phase
#print axioms growth
#print axioms never
end BB6.Agent32Raw30OneREOneRDR49
