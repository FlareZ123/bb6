import SweepPumping
namespace BB6.Agent32Raw30OneREOneRDR41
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
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => none
  | 5,true => some (some ⟨false,false,4⟩)
  | _,_ => none
def F : List Bool := [true,true,false,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,false,true,true,false,false,true,true]
def K : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,false,true,true,false,false,true,true]
def A : List Bool := [false,true,false]
def B : List Bool := [true,true,false,true,true,true,false,true,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]
def J : List Bool := [true,true,false,true,true,true,false,true,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true]
def s0 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true]
def s1 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true]
def s2 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true]
def s3 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true]
def s4 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true]
def s5 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true]
def s6 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true]
def s7 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true]
def s8 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true]
def s9 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
def s10 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true]
def s11 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
def s12 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,false,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true]
def s13 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true]
def s14 : List Bool := [false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true]
def s15 : List Bool := K++s0

theorem enter (L : List Bool) :
    run0 table 104 ⟨3,F++L,[]⟩ = some ⟨3,L,A++J⟩ := by rfl
theorem leftPacket (L R : List Bool) :
    run0 table 108 ⟨3,K++L,R⟩ = some ⟨3,L,(A++B)++R⟩ := by rfl
theorem rightPacket (L R : List Bool) :
    run0 table 252 ⟨4,[false]++L,(B++A)++R⟩ = some ⟨4,[false]++K++L,R⟩ := by rfl
theorem finish (L : List Bool) :
    run0 table 187 ⟨4,[false]++L,J⟩ = some ⟨3,F++L,[]⟩ := by rfl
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
    run0 table (360*n+291+m) (C n s) = some (C n s') := by
  have h1 := enter (rep K n++s)
  have h2 := sweepL table 3 [] [] K (A++B) 108 leftPacket n s (A++J)
  have h3 := mid (rep (B++A) n++J)
  have h4 := sweepR table 4 [false] [] (B++A) K 252 rightPacket n s' J
  have h5 := finish (rep K n++s')
  simp only [List.nil_append] at h2 h4
  rw [← List.append_assoc, rotatePackets] at h2
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  have h := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show 360*n+291+m=104+108*n+m+252*n+187 by omega]
  simpa only [C,List.append_assoc] using h

theorem mid0 (R : List Bool) :
    run0 table 295 ⟨3,s0,A++R⟩ = some ⟨4,[false]++s1,R⟩ := by rfl

theorem mid1 (R : List Bool) :
    run0 table 359 ⟨3,s1,A++R⟩ = some ⟨4,[false]++s2,R⟩ := by rfl

theorem mid2 (R : List Bool) :
    run0 table 323 ⟨3,s2,A++R⟩ = some ⟨4,[false]++s3,R⟩ := by rfl

theorem mid3 (R : List Bool) :
    run0 table 147 ⟨3,s3,A++R⟩ = some ⟨4,[false]++s4,R⟩ := by rfl

theorem mid4 (R : List Bool) :
    run0 table 185 ⟨3,s4,A++R⟩ = some ⟨4,[false]++s5,R⟩ := by rfl

theorem mid5 (R : List Bool) :
    run0 table 221 ⟨3,s5,A++R⟩ = some ⟨4,[false]++s6,R⟩ := by rfl

theorem mid6 (R : List Bool) :
    run0 table 257 ⟨3,s6,A++R⟩ = some ⟨4,[false]++s7,R⟩ := by rfl

theorem mid7 (R : List Bool) :
    run0 table 293 ⟨3,s7,A++R⟩ = some ⟨4,[false]++s8,R⟩ := by rfl

theorem mid8 (R : List Bool) :
    run0 table 329 ⟨3,s8,A++R⟩ = some ⟨4,[false]++s9,R⟩ := by rfl

theorem mid9 (R : List Bool) :
    run0 table 409 ⟨3,s9,A++R⟩ = some ⟨4,[false]++s10,R⟩ := by rfl

theorem mid10 (R : List Bool) :
    run0 table 389 ⟨3,s10,A++R⟩ = some ⟨4,[false]++s11,R⟩ := by rfl

theorem mid11 (R : List Bool) :
    run0 table 471 ⟨3,s11,A++R⟩ = some ⟨4,[false]++s12,R⟩ := by rfl

theorem mid12 (R : List Bool) :
    run0 table 425 ⟨3,s12,A++R⟩ = some ⟨4,[false]++s13,R⟩ := by rfl

theorem mid13 (R : List Bool) :
    run0 table 437 ⟨3,s13,A++R⟩ = some ⟨4,[false]++s14,R⟩ := by rfl

theorem mid14 (R : List Bool) :
    run0 table 473 ⟨3,s14,A++R⟩ = some ⟨4,[false]++s15,R⟩ := by rfl

def family (n : Nat) : Z0 := C n s0
def cost (n : Nat) : Nat := 9378+5400*n
theorem seed : run0 table 4156 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have h0 := phase n 295 s0 s1 mid0
  have h1 := phase n 359 s1 s2 mid1
  have h2 := phase n 323 s2 s3 mid2
  have h3 := phase n 147 s3 s4 mid3
  have h4 := phase n 185 s4 s5 mid4
  have h5 := phase n 221 s5 s6 mid5
  have h6 := phase n 257 s6 s7 mid6
  have h7 := phase n 293 s7 s8 mid7
  have h8 := phase n 329 s8 s9 mid8
  have h9 := phase n 409 s9 s10 mid9
  have h10 := phase n 389 s10 s11 mid10
  have h11 := phase n 471 s11 s12 mid11
  have h12 := phase n 425 s12 s13 mid12
  have h13 := phase n 437 s13 s14 mid13
  have h14 := phase n 473 s14 s15 mid14
  have h := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14
  unfold cost family
  rw [show 9378+5400*n=(360*n+291+295)+(360*n+291+359)+(360*n+291+323)+(360*n+291+147)+(360*n+291+185)+(360*n+291+221)+(360*n+291+257)+(360*n+291+293)+(360*n+291+329)+(360*n+291+409)+(360*n+291+389)+(360*n+291+471)+(360*n+291+425)+(360*n+291+437)+(360*n+291+473) by omega]
  have hEq : C n s15 = C (n+1) s0 := by
    simp only [C,s15,rep,List.append_assoc]
    rw [← List.append_assoc (rep K n) K s0, rep_snoc]
    simp only [List.append_assoc]
  rw [← hEq]
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 4156 cost seed (by intro n; unfold cost; omega) growth m hm

#print axioms phase
#print axioms growth
#print axioms never
end BB6.Agent32Raw30OneREOneRDR41
