import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneREZeroLBR2
open BB6Coverage BB6Coverage.Agent31Pump

def tab : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨false,false,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨false,true,4⟩)
  | _,_ => none

def table : PartialMachine := tab
def P : List Bool := [false,true]
def Q : List Bool := [false,false]
def z5 : List Bool := [false,false,false,false,false]
def z6 : List Bool := false::z5
def W (n : Nat) : List Bool := true::true::(rep P n ++ z6)
def V (n : Nat) : List Bool := true :: (rep P (n+1) ++ z6)
def R0 : List Bool := [true,true] ++ z5
def B0 (L R : List Bool) : Z0 := ⟨1,false::L,R⟩
def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def D (L R : List Bool) : Z0 := ⟨3,L,R⟩
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def cost : Nat → Nat
  | 0 => 30
  | n+1 => 2*cost n+2*n+20

theorem rep_snoc (p : List Bool) (n : Nat) : rep p n ++ p = rep p (n+1) := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,List.append_assoc,ih]

theorem wv (n : Nat) : W (n+1) = true::V n := rfl
theorem vstep (n : Nat) : V (n+1) = true::false::V n := rfl

theorem enter (L R : List Bool) :
  run0 tab 2 (B0 L (true::true::R)) = some (E (true::true::true::L) R) := rfl

theorem scanStep (L R : List Bool) :
  run0 tab 2 (E (true::L) (P++R)) = some (E (true::false::false::L) R) := rfl

theorem scan (n : Nat) (L : List Bool) :
  run0 tab (2*n+3) (E (true::L) (rep P n++z6)) = some (B (rep Q (n+1)++L) z5) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (scanStep L (rep P n++z6)) (ih (Q++L))
    have ha : rep Q (n+1) ++ (Q++L) = rep Q (n+2) ++ L := by
      rw [← List.append_assoc,rep_snoc]
    rw [ha] at h
    simpa only [rep,List.append_assoc,show 2+(2*n+3)=2*(n+1)+3 by omega] using h

theorem bridge (L : List Bool) : run0 tab 10 (B (Q++L) z5) = some (B L R0) := rfl

theorem prepare (n : Nat) (L : List Bool) :
    run0 tab (2*n+15) (B0 L (W n)) = some (B (rep Q n++(true::true::L)) R0) := by
  have h1 := enter L (rep P n++z6)
  have h2 := scan n (true::true::L)
  have h3 := bridge (rep Q n++true::true::L)
  have h12 := join0 h1 h2
  have h12' : run0 tab (2+(2*n+3)) (B0 L (W n)) = some (B (Q++(rep Q n++true::true::L)) z5) := by
    simpa only [W,List.append_assoc,rep] using h12
  have h := join0 h12' h3
  simpa only [List.append_assoc,show 2+(2*n+3)+10=2*n+15 by omega] using h

theorem finish (L R : List Bool) :
  run0 tab 2 (D (true::true::L) R) = some (D L (true::false::R)) := rfl

theorem bounce (L R : List Bool) : run0 tab 1 (D (false::false::L) R) = some (B0 L (true::R)) := rfl

theorem growAux (n : Nat) (L : List Bool) :
    run0 tab (cost n) (B (rep Q (n+1)++L) R0) = some (D L (V n)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (Q++L)
    have ha : rep Q (n+1) ++ (Q++L) = rep Q (n+2) ++ L := by rw [← List.append_assoc,rep_snoc]
    rw [ha] at h1
    have h2 := bounce L (V n)
    have h3 := prepare (n+1) L
    rw [wv] at h3
    have h4 := ih (true::true::L)
    have h34 := join0 h3 (by simpa only [List.append_assoc] using h4)
    have h5 := finish L (V n)
    have h := join0 (join0 (join0 h1 h2) h34) h5
    rw [vstep,cost]
    simpa only [show cost n+1+(2*(n+1)+15+cost n)+2=2*cost n+2*n+20 by omega] using h

theorem inner (n : Nat) (L : List Bool) :
    run0 tab (2*(n+1)+17+cost n) (B0 L (W (n+1))) = some (D L (V (n+1))) := by
  have h1 := prepare (n+1) L
  have h2 := growAux n (true::true::L)
  have h3 := finish L (V n)
  have h := join0 (join0 h1 (by simpa only [List.append_assoc] using h2)) h3
  simpa only [vstep,show 2*(n+1)+15+cost n+2=2*(n+1)+17+cost n by omega] using h

def Sec (n : Nat) : Z0 := B [] (W (n+1))
def epoch (n : Nat) := 2*(n+1)+18+cost n

theorem seed : run0 tab 50 ⟨0,[],[]⟩ = some (Sec 0) := rfl

theorem growth (n : Nat) : run0 tab (epoch n) (Sec n) = some (Sec (n+1)) := by
  have h := inner n []
  have he : run0 tab (2*(n+1)+17+cost n) (Sec n) = some (D [] (V (n+1))) := by
    have hh : 2*(n+1)+17+cost n = (2*(n+1)+16+cost n)+1 := by omega
    rw [hh] at h ⊢
    exact h
  have hf : run0 tab 1 (D [] (V (n+1))) = some (Sec (n+1)) := rfl
  have hg := join0 he hf
  simpa only [epoch,show 2*(n+1)+17+cost n+1=2*(n+1)+18+cost n by omega] using hg

theorem never (m : Machine) (hm : compatible tab m) : NeverHalts m :=
  never_of_growth tab Sec 50 epoch seed (by intro n; unfold epoch; omega) growth m hm

#print axioms growth
#print axioms seed
#print axioms never
end BB6.Agent32Raw30OneREZeroLBR2
