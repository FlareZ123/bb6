import SweepPumping
import D1Late
import FARCheck
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6H1381
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay

def p : PartialMachine := FAR.fromCodes [7,1,11,24,14,19,10,13,20,16,23,3]

-- Prefix n identical bits; the left stack contains the head.
def bits (b : Bool) : Nat → List Bool → List Bool
  | 0,L => L
  | n+1,L => b :: bits b n L
abbrev O := bits true
abbrev Zs := bits false

theorem bits_add (b : Bool) (n m : Nat) (L : List Bool) :
    bits b n (bits b m L) = bits b (n+m) L := by
  induction n with
  | zero => simp only [bits,Nat.zero_add]
  | succ n ih => simp only [bits,ih, Nat.succ_add]

theorem bits_cons (b : Bool) (n : Nat) (L : List Bool) :
    bits b n (b::L) = bits b (n+1) L := bits_add b n 1 L

theorem ocons (n : Nat) (L : List Bool) : O n (true::L) = O (n+1) L := bits_cons true n L
theorem zcons (n : Nat) (L : List Bool) : Zs n (false::L) = Zs (n+1) L := bits_cons false n L
theorem oadd (n m : Nat) (L : List Bool) : O n (O m L) = O (n+m) L := bits_add true n m L
theorem zadd (n m : Nat) (L : List Bool) : Zs n (Zs m L) = Zs (n+m) L := bits_add false n m L

abbrev C (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,L,R⟩
abbrev B (L R : List Bool) : Z0 := C 1 (R.headD false :: L) R.tail

def Reach (a b : Z0) (lo : Nat := 0) : Prop := ∃ n, lo ≤ n ∧ run0 p n a = some b

theorem trans {a b c : Z0} {u v : Nat} (h : Reach a b u) (g : Reach b c v) : Reach a c (u+v) := by
  obtain ⟨n,hn,hp⟩ := h
  obtain ⟨k,hk,hq⟩ := g
  exact ⟨n+k,by omega,join0 hp hq⟩

theorem weaken {a b : Z0} {u v : Nat} (h : Reach a b u) (hv : v ≤ u) : Reach a b v := by
  obtain ⟨n,hn,hr⟩ := h
  exact ⟨n,by omega,hr⟩

-- D1 erases a rightward run, ending at the explicit zero delimiter.
theorem dclear (n : Nat) (L R : List Bool) :
    run0 p (n+1) (C 3 (true::L) (O n (false::R))) =
      some (C 3 (false::Zs (n+1) L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 : run0 p 1 (C 3 (true::L) (O (n+1) (false::R))) =
        some (C 3 (true::false::L) (O n (false::R))) := rfl
    have h2 := ih (false::L)
    have h := join0 h1 h2
    rw [zcons] at h
    simpa only [Nat.add_comm 1 (n+1)] using h

-- C0,D0 fill a pair, transferring it to the right stack.
theorem cfill (n : Nat) (L R : List Bool) :
    run0 p (2*n) (C 2 (Zs (2*n) L) R) = some (C 2 L (O (2*n) R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 : run0 p 2 (C 2 (Zs (2*(n+1)) L) R) =
        some (C 2 (Zs (2*n) L) (true::true::R)) := by
      rw [show 2*(n+1) = 2*n+1+1 by omega]
      rfl
    have h2 := ih (true::true::R)
    have h := join0 h1 h2
    rw [ocons,ocons] at h
    simpa only [show 2*(n+1)=2*n+1+1 by omega, show 2+2*n=2*n+1+1 by omega] using h

-- E1 clears the consecutive ones to the left.
theorem eclear (n : Nat) (L R : List Bool) :
    run0 p n (C 4 (O n L) R) = some (C 4 L (Zs n R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 : run0 p 1 (C 4 (O (n+1) L) R) = some (C 4 (O n L) (false::R)) := rfl
    have h2 := ih (false::R)
    have h := join0 h1 h2
    rw [zcons] at h
    simpa only [Nat.add_comm 1 n] using h

-- F0 fills a rightward zero run up to a one delimiter.
theorem ffill (n : Nat) (L R : List Bool) :
    run0 p (n+1) (C 5 (false::L) (Zs n (true::R))) =
      some (C 5 (true::O (n+1) L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 : run0 p 1 (C 5 (false::L) (Zs (n+1) (true::R))) =
        some (C 5 (false::true::L) (Zs n (true::R))) := rfl
    have h2 := ih (true::L)
    have h := join0 h1 h2
    rw [ocons] at h
    simpa only [Nat.add_comm 1 (n+1)] using h

-- A1 clears a rightward one run up to a zero delimiter.
theorem aclear (n : Nat) (L R : List Bool) :
    run0 p (n+1) (C 0 (true::L) (O n (false::R))) =
      some (C 0 (false::Zs (n+1) L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 : run0 p 1 (C 0 (true::L) (O (n+1) (false::R))) =
        some (C 0 (true::false::L) (O n (false::R))) := rfl
    have h2 := ih (false::L)
    have h := join0 h1 h2
    rw [zcons] at h
    simpa only [Nat.add_comm 1 (n+1)] using h

-- B scan: two zeros, an even run of ones, a zero delimiter. The E sweep
-- leaves F just beyond the left gap. l is the number of old left ones.
theorem bscan (l a : Nat) (L W : List Bool) (hl : 0 < l) :
    run0 p (4*a+l+10) (B (O l (false::L)) (Zs 2 (O (2*a) (false::W)))) =
      some (C 5 L (Zs (l+2) (O (2*a+2) W))) := by
  have h1 : run0 p 2 (B (O l (false::L)) (Zs 2 (O (2*a) (false::W)))) =
      some (C 3 (true::O l (false::L)) (O (2*a+1) (false::W))) := rfl
  have h2 := dclear (2*a+1) (O l (false::L)) W
  have h3 : run0 p 1 (C 3 (false::Zs (2*a+1+1) (O l (false::L))) W) =
      some (C 2 (Zs (2*a+2) (O l (false::L))) (true::W)) := by rfl
  have h4 := cfill (a+1) (O l (false::L)) (true::W)
  rw [show 2*(a+1)=2*a+2 by omega] at h4
  rw [ocons] at h4
  have h5 : run0 p 2 (C 2 (O l (false::L)) (O (2*a+2+1) W)) =
      some (C 4 (O l (false::L)) (false::O (2*a+2) W)) := by
    cases l with
    | zero => omega
    | succ l => rfl
  have h6 := eclear l (false::L) (false::O (2*a+2) W)
  have h7 : run0 p 1 (C 4 (false::L) (Zs l (false::O (2*a+2) W))) =
      some (C 5 L (Zs (l+2) (O (2*a+2) W))) := by
    rw [zcons]
    rfl
  have h := join0 (join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6) h7
  simpa only [show 2+(2*a+1+1)+1+(2*a+2)+2+l+1=4*a+l+10 by omega] using h

-- The two outcomes of one B return, depending on the cell beyond the gap.
theorem bpop (l a : Nat) (L W : List Bool) (hl : 0 < l) :
    run0 p (4*a+l+12) (B (O l (false::true::L)) (Zs 2 (O (2*a) (false::W)))) =
      some (B (true::true::L) (Zs (l+1) (O (2*a+2) W))) := by
  have h1 := bscan l a (true::L) W hl
  have h2 : run0 p 2 (C 5 (true::L) (Zs (l+2) (O (2*a+2) W))) =
      some (B (true::true::L) (Zs (l+1) (O (2*a+2) W))) := by rfl
  simpa only [show 4*a+l+10+2=4*a+l+12 by omega] using join0 h1 h2

theorem bpush (l a s : Nat) (L W : List Bool) (hl : 0 < l) :
    run0 p (6*a+2*l+s+16) (B (O l (false::false::L))
      (Zs 2 (O (2*a) (false::O s (false::W))))) =
      some (B (true::Zs (2*a+s+1) (O (l+4) L)) W) := by
  have h1 := bscan l a (false::L) (O s (false::W)) hl
  rw [oadd,show 2*a+2+s=2*a+s+1+1 by omega] at h1
  have h2 := ffill (l+2) L (O (2*a+s+1) (false::W))
  have h3 : run0 p 1 (C 5 (true::O (l+2+1) L) (O (2*a+s+1) (false::W))) =
      some (C 0 (true::O (l+4) L) (O (2*a+s) (false::W))) := rfl
  have h4 := aclear (2*a+s) (O (l+4) L) W
  have h5 : run0 p 1 (C 0 (false::Zs (2*a+s+1) (O (l+4) L)) W) =
      some (B (true::Zs (2*a+s+1) (O (l+4) L)) W) := rfl
  have h := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  simpa only [show 4*a+l+10+(l+2+1)+1+(2*a+s+1)+1=6*a+2*l+s+16 by omega] using h

-- The first two returns of both three-return macros. The two old left
-- zeros are consumed; the remaining left tail is untouched.
theorem prep (l a : Nat) (L W : List Bool) (hl : 0 < l) :
    run0 p (2*l+29) (B (O l (false::false::L)) (Zs 7 (O (2*a) (false::W)))) =
      some (B (O (l+5) L) (Zs 2 (O (2*a+2) (false::W)))) := by
  have h1 := bpush l 0 0 L (Zs 3 (O (2*a) (false::W))) hl
  have h2 := bpop 1 0 (O (l+3) L) (O (2*a) (false::W)) (by decide)
  rw [oadd,show 2*0+2+2*a=2*a+2 by omega] at h2
  have h := join0 h1 h2
  rw [show 6*0+2*l+0+16+(4*0+1+12)=2*l+29 by omega] at h
  exact h

theorem gbase (l a b : Nat) (L W : List Bool) (hl : 0 < l) :
    run0 p (4*l+6*a+2*b+61)
      (B (O l (Zs 4 L)) (Zs 7 (O (2*a) (false::O (2*b) (false::W))))) =
      some (B (true::Zs (3+2*a+2*b) (O (l+9) L)) W) := by
  have h1 := prep l a (false::false::L) (O (2*b) (false::W)) hl
  have h2 := bpush (l+5) (a+1) (2*b) L W (by omega)
  rw [show 2*(a+1)=2*a+2 by omega,show 2*a+2+2*b+1=3+2*a+2*b by omega] at h2
  have h := join0 h1 h2
  rw [show 2*l+29+(6*(a+1)+2*(l+5)+2*b+16)=4*l+6*a+2*b+61 by omega] at h
  exact h

theorem pbase (l a : Nat) (L W : List Bool) (hl : 0 < l) :
    run0 p (3*l+4*a+50)
      (B (O l (Zs 3 (true::L))) (Zs 7 (O (2*a) (false::W)))) =
      some (B (true::true::L) (Zs (l+6) (O (4+2*a) W))) := by
  have h1 := prep l a (false::true::L) W hl
  have h2 := bpop (l+5) (a+1) L W (by omega)
  rw [show 2*(a+1)=2*a+2 by omega,show 2*a+2+2=4+2*a by omega] at h2
  have h := join0 h1 h2
  rw [show 2*l+29+(4*(a+1)+(l+5)+12)=3*l+4*a+50 by omega] at h
  exact h

-- G/P are the growing-gap and popping-gap macros. They are quantified over
-- arbitrary untouched tails, not just over the observed blank orbit.
def G (m n : Nat) : Prop := ∀ (l a b : Nat) (L W : List Bool), 0 < l →
  Reach (B (O l (Zs (4*m) L)) (Zs (10*m-3) (O (2*a) (false::O (2*b) (false::W)))))
    (B (true::Zs (4*m-1+2*a+2*b) (O (l+10*m-1) L)) W) n

def P (m n : Nat) : Prop := ∀ (l a : Nat) (L W : List Bool), 0 < l →
  Reach (B (O l (Zs (4*m-1) (true::L))) (Zs (10*m-3) (O (2*a) (false::W))))
    (B (true::true::L) (Zs (l+10*m-4) (O (4*m+2*a) W))) n

theorem G1 : G 1 1 := by
  intro l a b L W hl
  exact ⟨4*l+6*a+2*b+61,by omega,gbase l a b L W hl⟩

theorem P1 : P 1 1 := by
  intro l a L W hl
  refine ⟨3*l+4*a+50,by omega,?_⟩
  have h := pbase l a L W hl
  change run0 p (3*l+4*a+50) (B (O l (Zs 3 (true::L))) (Zs 7 (O (2*a) (false::W)))) =
      some (B (true::true::L) (Zs (l+10*1-4) (O (4+2*a) W)))
  rw [show l+10*1-4=l+6 by omega]
  exact h

-- First G_m and then P_m. The generated right run of 4m ones is
-- adjacent to the original suffix, which is the key to the doubling.
theorem doublePrep (m n : Nat) (hm : 0 < m) (hg : G m n) (hp : P m n)
    (l : Nat) (L W : List Bool) (hl : 0 < l) :
    Reach (B (O l (Zs (4*m) L)) (Zs (20*m-3) W))
      (B (O (l+10*m) L) (Zs (10*m-3) (O (4*m) W))) (n+n) := by
  have h1 := hg l 0 0 L (Zs (10*m-2) W) hl
  have h1' : Reach (B (O l (Zs (4*m) L)) (Zs (20*m-3) W))
      (B (true::Zs (4*m-1) (true::O (l+10*m-2) L)) (Zs (10*m-2) W)) n := by
    change Reach (B (O l (Zs (4*m) L)) (Zs (10*m-3) (false::false::Zs (10*m-2) W)))
      (B (true::Zs (4*m-1) (O (l+10*m-1) L)) (Zs (10*m-2) W)) n at h1
    rw [zcons,zcons,zadd,show 10*m-3+1+1+(10*m-2)=20*m-3 by omega,
      show l+10*m-1=(l+10*m-2)+1 by omega] at h1
    exact h1
  have h2 := hp 1 0 (O (l+10*m-2) L) W (by decide)
  change Reach (B (true::Zs (4*m-1) (true::O (l+10*m-2) L)) (Zs (10*m-3) (false::W)))
    (B (true::true::O (l+10*m-2) L) (Zs (1+10*m-4) (O (4*m) W))) n at h2
  rw [zcons,show 10*m-3+1=10*m-2 by omega,show 1+10*m-4=10*m-3 by omega] at h2
  have h := trans h1' h2
  rw [show l+10*m=(l+10*m-2)+1+1 by omega]
  exact h

theorem Gdouble (m n : Nat) (hm : 0 < m) (hg : G m n) (hp : P m n) : G (2*m) (n+n+n) := by
  intro l a b L W hl
  have h1 := doublePrep m n hm hg hp l (Zs (4*m) L) (O (2*a) (false::O (2*b) (false::W))) hl
  rw [zadd,oadd,show 4*m+4*m=4*(2*m) by omega,show 20*m-3=10*(2*m)-3 by omega,
    show 4*m+2*a=2*(2*m+a) by omega] at h1
  have h2 := hg (l+10*m) (2*m+a) b L W (by omega)
  have h := trans h1 h2
  rw [show l+10*m+10*m-1=l+10*(2*m)-1 by omega,
    show 4*m-1+2*(2*m+a)+2*b=4*(2*m)-1+2*a+2*b by omega] at h
  exact h

theorem Pdouble (m n : Nat) (hm : 0 < m) (hg : G m n) (hp : P m n) : P (2*m) (n+n+n) := by
  intro l a L W hl
  have h1 := doublePrep m n hm hg hp l (Zs (4*m-1) (true::L)) (O (2*a) (false::W)) hl
  rw [zadd,oadd,show 4*m+(4*m-1)=4*(2*m)-1 by omega,show 20*m-3=10*(2*m)-3 by omega,
    show 4*m+2*a=2*(2*m+a) by omega] at h1
  have h2 := hp (l+10*m) (2*m+a) L W (by omega)
  have h := trans h1 h2
  rw [show l+10*m+10*m-4=l+10*(2*m)-4 by omega,
    show 4*m+2*(2*m+a)=4*(2*m)+2*a by omega] at h
  exact h

theorem all (k : Nat) : G (2^k) (3^k) ∧ P (2^k) (3^k) := by
  induction k with
  | zero => exact ⟨G1,P1⟩
  | succ k ih =>
    have hm : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    have g := Gdouble (2^k) (3^k) hm ih.1 ih.2
    have p := Pdouble (2^k) (3^k) hm ih.1 ih.2
    rw [Nat.pow_succ, Nat.pow_succ]
    rw [show 2^k*2=2*2^k by omega,show 3^k*3=3^k+3^k+3^k by omega]
    exact ⟨g,p⟩

-- A padded list of zeros represents the exact same original blank tape.
theorem zeros_getD (n i : Nat) : (Zs n []).getD i false = false := by
  induction n generalizing i with
  | zero => simp [Zs,bits,List.getD]
  | succ n ih =>
    cases i <;> simp [Zs,bits,List.getD] at *
    exact ih _

def paddedStart (k : Nat) : Agent50Zipper.Z :=
  ⟨0,0,Zs (4*2^k+1) [],Zs (10*2^k-1) []⟩

theorem padded_embed (k : Nat) : Agent50Zipper.embed (paddedStart k) = blank := by
  unfold Agent50Zipper.embed paddedStart blank
  congr 1
  funext x
  simp only [Agent50Zipper.atCell]
  split <;> exact zeros_getD _ _

theorem arbitrary (k : Nat) : ∃ n z, 3^k ≤ n ∧
    run0 p n (project (paddedStart k)) = some z := by
  let m := (2:Nat)^k
  have hm : 0 < m := Nat.pow_pos (by decide)
  have g := (all k).1 1 0 0 [] [] (by decide)
  change Reach (B (O 1 (Zs (4*m) [])) (Zs (10*m-3) (false::false::[])))
    (B (true::Zs (4*m-1) (O (1+10*m-1) [])) []) (3^k) at g
  obtain ⟨n,hn,hr⟩ := g
  have h0 : run0 p 1 (project (paddedStart k)) =
      some (B (O 1 (Zs (4*m) [])) (Zs (10*m-3) (false::false::[]))) := by
    unfold paddedStart project
    change run0 p 1 (C 0 (Zs (4*m+1) []) (Zs (10*m-1) [])) = _
    rw [zcons,zcons,show 10*m-3+1+1=10*m-1 by omega]
    rfl
  exact ⟨1+n,_,by omega,join0 h0 hr⟩

theorem pow_lower (k : Nat) : k ≤ 3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 0 < (3:Nat)^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,z,ht,hr⟩ := arbitrary n
  have hnt : n ≤ t := Nat.le_trans (pow_lower n) ht
  have hz : (zrun p t (paddedStart n)).map project = some z :=
    (run_project p t (paddedStart n)).trans hr
  cases h : zrun p t (paddedStart n) with
  | none => simp [h] at hz
  | some u =>
    have H := zrun_sound p m hm t (paddedStart n) u h
    rw [padded_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n blank).bind (run m (t-n)) = some (Agent50Zipper.embed u) at H
    cases he : run m n blank with
    | none =>
      rw [he] at H
      contradiction
    | some c => rfl

theorem cover (Bnd : Nat) : Cover (WeightedBound Bnd) p :=
  .leaf p (fun m hm => weighted_never Bnd m (never m hm))

#print axioms gbase
#print axioms pbase
#print axioms all
#print axioms arbitrary
#print axioms never
#print axioms cover
end BB6.Agent6H1381
