import Raw45PadZipper
namespace BB6.Agent32Raw30OneREOneLAR60
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent24Raw45Pad
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

inductive K where | a | c | b | e | f
  deriving DecidableEq, Repr
abbrev W := List (K × Nat)
def a : K × Nat := (.a,0)
def b : K × Nat := (.b,0)
def c : K × Nat := (.c,0)
def e : K × Nat := (.e,0)
def f : K × Nat := (.f,0)
def mapHead (F : K → Nat → Nat) : W → W
  | [] => []
  | (k,n)::w => (k,F k n)::w
def upAll : W → W := mapHead (fun _ n => n+1)
def upEF : W → W := mapHead (fun k n => match k with | .e | .f => n+1 | _ => n)
def upF : W → W := mapHead (fun k n => match k with | .f => n+1 | _ => n)
def downE : W → W := mapHead (fun k n => match k with | .e => n-1 | _ => n)
def downEF : W → W := mapHead (fun k n => match k with | .e | .f => n-1 | _ => n)
def downF : W → W := mapHead (fun k n => match k with | .f => n-1 | _ => n)
theorem mapHead_length (F : K → Nat → Nat) (w : W) : (mapHead F w).length = w.length := by
  cases w with
  | nil => rfl
  | cons x w => cases x <;> rfl
def J (w : W) : W :=
  match w with
  | [] => [c,f]
  | (k,n+1)::r => c::f::(k,n)::r
  | (.a,0)::[] => [f]
  | (.a,0)::(.e,0)::r => upAll r
  | (.a,0)::(.f,0)::r => e::J r
  | (.a,0)::r => f::downEF r
  | (.b,0)::r => a::f::r
  | (.e,0)::[] => [c]
  | (.e,0)::r => c::upF r
  | (.f,0)::r => b::J r
  | (.c,0)::(.f,0)::r => a::upEF (J r)
  | (.c,0)::r => a::e::J (downF r)
termination_by w.length
decreasing_by all_goals simp [downF,mapHead_length] <;> omega
def P (w : W) : W :=
  match w with
  | [] => [a,f]
  | (k,n+1)::r => a::f::(k,n)::r
  | (.a,0)::[] => [c]
  | (.a,0)::(.e,0)::r => b::r
  | (.a,0)::(.f,0)::r => c::f::r
  | (.a,0)::r => c::downE r
  | (.b,0)::r => upAll r
  | (.e,0)::r => a::upEF r
  | (.f,0)::r => a::e::J r
  | (.c,0)::(.f,0)::r => e::J r
  | (.c,0)::r => f::downF r
theorem P_twice (w : W) : P (P w) = J w := by
  cases w with
  | nil => simp [P,J,a,b,c,e,f,upAll,upEF,upF,downE,downEF,downF,mapHead]
  | cons x r =>
    obtain ⟨k,n⟩ := x
    cases n with
    | succ n => simp [P,J,a,b,c,e,f,upAll,upEF,upF,downE,downEF,downF,mapHead]
    | zero =>
      cases k <;> cases r with
      | nil => simp [P,J,a,b,c,e,f,upAll,upEF,upF,downE,downEF,downF,mapHead]
      | cons x r =>
        obtain ⟨k,n⟩ := x
        cases k <;> cases n <;> simp [P,J,a,b,c,e,f,upAll,upEF,upF,downE,downEF,downF,mapHead]

-- Exact literal 1RB1LE1RC0RB0RD1RE1LB0RF1LA0LE---1RA.
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none
def cfg (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,R.headD false::L,R.tail⟩
def z (n : Nat) := List.replicate n false
def o (n : Nat) := List.replicate n true
def A0 (m : Nat) (L R : List Bool) : Z0 := ⟨(0 : Fin 6),false::L,o m++R⟩
def S0 (p : Nat) (L R : List Bool) := cfg 0 L (o (2*p)++R)
def Z : List Bool := [false,false]
def C : List Bool := [false,true]
def T : List Bool := [true,false,false]
def U : List Bool := [true,false,true]
def V : List Bool := [true,true,false,false]
def Arrow (x y : Z0) : Prop := ∃ n, 0<n ∧ Reach table n x y
infixr:30 " ⟶ " => Arrow
theorem ar {x y : Z0} {n : Nat} (h : 0<n) (e : run0 table n x = some y) : x ⟶ y :=
  ⟨n,h,exactReach e⟩
theorem seq {x y w : Z0} (h : x ⟶ y) (g : y ⟶ w) : x ⟶ w := by
  obtain ⟨n,hn,hr⟩ := h
  obtain ⟨k,hk,hs⟩ := g
  exact ⟨n+k,by omega,joinR hr hs⟩
theorem inA {x x' y : Z0} (h : x ⟶ y) (e : Same x' x) : x' ⟶ y := by
  obtain ⟨n,hn,hr⟩ := h
  exact ⟨n,hn,inCongr hr (sameSymm e)⟩
theorem outA {x y y' : Z0} (h : x ⟶ y) (e : Same y y') : x ⟶ y' := by
  obtain ⟨n,hn,hr⟩ := h
  exact ⟨n,hn,outCongr hr e⟩
theorem cfgR (q : Fin 6) (L : List Bool) {R R' : List Bool} (h : SideEq R R') :
    Same (cfg q L R) (cfg q L R') := ⟨rfl,sideCons (sideHead h) (sideRefl L),sideTail h⟩
theorem aR (m : Nat) (L : List Bool) {R R' : List Bool} (h : SideEq R R') :
    Same (A0 m L R) (A0 m L R') := ⟨rfl,sideRefl _,sideAppend (o m) h⟩
theorem sR (p : Nat) (L : List Bool) {R R' : List Bool} (h : SideEq R R') :
    Same (S0 p L R) (S0 p L R') := cfgR 0 L (sideAppend (o (2*p)) h)
theorem zEq (n : Nat) : SideEq [] (z n) := by
  induction n with
  | zero => exact sideRefl []
  | succ n ih => exact sideTrans zeroEq (sideCons rfl ih)
theorem bsweep (n : Nat) (L R : List Bool) :
    run0 table n (cfg 1 L (o n++false::R)) = some (cfg 1 (z n++L) (false::R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have H := ih (false::L)
    have h : z n ++ false::L = z (n+1)++L := by
      simp only [z,List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [h] at H
    exact H
theorem scan (m : Nat) (L R : List Bool) :
    run0 table (m+2) (A0 m L (false::R)) = some (cfg 2 (true::z m++true::L) R) := by
  have h1 : run0 table 1 (A0 m L (false::R)) = some (cfg 1 (true::L) (o m++false::R)) := rfl
  have h2 := bsweep m (true::L) R
  have h3 : run0 table 1 (cfg 1 (z m++true::L) (false::R)) =
      some (cfg 2 (true::z m++true::L) R) := rfl
  have H := join0 (join0 h1 h2) h3
  simpa only [show 1+m+1=m+2 by omega] using H
def Ktail (m : Nat) (L : List Bool) := z m++true::L
theorem scan2 (m : Nat) (L R : List Bool) :
    run0 table (m+4) (A0 (m+2) L (false::R)) =
      some (cfg 2 (true::false::false::Ktail m L) R) := by
  simpa only [Ktail, z, List.replicate_succ, List.cons_append, show m+2+2=m+4 by omega] using scan (m+2) L R
theorem aa2 (m : Nat) (L R : List Bool) :
    A0 (m+2) L (false::true::true::R) ⟶ A0 1 (Ktail m L) (false::false::false::R) :=
  seq (ar (by omega) (scan2 m L (true::true::R))) (ar (by decide : 0<5) rfl)
theorem ab2 (m : Nat) (L R : List Bool) :
    A0 (m+2) L (false::false::true::true::true::true::R) ⟶
      A0 1 (T++Ktail m L) (false::true::true::R) :=
  seq (ar (by omega) (scan2 m L (false::true::true::true::true::R))) (ar (by decide : 0<6) rfl)
theorem ac2 (m : Nat) (L R : List Bool) :
    A0 (m+2) L (false::false::true::true::R) ⟶ cfg 0 (T++T++Ktail m L) R :=
  seq (ar (by omega) (scan2 m L (false::true::true::R))) (ar (by decide : 0<3) rfl)
theorem ag2 (m : Nat) (L R : List Bool) :
    A0 (m+2) L (false::false::false::false::R) ⟶ A0 1 (Ktail m L) (false::false::true::true::R) :=
  seq (ar (by omega) (scan2 m L (false::false::false::R))) (ar (by decide : 0<9) rfl)
theorem aa1 (L R : List Bool) :
    A0 1 L (false::true::true::R) ⟶ S0 1 L (false::false::false::R) := ar (by decide : 0<8) rfl
theorem ab1 (L R : List Bool) :
    A0 1 L (false::false::true::true::true::true::R) ⟶
      A0 1 (U++L) (false::true::true::R) := ar (by decide : 0<9) rfl
theorem ac1 (L R : List Bool) :
    A0 1 L (false::false::true::true::R) ⟶ cfg 0 (T++U++L) R := ar (by decide : 0<6) rfl
theorem ag1 (L R : List Bool) :
    A0 1 L (false::false::false::false::R) ⟶ S0 1 L (false::false::true::true::R) :=
  ar (by decide : 0<12) rfl
theorem ag0 (L R : List Bool) :
    A0 0 (T++L) (false::false::false::false::R) ⟶ A0 1 L (false::false::false::false::true::true::R) :=
  ar (by decide : 0<13) rfl
theorem sU (L R : List Bool) :
    S0 1 (U++L) R ⟶ S0 1 L (false::true::true::R) := ar (by decide : 0<3) rfl
theorem sT (L R : List Bool) :
    S0 1 (T++L) R ⟶ A0 1 L (false::true::true::R) := ar (by decide : 0<3) rfl
theorem sV (L R : List Bool) :
    S0 2 (V++L) R ⟶ A0 1 L (false::false::true::true::true::true::R) :=
  ar (by decide : 0<4) rfl
theorem sC (p : Nat) (L R : List Bool) :
    S0 (p+1) (C++L) R ⟶ S0 (p+2) L R := by
  apply ar (by decide : 0<2)
  simp only [S0, C, o, show 2*(p+1)=2*p+2 by omega, show 2*(p+2)=2*p+4 by omega,
    List.replicate_succ, List.cons_append]
  rfl
theorem sZ (p : Nat) (L R : List Bool) :
    S0 (p+1) (Z++L) R ⟶ A0 (2*(p+1)+1) L R := by
  apply ar (by decide : 0<2)
  simp only [S0,A0,Z,o,show 2*(p+1)=2*p+2 by omega,List.replicate_succ,List.cons_append]
  rfl

theorem bHelper (L R : List Bool) :
    A0 1 L (false::false::true::true::true::true::R) ⟶
      S0 1 L (false::true::true::false::false::false::R) :=
  seq (ab1 L R) (seq (aa1 (U++L) R) (sU L (false::false::false::R)))
theorem rawAA (m : Nat) (L R : List Bool) :
    A0 (m+2) L (false::true::true::false::true::true::R) ⟶
      S0 1 (Ktail m L) (false::false::true::true::true::true::R) :=
  seq (aa2 m L (false::true::true::R)) (ag1 (Ktail m L) (true::true::R))
theorem rawAR (m : Nat) (L R : List Bool) :
    A0 (m+2) L (false::true::true::false::false::R) ⟶
      S0 1 (Ktail m L) (false::false::true::true::false::R) :=
  seq (aa2 m L (false::false::R)) (ag1 (Ktail m L) (false::R))
theorem rawB (m : Nat) (L R : List Bool) :
    A0 (m+2) L (false::false::true::true::true::true::R) ⟶
      S0 1 (Ktail m L) (false::false::false::false::false::false::R) :=
  seq (ab2 m L R) (seq (aa1 (T++Ktail m L) R)
    (seq (sT (Ktail m L) (false::false::false::R)) (aa1 (Ktail m L) (false::false::false::R))))
theorem rawE (m : Nat) (L R : List Bool) :
    A0 (m+2) L (false::false::false::false::true::true::R) ⟶
      S0 1 (Ktail m L) (false::true::true::false::false::false::R) :=
  seq (ag2 m L (true::true::R)) (bHelper (Ktail m L) R)
theorem rawLarge (m : Nat) (L R : List Bool) :
    A0 (m+2) L (false::false::false::false::false::false::false::false::false::R) ⟶
      S0 1 (Ktail m L) (false::true::true::false::false::true::true::true::true::R) := by
  let K := Ktail m L
  have h1 := ag2 m L (false::false::false::false::false::R)
  have h2 := ac1 K (false::false::false::false::false::R)
  have h3 := ag0 (U++K) R
  have h4 := ag1 (U++K) (true::true::R)
  have h5 := sU K (false::false::true::true::true::true::R)
  exact seq h1 (seq h2 (seq h3 (seq h4 h5)))
theorem rawC (m : Nat) (L R : List Bool) :
    A0 (m+2) L (false::false::true::true::false::false::false::false::false::R) ⟶
      S0 1 (Ktail m L) (false::false::false::false::false::true::true::true::true::R) := by
  let K := Ktail m L
  have h1 := ac2 m L (false::false::false::false::false::R)
  have h2 := ag0 (T++K) R
  have h3 := ag1 (T++K) (true::true::R)
  have h4 := sT K (false::false::true::true::true::true::R)
  have h5 := aa1 K (false::false::true::true::true::true::R)
  exact seq h1 (seq h2 (seq h3 (seq h4 h5)))
def Eprop (R R' : List Bool) : Prop :=
  ∀ L, A0 4 (T++L) R ⟶ S0 1 L (false::true::true::false::false::false::R')
theorem rawF (m : Nat) (L R R' : List Bool) (h : Eprop R R') :
    A0 (m+2) L (false::false::false::false::false::true::true::true::true::R) ⟶
      S0 1 (Ktail m L) (false::true::true::false::true::true::false::false::false::R') := by
  let K := Ktail m L
  have h1 := ag2 m L (false::true::true::true::true::R)
  have h2 := ac1 K (false::true::true::true::true::R)
  have h3 := h (U++K)
  have h4 := sU K (false::true::true::false::false::false::R')
  exact seq h1 (seq h2 (seq h3 h4))
theorem rawCD (m : Nat) (L R R' : List Bool) (h : Eprop R R') :
    A0 (m+2) L (false::false::true::true::false::true::true::true::true::R) ⟶
      S0 1 (Ktail m L) (false::false::false::false::true::true::false::false::false::R') := by
  let K := Ktail m L
  have h1 := ac2 m L (false::true::true::true::true::R)
  have h2 := h (T++K)
  have h3 := sT K (false::true::true::false::false::false::R')
  have h4 := aa1 K (false::true::true::false::false::false::R')
  exact seq h1 (seq h2 (seq h3 h4))

-- Four phases encode the five block types with unbounded positive gaps.
def next : K → Nat
  | .a => 6 | .c => 5 | .b => 3 | .e => 3 | .f => 0
def base (s : Nat) (k : K) : Nat :=
  match s,k with
  | 0,.a => 1 | 0,.c => 2 | 0,.b => 2 | 0,.e => 4 | 0,.f => 5
  | 3,.a => 4 | 3,.c => 5 | 3,.b => 5 | 3,.e => 7 | 3,.f => 8
  | 5,.a => 6 | 5,.c => 7 | 5,.b => 7 | 5,.e => 9 | 5,.f => 1
  | 6,.a => 7 | 6,.c => 8 | 6,.b => 8 | 6,.e => 1 | 6,.f => 2
  | _,_ => 1
def ones : K → List Bool
  | .b | .f => [true,true,true,true]
  | _ => [true,true]
def enc (s : Nat) : W → List Bool
  | [] => []
  | (k,q)::w => z (9*q+base s k) ++ ones k ++ enc (next k) w
theorem padR (R : List Bool) (n : Nat) : SideEq R (R++z n) := by
  simpa only [List.append_nil] using sideAppend R (zEq n)
theorem sh3 (w : W) : SideEq (z 3++enc 0 w) (enc 3 w) := by
  cases w with
  | nil => exact sideSymm (zEq 3)
  | cons x r =>
    obtain ⟨k,q⟩ := x
    cases k <;> exact sideRefl _
theorem sh6all (w : W) : SideEq (z 6++enc 3 w) (enc 0 (upAll w)) := by
  cases w with
  | nil => exact sideSymm (zEq 6)
  | cons x r =>
    obtain ⟨k,q⟩ := x
    cases k <;> simp only [enc,upAll,mapHead,base,Nat.mul_succ,Nat.add_assoc] <;> exact sideRefl _
theorem sh3ef (w : W) : SideEq (z 3++enc 3 w) (enc 6 (upEF w)) := by
  cases w with
  | nil => exact sideSymm (zEq 3)
  | cons x r =>
    obtain ⟨k,q⟩ := x
    cases k <;> simp only [enc,upEF,mapHead,base,Nat.mul_succ,Nat.add_assoc] <;> exact sideRefl _
theorem sh6ef (w : W) : SideEq (z 6++enc 0 w) (enc 6 (upEF w)) := by
  have h := sideAppend (z 3) (sh3 w)
  exact sideTrans h (sh3ef w)
theorem largeEnc (k : K) (q : Nat) (r : W) :
    enc 0 ((k,q+1)::r) = z 9++enc 0 ((k,q)::r) := by
  cases k <;> simp only [enc,base,Nat.mul_succ,Nat.add_assoc] <;> rfl
theorem downEnc (k : K) (q : Nat) (r : W) (h : k ≠ .f ∨ q ≠ 0) :
    enc 5 ((k,q)::r) = z 5++enc 0 (downF ((k,q)::r)) := by
  cases k <;> cases q <;> simp_all [enc,base,downF,mapHead,Nat.mul_succ,Nat.add_assoc] <;> rfl
theorem downEEnc (k : K) (q : Nat) (r : W) (h : k ≠ .e ∨ q ≠ 0) :
    enc 6 ((k,q)::r) = false::enc 5 (downE ((k,q)::r)) := by
  cases k <;> cases q <;> simp_all [enc,base,downE,mapHead,Nat.mul_succ,Nat.add_assoc] <;> rfl

def H (w : W) : Prop :=
  ∀ m L, A0 (m+2) L (enc 0 w) ⟶ S0 1 (Ktail m L) (enc 0 (P w))
def E (w : W) : Prop := Eprop (enc 0 w) (enc 0 (J w))
def need (w : W) : Option W :=
  match w with
  | (.f,0)::r => some r
  | (.c,0)::(.f,0)::r => some r
  | _ => none
theorem need_short (w r : W) (h : need w = some r) : r.length < w.length := by
  cases w with
  | nil => simp [need] at h
  | cons x w =>
    obtain ⟨k,q⟩ := x
    cases q with
    | succ q => simp [need] at h
    | zero =>
      cases k <;> cases w with
      | nil => simp_all [need]
      | cons x w =>
        obtain ⟨k,q⟩ := x
        cases k <;> cases q <;> simp_all [need] <;> omega
theorem needP_short (w r : W) (h : need (P w) = some r) : r.length < w.length := by
  cases w with
  | nil => simp [P,need,a,f] at h
  | cons x w =>
    obtain ⟨k,q⟩ := x
    cases q with
    | succ q => simp [P,need,a,f] at h
    | zero =>
      cases k <;> cases w with
      | nil => simp_all [P,need,a,b,c,e,f,upAll,upEF,downE,downF,mapHead]
      | cons x w =>
        obtain ⟨k,q⟩ := x
        cases k <;> cases q <;> simp_all [P,need,a,b,c,e,f,upAll,upEF,downE,downF,mapHead]
        all_goals subst r <;> (try simp) <;> omega
theorem hNil : H [] := by
  intro m L
  have h := rawLarge m L []
  exact inA h (aR (m+2) L (zEq 9))
theorem hLarge (k : K) (q : Nat) (r : W) : H ((k,q+1)::r) := by
  intro m L
  rw [largeEnc]
  exact rawLarge m L (enc 0 ((k,q)::r))
theorem hANil : H [a] := by
  intro m L
  have h := rawAR m L []
  have h' := inA h (aR (m+2) L (sideAppend [false,true,true] (zEq 2)))
  exact outA h' (sR 1 (Ktail m L) (sideAppend [false,false,true,true] (sideSymm zeroEq)))
theorem hAA (r : W) : H (a::e::r) := by
  intro m L
  exact rawAA m L (enc 3 r)
theorem hAR (k : K) (q : Nat) (r : W) (h : k ≠ .e ∨ q ≠ 0) : H (a::(k,q)::r) := by
  intro m L
  have he := downEEnc k q r h
  have he' : ∃ U, enc 5 (downE ((k,q)::r)) = false::U := by
    cases k <;> cases q <;> exact ⟨_,rfl⟩
  obtain ⟨U,hu⟩ := he'
  have hv : enc 6 ((k,q)::r) = false::false::U := by rw [he,hu]
  have hp : enc 0 (P (a::(k,q)::r)) = false::false::true::true::false::U := by
    cases k <;> cases q <;> simp_all [P,a,c,f,e,enc,base,ones,next,downE,mapHead] <;> rfl
  change A0 (m+2) L (false::true::true::enc 6 ((k,q)::r)) ⟶
    S0 1 (Ktail m L) (enc 0 (P (a::(k,q)::r)))
  rw [hv,hp]
  exact rawAR m L U
theorem hB (r : W) : H (b::r) := by
  intro m L
  have h := rawB m L (enc 3 r)
  exact outA h (sR 1 (Ktail m L) (sh6all r))
theorem hE (r : W) : H (e::r) := by
  intro m L
  have h := rawE m L (enc 3 r)
  exact outA h (sR 1 (Ktail m L) (sideAppend [false,true,true] (sh3ef r)))
theorem hF (r : W) (h : E r) : H (f::r) := by
  intro m L
  have hv := rawF m L (enc 0 r) (enc 0 (J r)) h
  exact outA hv (sR 1 (Ktail m L) (sideAppend [false,true,true,false,true,true] (sh3 (J r))))
theorem hCNil : H [c] := by
  intro m L
  have h := rawC m L []
  exact inA h (aR (m+2) L (sideAppend [false,false,true,true] (zEq 5)))
theorem hCD (r : W) (h : E r) : H (c::f::r) := by
  intro m L
  have hv := rawCD m L (enc 0 r) (enc 0 (J r)) h
  exact outA hv (sR 1 (Ktail m L) (sideAppend [false,false,false,false,true,true] (sh3 (J r))))
theorem hCR (k : K) (q : Nat) (r : W) (h : k ≠ .f ∨ q ≠ 0) : H (c::(k,q)::r) := by
  intro m L
  have he := downEnc k q r h
  have hp : P (c::(k,q)::r) = f::downF ((k,q)::r) := by
    cases k <;> cases q <;> simp_all [P,c,f,downF,mapHead]
  change A0 (m+2) L (false::false::true::true::enc 5 ((k,q)::r)) ⟶
    S0 1 (Ktail m L) (enc 0 (P (c::(k,q)::r)))
  rw [he,hp]
  exact rawC m L (enc 0 (downF ((k,q)::r)))
theorem hFrom (w : W) (hyp : ∀ r, need w = some r → E r) : H w := by
  cases w with
  | nil => exact hNil
  | cons x r =>
    obtain ⟨k,q⟩ := x
    cases q with
    | succ q => exact hLarge k q r
    | zero =>
      cases k with
      | a =>
        cases r with
        | nil => exact hANil
        | cons x r =>
          obtain ⟨k,q⟩ := x
          cases k with
          | e =>
            cases q with
            | zero => exact hAA r
            | succ q => exact hAR .e (q+1) r (Or.inr (by omega))
          | a => exact hAR .a q r (Or.inl (by decide))
          | b => exact hAR .b q r (Or.inl (by decide))
          | c => exact hAR .c q r (Or.inl (by decide))
          | f => exact hAR .f q r (Or.inl (by decide))
      | b => exact hB r
      | e => exact hE r
      | f => exact hF r (hyp r rfl)
      | c =>
        cases r with
        | nil => exact hCNil
        | cons x r =>
          obtain ⟨k,q⟩ := x
          cases k with
          | f =>
            cases q with
            | zero => exact hCD r (hyp r rfl)
            | succ q => exact hCR .f (q+1) r (Or.inr (by omega))
          | a => exact hCR .a q r (Or.inl (by decide))
          | b => exact hCR .b q r (Or.inl (by decide))
          | c => exact hCR .c q r (Or.inl (by decide))
          | e => exact hCR .e q r (Or.inl (by decide))
theorem eFrom (w : W) (h : H w) (h' : H (P w)) : E w := by
  intro L
  have h1 : A0 4 (T++L) (enc 0 w) ⟶ S0 1 (Z++V++L) (enc 0 (P w)) := h 2 (T++L)
  have h2 := sZ 0 (V++L) (enc 0 (P w))
  have h3 : A0 3 (V++L) (enc 0 (P w)) ⟶ S0 1 (C++V++L) (enc 0 (J w)) := by
    rw [← P_twice w]
    exact h' 1 (V++L)
  have h4 := sC 0 (V++L) (enc 0 (J w))
  have h5 := sV L (enc 0 (J w))
  have h6 := bHelper L (enc 0 (J w))
  exact seq h1 (seq h2 (seq h3 (seq h4 (seq h5 h6))))
theorem allH (w : W) : H w ∧ E w := by
  induction w using (measure (fun w : W => w.length)).wf.induction with
  | h w ih =>
    have h1 : H w := hFrom w (fun r hr => (ih r (need_short w r hr)).2)
    have h2 : H (P w) := hFrom (P w) (fun r hr => (ih r (needP_short w r hr)).2)
    exact ⟨h1,eFrom w h1 h2⟩

theorem drain (n p : Nat) (hp : 0<p) (L : List Bool) (w : W)
    (ihyp : ∀ j, p ≤ j → j < p+n → ∀ L w, ∃ w',
       A0 (2*j+1) L (enc 0 w) ⟶ S0 (j+1) L (enc 0 w')) :
    ∃ w', S0 p (z (2*n)++C++L) (enc 0 w) ⟶ S0 (p+n+1) L (enc 0 w') := by
  induction n generalizing p w with
  | zero =>
    obtain ⟨q,rfl⟩ : ∃ q, p=q+1 := ⟨p-1,by omega⟩
    exact ⟨w,sC q L (enc 0 w)⟩
  | succ n ih =>
    let LL := z (2*n)++C++L
    have e : z (2*(n+1))++C++L = Z++LL := by
      simp only [show 2*(n+1)=2*n+2 by omega,z,Z,List.replicate_succ,List.cons_append,List.nil_append,LL]
    have h1 : S0 p (Z++LL) (enc 0 w) ⟶ A0 (2*p+1) LL (enc 0 w) := by
      obtain ⟨q,rfl⟩ : ∃ q, p=q+1 := ⟨p-1,by omega⟩
      exact sZ q LL (enc 0 w)
    obtain ⟨v,h2⟩ := ihyp p (by omega) (by omega) LL w
    obtain ⟨u,h3⟩ := ih (p+1) (by omega) v (fun j hj hk => ihyp j (by omega) (by omega))
    rw [e]
    exact ⟨u,by simpa only [LL,show p+1+n+1=p+(n+1)+1 by omega] using seq (seq h1 h2) h3⟩

theorem oddReturn (k : Nat) (hk : 0<k) (L : List Bool) (w : W) :
    ∃ w', A0 (2*k+1) L (enc 0 w) ⟶ S0 (k+1) L (enc 0 w') := by
  induction k using Nat.strongRecOn generalizing L w with
  | ind k ih =>
    have h := (allH w).1 (2*k-1) L
    have he : Ktail (2*k-1) L = z (2*(k-1))++C++L := by
      simp only [Ktail,show 2*k-1=2*(k-1)+1 by omega,z,C,List.replicate_succ',
        List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]
    rw [he,show 2*k-1+2=2*k+1 by omega] at h
    obtain ⟨v,hv⟩ := drain (k-1) 1 (by decide) L (P w)
      (fun j hj hj' L' w' => ih j (by omega) (by omega) L' w')
    exact ⟨v,by simpa only [show 1+(k-1)+1=k+1 by omega] using seq h hv⟩
theorem blankPop (p : Nat) (hp : 0<p) (w : W) :
    S0 p [] (enc 0 w) ⟶ A0 (2*p+1) [] (enc 0 w) := by
  obtain ⟨q,rfl⟩ : ∃ q, p=q+1 := ⟨p-1,by omega⟩
  apply inA (sZ q [] (enc 0 w))
  exact ⟨rfl,sideCons rfl (zEq 2),sideRefl _⟩
theorem growth (k : Nat) (hk : 0<k) (w : W) :
    ∃ v, A0 (2*k+1) [] (enc 0 w) ⟶ A0 (2*(k+1)+1) [] (enc 0 v) := by
  obtain ⟨v,h⟩ := oddReturn k hk [] w
  exact ⟨v,seq h (blankPop (k+1) (by omega) v)⟩
theorem entry : Reach table 64 ⟨0,[],[]⟩ (A0 5 [] (enc 0 [a,e])) := by
  refine ⟨⟨0,[],o 5++enc 0 [a,e]⟩,rfl,?_⟩
  exact ⟨rfl,zeroEq,sideRefl _⟩
theorem arbitrary (n : Nat) : ∃ t k w, n≤t ∧ 0<k ∧ Reach table t ⟨0,[],[]⟩ (A0 (2*k+1) [] (enc 0 w)) := by
  induction n with
  | zero => exact ⟨64,2,[a,e],by decide,by decide,entry⟩
  | succ n ih =>
    obtain ⟨t,k,w,ht,hk,hr⟩ := ih
    obtain ⟨v,n',hn',hs⟩ := growth k hk w
    exact ⟨t+n',k+1,v,by omega,by omega,joinR hr hs⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,w,ht,hk,hr⟩ := arbitrary n
  obtain ⟨c,hc,_⟩ := hr
  have hz : (zrun table t BB6Coverage.Agent31Pump.start).map project = some c :=
    (run_project table t BB6Coverage.Agent31Pump.start).trans hc
  cases he : zrun table t BB6Coverage.Agent31Pump.start with
  | none => simp [he] at hz
  | some z =>
    have H := zrun_sound table m hm t BB6Coverage.Agent31Pump.start z he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases h : run m n blank with
    | none => simp [h] at H
    | some _ => rfl

#print axioms P_twice
#print axioms allH
#print axioms arbitrary
#print axioms never
end BB6.Agent32Raw30OneREOneLAR60
