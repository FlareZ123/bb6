import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent32Raw30ZeroREOneRD45
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨true,true,2⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none

def a : List Bool := [false,true]
def b : List Bool := [false,false,true]
def c : List Bool := [false,true,true]
def O (n : Nat) := rep [true] n
def B (n : Nat) := rep b n
def P (n : Nat) (L : List Bool) := true::false::(O n ++ L)
def C (n : Nat) := B (2*n+1) ++ a ++ c

def Z (q : Fin 6) (L R : List Bool) : Z0 :=
  ⟨q,R.headD false::L,R.tail⟩
def Live (x y : Z0) : Prop := ∃ t, 0 < t ∧ run0 table t x = some y

theorem compose {x y z : Z0} (h : Live x y) (g : Live y z) : Live x z := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨s,hs,g⟩ := g
  exact ⟨t+s,by omega,join0 h g⟩

theorem repAdd (W : List Bool) (m n : Nat) :
    rep W m ++ rep W n = rep W (m+n) := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [rep,List.append_assoc,ih]

theorem oAdd (m n : Nat) : O m ++ O n = O (m+n) := repAdd _ _ _
theorem bAdd (m n : Nat) : B m ++ B n = B (m+n) := repAdd _ _ _

theorem three (j : Nat) : rep [true,true,true] j = O (3*j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 3*(j+1)=3*j+3 by omega]
    rw [show 3*j+3=3+3*j by omega, ← oAdd]
    change [true,true,true] ++ rep [true,true,true] j = O 3 ++ O (3*j)
    rw [ih]
    rfl

theorem dCycle (j : Nat) (L T : List Bool) :
    run0 table (3*j) ⟨3,true::(O (3*j) ++ L),T⟩ =
      some ⟨3,true::L,B j ++ T⟩ := by
  have h := sweepL table 3 [true] [] [true,true,true] b 3
    (by intro L R; rfl) j L T
  simpa only [three,B,List.cons_append,List.nil_append] using h

theorem add6 (n : Nat) (L T : List Bool) :
    Live (Z 0 (P (n+1) L) (b++b++T))
         (Z 0 (P (n+7) L) T) := ⟨32,by omega,rfl⟩

theorem push6 (L T : List Bool) :
    Live (Z 0 L (b++a++c++T)) (Z 0 (P 6 L) T) :=
  ⟨20,by omega,rfl⟩

theorem dExtend (n : Nat) (L T : List Bool) :
    run0 table 8 (Z 3 (P n L) (true::false::T)) =
      some (Z 3 (P (n+2) L) T) := by rfl

theorem dSetup (n : Nat) (L T : List Bool) :
    run0 table 4 (Z 3 (P (n+2) L) (false::T)) =
      some ⟨3,true::(O n ++ L),a++a++T⟩ := by rfl

theorem fSetup (n : Nat) (L T : List Bool) :
    run0 table 4 (Z 5 (P (n+2) L) (true::true::T)) =
      some ⟨3,true::(O n ++ L),a++b++T⟩ := by rfl

theorem dTop (u : Nat) (L T : List Bool) :
    Live (Z 3 (P (6*(u+1)) L) (true::false::false::T))
      (Z 3 L (true::(B (2*(u+1)) ++ a++a++T))) := by
  have h := dExtend (6*(u+1)) L (false::T)
  have g := dSetup (6*(u+1)) L T
  have k := dCycle (2*(u+1)) L (a++a++T)
  rw [show 3*(2*(u+1))=6*(u+1) by omega] at k
  exact ⟨8+4+6*(u+1),by omega,
    by simpa only [Z,List.headD_cons,List.tail_cons,List.append_assoc] using join0 (join0 h g) k⟩

theorem dBot (v : Nat) (T : List Bool) :
    Live (Z 3 (P (6*v+5) []) (true::false::false::T))
      (Z 0 (P 5 []) (B (2*v+1) ++ a++a++T)) := by
  have h := dExtend (6*v+5) [] (false::T)
  have g := dSetup (6*v+5) [] T
  have k := dCycle (2*v+1) [true,true] (a++a++T)
  have hk : O (3*(2*v+1)) ++ [true,true] = O (6*v+5) := by
    change O (3*(2*v+1)) ++ O 2 = O (6*v+5)
    rw [oAdd]
    congr 1 <;> omega
  rw [hk] at k
  have e : run0 table 2 ⟨3,[true,true,true],B (2*v+1) ++ (a++a++T)⟩ =
      some (Z 1 [] (true::false::true::(B (2*v+1)++a++a++T))) := by
    simp only [List.append_assoc]
    rfl
  have f : run0 table 29 (Z 1 [] (true::false::true::(B (2*v+1)++a++a++T))) =
      some (Z 0 (P 5 []) (B (2*v+1)++a++a++T)) := by rfl
  have hg := join0 h g
  rw [List.append_nil] at hg
  exact ⟨8+4+3*(2*v+1)+2+29,by omega,join0 (join0 (join0 hg k) e) f⟩

theorem fTop (u : Nat) (L T : List Bool) :
    Live (Z 5 (P (6*(u+1)) L) (true::true::T))
      (Z 5 L (true::true::(B (2*u+1) ++ a++b++T))) := by
  have h := fSetup (3*(2*u+1)+1) L T
  rw [show 3*(2*u+1)+1+2=6*(u+1) by omega] at h
  have k := dCycle (2*u+1) (true::L) (a++b++T)
  have hk : O (3*(2*u+1)) ++ true::L = O (3*(2*u+1)+1) ++ L := by
    change O (3*(2*u+1)) ++ (O 1 ++ L) = _
    rw [← List.append_assoc,oAdd]
  rw [hk] at k
  have e : run0 table 1 ⟨3,true::true::L,B (2*u+1)++(a++b++T)⟩ =
      some (Z 5 L (true::true::(B (2*u+1)++a++b++T))) := by
    simp only [List.append_assoc]
    rfl
  exact ⟨4+3*(2*u+1)+1,by omega,join0 (join0 h k) e⟩

theorem fBot (v : Nat) (T : List Bool) :
    Live (Z 5 (P (6*v+5) []) (true::true::T))
      (Z 0 (P 5 []) (B (2*v) ++ a++b++T)) := by
  have h := fSetup (3*(2*v+1)) [] T
  rw [show 3*(2*v+1)+2=6*v+5 by omega,List.append_nil] at h
  have k := dCycle (2*v+1) [] (a++b++T)
  rw [List.append_nil] at k
  have e : run0 table 28 ⟨3,[true],B (2*v+1)++(a++b++T)⟩ =
      some (Z 0 (P 5 []) (B (2*v)++a++b++T)) := by
    simp only [List.append_assoc]
    rfl
  exact ⟨4+3*(2*v+1)+28,by omega,join0 (join0 h k) e⟩

theorem seed : run0 table 74 ⟨0,[],[]⟩ = some (Z 0 (P 5 []) (a++a)) := rfl
end BB6.Agent32Raw30ZeroREOneRD45
