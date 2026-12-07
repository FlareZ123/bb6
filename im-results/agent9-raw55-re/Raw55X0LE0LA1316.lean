import Raw55X0LE0LASection
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent25Raw55X0LE0LA1316
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent25Raw55Section

def table : PartialMachine := BB6.Agent25Raw55X0LE0LACommon.table1316
abbrev R := Ret table

def H (x y : List Bool) : Prop := R (one x) (p y)

theorem liftP {x y : List Bool} (hxy : R x y) : R (p x) (p y) := by
  obtain ⟨k,hk,h⟩ := hxy
  refine ⟨5+k+3,by omega,?_⟩
  intro L
  have h1 : run0 table 5 ⟨0,false::L,false::p x⟩ =
      some ⟨0,false::false::true::true::L,false::x⟩ := by rfl
  have h2 := h (false::true::true::L)
  have h3 : run0 table 3 ⟨4,false::true::true::L,y⟩ =
      some ⟨4,L,p y⟩ := by rfl
  exact join0 (join0 h1 h2) h3

/-- A gap-three insertion commutes with the inner return H. -/
theorem liftH {x y : List Bool} (hxy : H x y) : H (three x) (three y) := by
  obtain ⟨k,hk,h⟩ := hxy
  refine ⟨4+k+4,by omega,?_⟩
  intro L
  have h1 : run0 table 4 ⟨0,false::L,false::one (three x)⟩ =
      some ⟨0,false::true::false::true::true::L,false::one x⟩ := by rfl
  have h2 := h (true::false::true::true::L)
  have h3 : run0 table 4 ⟨4,true::false::true::true::L,p y⟩ =
      some ⟨4,L,p (three y)⟩ := by rfl
  exact join0 (join0 h1 h2) h3

def g121 (x : List Bool) : List Bool := true::false::false::true::false::true::false::x

theorem phase1 (x : List Bool) : R (four x) (g121 x) :=
  ⟨9,by decide,by intro L; rfl⟩

theorem phase2 {x y : List Bool} (hxy : H x y) :
    R (g121 x) (p (four y)) := by
  obtain ⟨k,hk,h⟩ := hxy
  refine ⟨7+k+5,by omega,?_⟩
  intro L
  have h1 : run0 table 7 ⟨0,false::L,false::g121 x⟩ =
      some ⟨0,false::true::true::false::true::true::L,false::one x⟩ := by rfl
  have h2 := h (true::true::false::true::true::L)
  have h3 : run0 table 5 ⟨4,true::true::false::true::true::L,p y⟩ =
      some ⟨4,L,p (four y)⟩ := by rfl
  exact join0 (join0 h1 h2) h3

theorem safe_p (n : Nat) (x : List Bool) (h : Safe R n x) :
    Safe R n (p x) :=
  safe_map R R p (fun _ _ hxy => liftP hxy) n x h

theorem safe_three (n : Nat) (x : List Bool) (h : Safe H n x) :
    Safe H n (three x) :=
  safe_map H H three (fun _ _ hxy => liftH hxy) n x h

/-- One inner return provides two complete outer section returns. -/
theorem safe_four (n : Nat) (x : List Bool) (h : Safe H n x) :
    Safe R (2*n) (four x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨y,hxy,hy⟩ := h
    have hh := safe_p (2*n) (four y) (ih y hy)
    rw [show 2*(n+1)=2*n+2 by omega]
    exact ⟨g121 x,phase1 x,p (four y),phase2 hxy,hh⟩

def s0 : List Bool := [false,false,false,true,false,false,false,false,true,false,false,true,false,false,true]
def s1 : List Bool := [true,false,false,true,false,true,false,false,true,false,false,true]
def s2 : List Bool := [false,true,false,false,true,false,true,false,false,true,false,false,true]
def s3 : List Bool := [false,false,false,true,false,false,true,false,false,false,false,true,false,true,false,false,true]
def s4 : List Bool := [false,true,false,true,false,false,true,false,true,false,true,false,false,true]
theorem loop0 : H s0 (three s1) := ⟨25,by decide,by intro L; rfl⟩
theorem loop1 : H s1 (s2) := ⟨9,by decide,by intro L; rfl⟩
theorem loop2 : H s2 (s3) := ⟨49,by decide,by intro L; rfl⟩
theorem loop3 : H s3 (three s4) := ⟨33,by decide,by intro L; rfl⟩
theorem loop4 : H s4 (s0) := ⟨33,by decide,by intro L; rfl⟩

/-- The inner dynamics return to a twice-wrapped copy of s0 after
    five returns. The proof does not extrapolate a sampled trajectory. -/
theorem safe_s0 (n : Nat) : Safe H n s0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have hh : Safe H n (three (three s0)) :=
      safe_three _ _ (safe_three _ _ ih)
    have h5 : Safe H (n+5) s0 :=
      ⟨three s1,loop0,
        three s2,liftH loop1,
        three s3,liftH loop2,
        three (three s4),liftH loop3,
        three (three s0),liftH (liftH loop4),hh⟩
    exact safe_mono H _ _ _ (by omega) h5

def h0 : List Bool := [false,true,false,false,true]
def h1 : List Bool := [false,false,false,true,false,true,false,false,true]
def h2 : List Bool := [false,false,true,false,false,true,false,false,false,true,false,false,true]
def h3 : List Bool := [false,false,true,false,false,false,true,false,false,true,true,false,false,true]
def h4 : List Bool := [false,false,true,false,false,false,true,false,false,true,false,false,false,false,true]
def h5 : List Bool := [false,false,true,false,false,false,true,false,false,false,true,false,false,true,false,true]
def h6 : List Bool := [false,false,true,false,false,false,true,false,false,false,true,false,false,false,false,true,false,false,true,false,false,true]
def h7 : List Bool := [false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,true,false,false,true,false,true,false,false,true]
def h8 : List Bool := [false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true]
def h9 : List Bool := [false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,true,false,true,false,false,true,true,false,false,true]
def h10 : List Bool := [false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,false,true,false,false,true,false,false,false,false,true]
def h11 : List Bool := [false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,true,false,true,false,false,true,false,true]
theorem entry0 : H h0 (h1) := ⟨29,by decide,by intro L; rfl⟩
theorem entry1 : H h1 (h2) := ⟨37,by decide,by intro L; rfl⟩
theorem entry2 : H h2 (h3) := ⟨29,by decide,by intro L; rfl⟩
theorem entry3 : H h3 (h4) := ⟨29,by decide,by intro L; rfl⟩
theorem entry4 : H h4 (h5) := ⟨37,by decide,by intro L; rfl⟩
theorem entry5 : H h5 (h6) := ⟨53,by decide,by intro L; rfl⟩
theorem entry6 : H h6 (h7) := ⟨65,by decide,by intro L; rfl⟩
theorem entry7 : H h7 (h8) := ⟨73,by decide,by intro L; rfl⟩
theorem entry8 : H h8 (h9) := ⟨65,by decide,by intro L; rfl⟩
theorem entry9 : H h9 (h10) := ⟨65,by decide,by intro L; rfl⟩
theorem entry10 : H h10 (h11) := ⟨73,by decide,by intro L; rfl⟩
theorem entry11 : H h11 (three (three (three (three (three (three (s0))))))) := ⟨89,by decide,by intro L; rfl⟩

theorem safe_h0 (n : Nat) : Safe H n h0 := by
  have hh : Safe H n (three (three (three (three (three (three (s0))))))) :=
    safe_three _ _ (safe_three _ _ (safe_three _ _ (safe_three _ _ (safe_three _ _ (safe_three _ _ (safe_s0 n))))))
  have h12 : Safe H (n+12) h0 :=
    ⟨h1,entry0,
      h2,entry1,
      h3,entry2,
      h4,entry3,
      h5,entry4,
      h6,entry5,
      h7,entry6,
      h8,entry7,
      h9,entry8,
      h10,entry9,
      h11,entry10,
      three (three (three (three (three (three (s0)))))),entry11,hh⟩
  exact safe_mono H _ _ _ (by omega) h12

def seedWord : List Bool := p (p (p (p (four h0))))

theorem seed : run0 table 160 ⟨0,[],[]⟩ = some (frame seedWord) := by rfl

theorem safe_seed (n : Nat) : Safe R n seedWord := by
  have hh : Safe R (2*n) (four h0) := safe_four n h0 (safe_h0 n)
  have h4 : Safe R (2*n) seedWord :=
    safe_p _ _ (safe_p _ _ (safe_p _ _ (safe_p _ _ hh)))
  exact safe_mono R _ _ _ (by omega) h4

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_safe table (by rfl) (by rfl) 160 seedWord seed safe_seed m hm

#print axioms liftH
#print axioms safe_s0
#print axioms safe_h0
#print axioms never
end BB6.Agent25Raw55X0LE0LA1316
