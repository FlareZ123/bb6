import BB429PrefixSeparation
namespace BB429.PrefixSeparation

abbrev Node := Int × Int × Int

def gapOK (A c g h : Int) (z : Node) : Bool :=
  let (t,p,q) := z
  decide (9*g*t*t ≤ h*lo A c t p q ∨ 9*g*t*t ≤ h*negHi A c t p q)

def children (z : Node) : List Node :=
  let (t,p,q) := z
  [(4*t,4*p,4*q),(4*t,4*p+1,4*q),(4*t,4*p,4*q+1),(4*t,4*p+1,4*q+1)]

def step (A c g h : Int) (xs : List Node) : List Node :=
  xs.flatMap fun z => if gapOK A c g h z then [] else children z

def runFrontier (A c g h : Int) : Nat → List Node → List Node
  | 0, xs => xs
  | n+1, xs => runFrontier A c g h n (step A c g h xs)

def accepted (A c g h : Int) (n : Nat) (z : Node) : Prop :=
  let (t,p,q) := z
  separated A c g h n t p q=true

theorem accepted_step (A c g h : Int) (n : Nat) (xs : List Node)
    (hc : ∀ z ∈ step A c g h xs, accepted A c g h n z) :
    ∀ z ∈ xs, accepted A c g h (n+1) z := by
  intro z hz
  rcases z with ⟨t,p,q⟩
  simp only [accepted,separated]
  by_cases hg : 9*g*t*t ≤ h*lo A c t p q ∨ 9*g*t*t ≤ h*negHi A c t p q
  · simp [hg]
  · have hall : ∀ y ∈ children (t,p,q), accepted A c g h n y := by
      intro y hy
      apply hc y
      simp only [step,List.mem_flatMap]
      refine ⟨(t,p,q),hz,?_⟩
      simpa [gapOK,hg] using hy
    have h1 := hall (4*t,4*p,4*q) (by simp [children,List.mem_cons])
    have h2 := hall (4*t,4*p+1,4*q) (by simp [children,List.mem_cons])
    have h3 := hall (4*t,4*p,4*q+1) (by simp [children,List.mem_cons])
    have h4 := hall (4*t,4*p+1,4*q+1) (by simp [children,List.mem_cons])
    simp [hg,accepted] at h1 h2 h3 h4 ⊢
    exact ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩

theorem empty_frontier_sound (A c g h : Int) (n : Nat) (xs : List Node)
    (he : runFrontier A c g h n xs=[]) : ∀ z ∈ xs, accepted A c g h n z := by
  induction n generalizing xs with
  | zero => simp [runFrontier] at he; subst xs; simp
  | succ n ih =>
    simp only [runFrontier] at he
    exact accepted_step A c g h n xs (ih (step A c g h xs) he)

theorem frontier_cover (A c g h : Int) (n : Nat)
    (he : runFrontier A c g h n [(1,1,1)]=[]) : separated A c g h n 1 1 1=true :=
  empty_frontier_sound A c g h n [(1,1,1)] he (1,1,1) (by simp [List.mem_cons])

theorem runFrontier_add (A c g h : Int) (m n : Nat) (xs : List Node) :
    runFrontier A c g h (m+n) xs = runFrontier A c g h n (runFrontier A c g h m xs) := by
  induction m generalizing xs with
  | zero => simp [runFrontier]
  | succ m ih =>
    rw [show m+1+n=(m+n)+1 by omega]
    simp only [runFrontier]
    exact ih (step A c g h xs)

#print axioms frontier_cover
end BB429.PrefixSeparation
