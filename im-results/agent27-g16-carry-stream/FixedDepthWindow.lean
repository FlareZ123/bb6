import CarryStream

namespace Agent27.G16.FixedDepth

def Close (b x y : Nat) : Prop := x≤y+b ∧ y≤x+b

theorem ord_valid (x : Nat) (e : Signal) (hx : 2≤x) :
    2≤(ordinary x e).1 := by
  cases e with
  | quiet => simpa [ordinary] using hx
  | add a => simp [ordinary]; omega
  | carry c =>
    by_cases h : (x+c-2)%2=0 <;> simp [ordinary,h] <;> omega

theorem carry_close (b x y c : Nat) (hx : 2≤x) (hy : 2≤y)
    (h : Close b x y) :
    Close ((b+5)/2) (ordinary x (.carry c)).1 (ordinary y (.carry c)).1 := by
  rcases h with ⟨h1,h2⟩
  by_cases hxp : (x+c-2)%2=0 <;> by_cases hyp : (y+c-2)%2=0 <;>
    simp [ordinary,hxp,hyp,Close] <;> omega

theorem ordinary_close (b x y : Nat) (e : Signal)
    (hb : 5≤b) (hx : 2≤x) (hy : 2≤y) (h : Close b x y) :
    Close b (ordinary x e).1 (ordinary y e).1 := by
  cases e with
  | quiet => simpa [ordinary] using h
  | add a =>
    rcases h with ⟨h1,h2⟩
    simp [ordinary,Close]
    omega
  | carry c =>
    have hc := carry_close b x y c hx hy h
    rcases hc with ⟨h1,h2⟩
    exact ⟨by omega,by omega⟩

theorem run_close (b x y : Nat) (w : List Signal)
    (hb : 5≤b) (hx : 2≤x) (hy : 2≤y) (h : Close b x y) :
    Close b (runOrd x w).1 (runOrd y w).1 := by
  induction w generalizing x y with
  | nil => exact h
  | cons e es ih =>
    exact ih _ _ (ord_valid x e hx) (ord_valid y e hy)
      (ordinary_close b x y e hb hx hy h)

theorem run_close_half (b x y : Nat) (w : List Signal)
    (hb : 5≤b) (hx : 2≤x) (hy : 2≤y) (h : Close b x y)
    (hc : w.any isCarry=true) :
    Close ((b+5)/2) (runOrd x w).1 (runOrd y w).1 := by
  induction w generalizing x y with
  | nil => simp at hc
  | cons e es ih =>
    cases e with
    | quiet =>
      have he : es.any isCarry=true := by simpa [List.any,isCarry] using hc
      exact ih x y hx hy h he
    | add a =>
      have he : es.any isCarry=true := by simpa [List.any,isCarry] using hc
      exact ih (x+a) (y+a) (by omega) (by omega)
        (ordinary_close b x y (.add a) hb hx hy h) he
    | carry c =>
      exact run_close ((b+5)/2) _ _ es (by omega)
        (ord_valid x (.carry c) hx) (ord_valid y (.carry c) hy)
        (carry_close b x y c hx hy h)

/-- Any two periodic boundary states on the same synchronized return
    word are within five, no matter how large their starting digits. -/
theorem periodic_states_close (x y : Nat) (w : List Signal)
    (hx : 2≤x) (hy : 2≤y) (hc : w.any isCarry=true)
    (hxr : (runOrd x w).1=x) (hyr : (runOrd y w).1=y) :
    Close 5 x y := by
  let b := max (x-y) (y-x)
  by_cases hb : 5≤b
  · have h : Close b x y := by
      dsimp [b,Close]
      omega
    have hhalf := run_close_half b x y w hb hx hy h hc
    rw [hxr,hyr] at hhalf
    rcases hhalf with ⟨h1,h2⟩
    have hle : b≤(b+5)/2 := by
      dsimp [b]
      omega
    exact ⟨by omega,by omega⟩
  · dsimp [b] at hb
    exact ⟨by omega,by omega⟩


/-- A five-wide uncertainty interval around the reference response is
    wholly disjoint from the dyadic multiples if both circular margins
    exceed five. This is the uniform local-state residue certificate. -/
theorem window_no_multiple (q x y D : Nat)
    (hx : x≤q) (hy : y≤q) (hclose : Close 5 x y)
    (hlo : 5<(q-x)%D) (hhi : (q-x)%D+5<D) :
    (q-y)%D≠0 := by
  intro hzero
  rcases hclose with ⟨hxy,hyx⟩
  have ha := Nat.mod_add_div (q-x) D
  have hb := Nat.mod_add_div (q-y) D
  rw [hzero,Nat.zero_add] at hb
  by_cases h : (q-y)/D ≤ (q-x)/D
  · have hm := Nat.mul_le_mul_left D h
    omega
  · have hh : (q-x)/D+1≤(q-y)/D := by omega
    have hm := Nat.mul_le_mul_left D hh
    rw [Nat.mul_add,Nat.mul_one] at hm
    omega

end Agent27.G16.FixedDepth
#print axioms Agent27.G16.FixedDepth.periodic_states_close
#print axioms Agent27.G16.FixedDepth.run_close_half

#print axioms Agent27.G16.FixedDepth.window_no_multiple
