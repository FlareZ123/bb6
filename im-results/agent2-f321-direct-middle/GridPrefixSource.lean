import GridPrefixArithmetic
import WordRosterCount
namespace BB6.Agent2F321WordAffine
open BB6.Agent31F321ArbitraryFar
open BB6.Agent31F321Density

def gridDepth (m n : Nat) : Nat := max 2 (m+4-n)

theorem grid_capacity {m n : Nat} {u : List Letter}
    (hw : gridDepth m n≤wordWeight (.far::u)) :
    10*(2:Int)^m≤(coeffs (.far::u)).p*2^n := by
  have he : m+4≤n+wordWeight (.far::u) := by
    unfold gridDepth at hw
    omega
  have hpow : (2:Int)^(m+4)≤(2:Int)^(n+wordWeight (.far::u)) := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) he)
  rw [Int.pow_add,Int.pow_add,show (2:Int)^4=16 by decide] at hpow
  have hh := Int.mul_le_mul_of_nonneg_left (prefix_three_quarters u)
    (show 0≤(2:Int)^n from Int.pow_nonneg (by decide))
  rw [show (2:Int)^n*(3*2^wordWeight (.far::u))=3*(2^n*2^wordWeight (.far::u)) by ac_rfl,
    show (2:Int)^n*(4*((coeffs (.far::u)).p-1))=4*((coeffs (.far::u)).p*2^n-2^n) by
      rw [Int.mul_sub,Int.mul_sub,Int.mul_one]
      rw [show (2:Int)^n*(4*(coeffs (.far::u)).p)=4*((coeffs (.far::u)).p*2^n) by ac_rfl]
      rw [show (2:Int)^n*4=4*2^n by ac_rfl,Int.mul_sub]] at hh
  have h0 : (0:Int)≤2^n := Int.pow_nonneg (by decide)
  have h1 : (0:Int)≤2^m := Int.pow_nonneg (by decide)
  omega

theorem guarded_split {u v : List Letter} {a d A D : Nat}
    (hs : Guarded (u++v) a d A D) :
    ∃ b e, Guarded u a d b e ∧ Guarded v b e A D := by
  induction u generalizing a d with
  | nil => exact ⟨a,d,.nil a d,hs⟩
  | cons l u ih =>
    cases l with
    | high =>
      cases hs with
      | high hg hr =>
        obtain ⟨b,e,hb,he⟩ := ih hr
        exact ⟨b,e,.high hg hb,he⟩
    | far =>
      cases hs with
      | far hg hr =>
        obtain ⟨b,e,hb,he⟩ := ih hr
        exact ⟨b,e,.far hg hb,he⟩

def prefixGridCandidate (w : List Letter) (W M rho : Int) : Int :=
  gridFirst (coeffs w).p ((2:Int)^wordWeight w*W-(coeffs w).offset+2) M rho

theorem guarded_prefix_grid {u v : List Letter} {a d A D m n : Nat} {rho : Int}
    (hs : Guarded ((.far::u)++v) a d A D)
    (hcap : 7*(A+D+5)<64*2^m)
    (hw : gridDepth m n≤wordWeight (.far::u))
    (hmod : (((a:Int)+2)+((d:Int)+3))%(2:Int)^n=rho%2^n) :
    ((a:Int)+2)+((d:Int)+3)=prefixGridCandidate (.far::u) ((d:Int)+3) (2^n) rho := by
  obtain ⟨b,e,hb,he⟩ := guarded_split hs
  have hrank := guarded_rank he
  have hc : (7:Int)*((b:Int)+(e:Int)+5)<64*2^m := by
    exact_mod_cast (show 7*(b+e+5)<64*2^m by omega)
  let p := (coeffs (.far::u)).p
  let W : Int := (d:Int)+3
  let B : Int := (a:Int)+2+W
  let R : Int := (2:Int)^wordWeight (.far::u)*W-(coeffs (.far::u)).offset+2
  have hrun := guarded_eval hb
  rw [run_formula] at hrun
  have hfst := congrArg Prod.fst hrun
  change p*((a:Int)+2)-(coeffs (.far::u)).q*W+(coeffs (.far::u)).offset=(b:Int)+2 at hfst
  have hsum := congrArg (fun z : Int => z*W) (coefficient_sum (.far::u))
  rw [Int.add_mul] at hsum
  have hbalance : p*B=R+(b:Int) := by
    dsimp [B,R,p]
    change (coeffs (.far::u)).p*((a:Int)+2)-(coeffs (.far::u)).q*W+(coeffs (.far::u)).offset=(b:Int)+2 at hfst
    rw [Int.mul_add]
    omega
  have hP : (0:Int)≤2^m := Int.pow_nonneg (by decide)
  change B=gridFirst p R (2^n) rho
  apply grid_first_eq (K:=10*(2:Int)^m)
  · have hh := (coeff_pos (.far::u)).1
    change 1≤p at hh
    omega
  · exact Int.pow_pos (by decide)
  · omega
  · omega
  · exact grid_capacity hw
  · exact hmod

def gridFeederSums (m n : Nat) (W L rho : Int) : List Int :=
  (boundedWords (gridDepth m n+1)).map fun w =>
    if wordWeight w<gridDepth m n then generalSumCandidate w W (2^m) L
    else prefixGridCandidate w W (2^n) rho

theorem guarded_grid_roster {w : List Letter} {a d A D m n : Nat} {L rho : Int}
    (hs : Guarded w a d A D)
    (hfirst : w=[] ∨ ∃ u, w=.far::u)
    (ht : 7*((A:Int)+2)+L=16*(2:Int)^m)
    (hcap : 7*(A+D+5)<64*2^m)
    (hmod : (((a:Int)+2)+((d:Int)+3))%(2:Int)^n=rho%2^n) :
    ((a:Int)+2)+((d:Int)+3)∈gridFeederSums m n ((d:Int)+3) L rho := by
  unfold gridFeederSums
  rw [List.mem_map]
  by_cases hshort : wordWeight w<gridDepth m n
  · refine ⟨w,boundedWords_complete _ _ (by omega),?_⟩
    rw [if_pos hshort]
    exact (general_exact_candidate (guarded_eval hs) ht).symm
  · obtain ⟨u,v,hw,hu,hu'⟩ := first_crossing (gridDepth m n) w (by omega)
    have htwo : 2≤gridDepth m n := by unfold gridDepth; omega
    cases u with
    | nil => simp [wordWeight] at hu; omega
    | cons l u =>
      have hf : l=.far := by
        rcases hfirst with hn | ⟨z,hz⟩
        · rw [hn] at hw; simp at hw
        · rw [hz] at hw
          exact (List.cons.inj (by simpa using hw)).1.symm
      subst l
      rw [hw] at hs
      refine ⟨.far::u,boundedWords_complete _ _ hu',?_⟩
      rw [if_neg (by omega)]
      exact (guarded_prefix_grid hs hcap hu hmod).symm

def gridAnchorRoster (k c n : Nat) (rho : Int) : List Int :=
  let m := 24*k+21
  (List.range (m+2)).flatMap fun (h : Nat) =>
    let C : Int := (c:Int)+3+(h:Int)
    (gridFeederSums m n ((2:Int)^h*((c:Int)+3)) (42*(k:Int)+44) (rho+C)).map
      (fun B => B-C)

theorem source_guarded_grid_roster {w : List Letter} {k r c A D n : Nat} {rho : Int}
    (hc : c=1∨c=2) (hs : Guarded w r c A D)
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hcap : 7*(A+D+5)<64*2^(24*k+21))
    (hmod : ((r:Int)+2)%(2:Int)^n=rho%2^n) :
    (r:Int)+2∈gridAnchorRoster k c n rho := by
  obtain ⟨h,a,d,v,h0,hv,hfirst⟩ := guarded_leading hs
  obtain ⟨hh,_⟩ := leading_scale_bound hc h0 hv hcap
  have ⟨hrank,hw⟩ := highBalance h0
  let m := 24*k+21
  let W : Int := (d:Int)+3
  let L : Int := 42*(k:Int)+44
  let C : Int := (c:Int)+3+(h:Int)
  have ht' : 7*((A:Int)+2)+L=16*(2:Int)^m := by
    have hz : (7:Int)*(A:Int)+42*(k:Int)+58=16*(2:Int)^m := by
      dsimp [m]; exact_mod_cast ht
    dsimp [L]; omega
  have hB : (a:Int)+2+W=(r:Int)+2+C := by dsimp [W,C]; omega
  have hmod' : ((a:Int)+2+W)%(2:Int)^n=(rho+C)%2^n := by
    rw [hB,Int.add_emod ((r:Int)+2),Int.add_emod rho,hmod]
  have hmem : (a:Int)+2+W∈gridFeederSums m n W L (rho+C) :=
    guarded_grid_roster hv hfirst ht' hcap hmod'
  have hW : W=(2:Int)^h*((c:Int)+3) := by dsimp [W]; exact_mod_cast hw
  unfold gridAnchorRoster
  dsimp only
  rw [List.mem_flatMap]
  refine ⟨h,List.mem_range.mpr (by omega),?_⟩
  rw [List.mem_map]
  refine ⟨(a:Int)+2+W,?_,?_⟩
  · rw [←hW]; exact hmem
  · change (a:Int)+2+W-C=(r:Int)+2
    omega

theorem source_interior_grid_roster {k r c A D R n : Nat} {rho : Int}
    (hc : c=1∨c=2) (hs : SourceInterior r c A D)
    (hf : CounterMove A D R 1) (hne : A≠D)
    (hd : 7*R+168*k+190=2^(24*k+27))
    (hmod : ((r:Int)+2)%(2:Int)^n=rho%2^n) :
    (r:Int)+2∈gridAnchorRoster k c n rho := by
  have boundary {R' C' : Nat} (hm : CounterMove A D R' C') (hc' : C'=1) :
      R'=4*A+6 ∧ D≤3*A+1 := by cases hm <;> omega
  have hb := boundary hf rfl
  rw [show 24*k+27=(24*k+21)+6 by omega,Nat.pow_add,
      show (2:Nat)^6=64 by decide,Nat.mul_comm] at hd
  obtain ⟨w,hw⟩ := source_guarded hs
  exact source_guarded_grid_roster hc hw (by omega) (by omega) hmod

theorem gridFeederSums_count (m n : Nat) (W L rho : Int) :
    (gridFeederSums m n W L rho).length+1=fib (gridDepth m n+4) := by
  unfold gridFeederSums
  rw [List.length_map]
  exact boundedWords_count (gridDepth m n+1)

private theorem flat_length {α β : Type} (f : α → List β) (xs : List α) (B : Nat)
    (h : ∀ a, (f a).length=B) :
    (xs.flatMap f).length=xs.length*B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [h,ih]
    omega

theorem gridAnchorRoster_count (k c n : Nat) (rho : Int) :
    (gridAnchorRoster k c n rho).length =
      (24*k+23)*(fib (gridDepth (24*k+21) n+4)-1) := by
  unfold gridAnchorRoster
  dsimp only
  rw [flat_length _ _ (fib (gridDepth (24*k+21) n+4)-1),List.length_range]
  intro h
  rw [List.length_map]
  have hc := gridFeederSums_count (24*k+21) n ((2:Int)^h*((c:Int)+3)) (42*(k:Int)+44) (rho+((c:Int)+3+(h:Int)))
  omega

#print axioms grid_capacity
#print axioms guarded_prefix_grid
#print axioms source_interior_grid_roster
#print axioms gridAnchorRoster_count
end BB6.Agent2F321WordAffine
