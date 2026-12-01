import G16Rectangle

namespace G16MassRoot
open Agent27.G16 G16MassWords G16MassBridge G16Rectangle

def prefixSafe (n : Nat) : Prop := ∀ i<n, Safe (sourceOrbit i)

def padTo (s : List Nat) (N : Nat) : List Nat :=
  s++List.replicate (N-s.length) 0

theorem valid_length_le_sum (s : List Nat) (h : Valid s) : s.length≤s.sum := by
  induction s with
  | nil => exact False.elim h
  | cons x xs ih =>
    cases xs with
    | nil => simpa [Valid] using h
    | cons y ys =>
      have hx : 2≤x ∧ Valid (y::ys) := h
      have hh := ih hx.2
      simp only [List.length_cons,List.sum_cons] at *
      omega

theorem pad_length (s : List Nat) (N : Nat) (h : s.length≤N) :
    (padTo s N).length=N := by
  simp [padTo]
  omega

theorem row_source_safe (s : List Nat) (N : Nat)
    (hv : Valid s) (hl : 2≤s.length) (hs : Safe s)
    (hN : s.sum+8+s.length<N) :
    row (padTo s N) (.carry 4)=some (padTo (sourceStep s) N,.quiet) := by
  cases s with
  | nil => simp at hl
  | cons a xs =>
    cases xs with
    | nil => simp at hl
    | cons b xs =>
      have hd : DriveSafe (a::b::xs) (.carry 4) := by
        intro p hp
        apply hs p
        simpa [source_drive] using hp
      have hb : (a::b::xs).sum+signalMass (.carry 4)<N-(a::b::xs).length := by
        simp only [signalMass]
        omega
      obtain ⟨j,hj⟩ := row_pad_safe (a::b::xs) (.carry 4) _ hv hd hb
      rw [source_drive] at hj
      change row (padTo (a::b::xs) N) (.carry 4)=some
        (sourceStep (a::b::xs)++List.replicate j 0,.quiet) at hj
      have hh := row_length _ _ _ _ hj
      rw [pad_length _ _ (by omega)] at hh
      simp only [List.length_append,List.length_replicate] at hh
      have he : j=N-(sourceStep (a::b::xs)).length := by omega
      simpa [padTo,he] using hj

theorem row_source_hit (s : List Nat) (N : Nat)
    (hv : Valid s) (hl : 2≤s.length) (hs : ¬ Safe s)
    (hN : s.sum+8+s.length<N) :
    row (padTo s N) (.carry 4)=none := by
  cases s with
  | nil => simp at hl
  | cons a xs =>
    cases xs with
    | nil => simp at hl
    | cons b xs =>
      have hh : ∃ p k : Nat, sourceTopP (a::b::xs)=some p ∧ p+2=2^k := by
        by_cases h : ∃ p k : Nat, sourceTopP (a::b::xs)=some p ∧ p+2=2^k
        · exact h
        · exfalso
          apply hs
          intro p hp k hk
          exact h ⟨p,k,hp,hk⟩
      have hd : ∃ p k : Nat,(drive (.carry 4) (a::b::xs)).2=some p ∧ p+2=2^k := by
        simpa [source_drive] using hh
      have hb : (a::b::xs).sum+signalMass (.carry 4)<N-(a::b::xs).length := by
        simp only [signalMass]
        omega
      exact row_pad_hit _ _ _ hv hd hb

theorem rows_append (w v : List Signal) (xs : List Nat) :
    rows (w++v) xs = (do
      let (ys,a) ← rows w xs
      let (zs,b) ← rows v ys
      pure (zs,a++b)) := by
  induction w generalizing xs with
  | nil =>
    cases h : rows v xs with
    | none => simp [rows,h]
    | some p => rcases p with ⟨y,z⟩; simp [rows,h]
  | cons e es ih =>
    cases hr : row xs e with
    | none => simp [rows,hr]
    | some p =>
      rcases p with ⟨ys,z⟩
      cases h : rows es ys with
      | none => simp [rows,hr,ih,h]
      | some p =>
        rcases p with ⟨ts,a⟩
        cases hh : rows v ts with
        | none => simp [rows,hr,ih,h,hh]
        | some q => rcases q with ⟨us,b⟩; simp [rows,hr,ih,h,hh]

theorem replicate_plus {α : Type} (n m : Nat) (a : α) :
    List.replicate (n+m) a=List.replicate n a++List.replicate m a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega,List.replicate_succ,List.replicate_succ,ih]
    rfl

theorem prefixSafe_step (n : Nat) :
    prefixSafe (n+1) ↔ prefixSafe n ∧ Safe (sourceOrbit n) := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega),h n (by omega)⟩
  · rintro ⟨h,hn⟩ i hi
    by_cases he : i=n
    · simpa [he] using hn
    · exact h i (by omega)

theorem rows_of_prefixSafe (n N : Nat) (hN : 2*(19+8*n)<N)
    (hs : prefixSafe n) :
    rows (List.replicate n (.carry 4)) (padTo [9,10] N)=
      some (padTo (sourceOrbit n) N,List.replicate n .quiet) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ⟨hp,hn⟩ := (prefixSafe_step n).mp hs
    have hh := ih (by omega) hp
    have hv := orbit_valid_mass n hp
    have hl := valid_length_le_sum _ hv.1
    have hr := row_source_safe _ N hv.1 hv.2.1 hn (by omega)
    rw [replicate_plus,rows_append,hh]
    have hquiet : List.replicate (n+1) Signal.quiet=
        List.replicate n Signal.quiet++[.quiet] := by
      simpa using replicate_plus n 1 Signal.quiet
    simp [rows,hr,sourceOrbit,hquiet]

theorem prefixSafe_of_rows (n N : Nat) (hN : 2*(19+8*n)<N)
    (h : ∃ ys z, rows (List.replicate n (.carry 4)) (padTo [9,10] N)=some (ys,z)) :
    prefixSafe n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    obtain ⟨ys,z,h⟩ := h
    rw [replicate_plus,rows_append] at h
    cases hp : rows (List.replicate n (.carry 4)) (padTo [9,10] N) with
    | none => simp [hp] at h
    | some p =>
      rcases p with ⟨s,w⟩
      have hsafe := ih (by omega) ⟨s,w,hp⟩
      have hh := rows_of_prefixSafe n N (by omega) hsafe
      rw [hh] at hp
      have he := Option.some.inj hp
      have h1 := congrArg Prod.fst he
      have hv := orbit_valid_mass n hsafe
      have hl := valid_length_le_sum _ hv.1
      apply (prefixSafe_step n).mpr
      refine ⟨hsafe,?_⟩
      by_cases hn : Safe (sourceOrbit n)
      · exact hn
      · have hr := row_source_hit _ N hv.1 hv.2.1 hn (by omega)
        simp [hh,rows,hr] at h

theorem prefixSafe_iff_rectangle (n N : Nat) (hN : 2*(19+8*n)<N) :
    prefixSafe n ↔
      ∃ ys z, rows (List.replicate n (.carry 4)) (padTo [9,10] N)=some (ys,z) :=
  ⟨fun h => ⟨_,_,rows_of_prefixSafe n N hN h⟩,prefixSafe_of_rows n N hN⟩

theorem groups_base (n : Nat) :
    groups 0 (List.replicate n (.carry 4))=List.replicate n 8 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,groups,ih]

def massSeed (n : Nat) : List Nat :=
  (G16MassWords.run 10 0 (G16MassWords.run 9 0 (List.replicate n 8)).2.2).2.2

theorem columns_seed (n d : Nat) :
    (∃ ys z, columns ([9,10]++List.replicate d 0)
      (List.replicate n (.carry 4))=some (ys,z)) ↔ massSafe d (massSeed n) := by
  obtain ⟨a,u,ha,_⟩ := runUniform_pos 9 (List.replicate n (.carry 4)) (by decide)
  obtain ⟨b,v,hb,_⟩ := runUniform_pos 10 u (by decide)
  have hg := groups_runUniform (List.replicate n (.carry 4)) 9 0 0 a u (by simpa using ha)
  have hh := groups_runUniform u 10 0 0 b v (by simpa using hb)
  rw [groups_base] at hg
  rw [hg] at hh
  have hm : groups 0 v=massSeed n := hh
  rw [←hm,←virgin_columns_safe]
  simp only [List.cons_append,List.nil_append,columns,ha,hb,Option.bind_some]
  cases hc : columns (List.replicate d 0) v with
  | none => simp [hb,hc]
  | some p => rcases p with ⟨ys,z⟩; simp [hb,hc]

theorem prefixSafe_iff_mass (n d : Nat) (hd : 2*(19+8*n)<d+2) :
    prefixSafe n ↔ massSafe d (massSeed n) := by
  rw [prefixSafe_iff_rectangle n (d+2) hd]
  rw [rows_columns]
  have hp : padTo [9,10] (d+2)=[9,10]++List.replicate d 0 := by
    simp [padTo]
  rw [hp]
  exact columns_seed n d

def firstPrefix : Nat → List Nat
  | 0 => [17,9,23,9,23,9,23,9]
  | k+1 => firstPrefix k++[23,9,23,9]

def rootPrefix : Nat → List Nat
  | 0 => [25,18,75]
  | k+1 => rootPrefix k++[64]

theorem seed_first15 :
    G16MassWords.run 9 0 (List.replicate 15 8)=(7,0,firstPrefix 0) := by decide
theorem cycle_first8 :
    G16MassWords.run 7 0 (List.replicate 8 8)=(7,0,[23,9,23,9]) := by decide

theorem firstPrefix_exact (k : Nat) :
    G16MassWords.run 9 0 (List.replicate (15+8*k) 8)=(7,0,firstPrefix k) := by
  induction k with
  | zero => exact seed_first15
  | succ k ih =>
    rw [show 15+8*(k+1)=(15+8*k)+8 by omega,replicate_plus,G16MassWords.run_append,ih]
    have hc : G16MassWords.run 7 0 [8,8,8,8,8,8,8,8]=(7,0,[23,9,23,9]) := by decide
    simp [hc,firstPrefix]

theorem secondPrefix_exact (k : Nat) :
    G16MassWords.run 10 0 (firstPrefix k)=(14,0,rootPrefix k) := by
  induction k with
  | zero => exact seed_second
  | succ k ih =>
    rw [firstPrefix,G16MassWords.run_append,ih]
    simp [cycle_second,rootPrefix]

theorem massSeed_exact (k : Nat) : massSeed (15+8*k)=rootPrefix k := by
  simp [massSeed,firstPrefix_exact,secondPrefix_exact]

theorem massSafe_mono (d e : Nat) (w : List Nat) (h : d≤e)
    (hs : massSafe e w) : massSafe d w := by
  induction d generalizing e w with
  | zero => trivial
  | succ d ih =>
    cases e with
    | zero => omega
    | succ e =>
      exact ⟨hs.1,ih e (massNext w) (by omega) hs.2⟩

theorem global_safe_iff_mass :
    (∀ n,Safe (sourceOrbit n)) ↔ ∀ k d,massSafe d (rootPrefix k) := by
  constructor
  · intro h k d
    let D := d+2*(19+8*(15+8*k))+1
    have hs : prefixSafe (15+8*k) := fun i _ => h i
    have hm := (prefixSafe_iff_mass (15+8*k) D (by dsimp [D]; omega)).mp hs
    rw [massSeed_exact] at hm
    exact massSafe_mono d D _ (by dsimp [D]; omega) hm
  · intro h n
    let k := n
    let D := 2*(19+8*(15+8*k))+1
    have hm := h k D
    rw [←massSeed_exact] at hm
    have hs := (prefixSafe_iff_mass (15+8*k) D (by dsimp [D]; omega)).mpr hm
    exact hs n (by dsimp [k]; omega)

def sixAvoid : Nat → List Nat → Prop
  | 0,_ => True
  | d+1,w => w.head?≠some 6 ∧ sixAvoid d (massNext w)

theorem sixAvoid_iff_massSafe (d : Nat) (w : List Nat) (hg : GoodWord w) :
    massSafe (d+1) w ↔ sixAvoid d w := by
  induction d generalizing w with
  | zero =>
    cases w with
    | nil => simp [massSafe,sixAvoid]
    | cons u us =>
      have hu := hg.1
      simp [massSafe,sixAvoid]
      omega
  | succ d ih =>
    cases w with
    | nil =>
      have h : massNext []=[] := rfl
      simpa [massSafe,sixAvoid,h] using ih [] (by trivial)
    | cons u us =>
      have hu := hg.1
      have ht := hg.2
      by_cases he : u=6
      · subst u
        have hb : (massNext (6::us)).head?=some 4 := virgin_bad us
        simp [massSafe,sixAvoid,hb]
      · have hn := run_virgin_good u us hu he ht
        have hh := ih (massNext (u::us)) hn
        have hf : u≠4 := by omega
        simpa [massSafe,sixAvoid,he,hf] using hh

theorem rootPrefix_good (k : Nat) : GoodWord (rootPrefix k) := by
  induction k with
  | zero => simp [rootPrefix,GoodWord]
  | succ k ih =>
    cases h : rootPrefix k with
    | nil => simp [rootPrefix,h,GoodWord]
    | cons u us =>
      rw [h] at ih
      have hh : GoodWord (u::us) := ih
      simp only [rootPrefix,h,List.cons_append,GoodWord]
      exact ⟨hh.1,fun v hv => by
        simp only [List.mem_append,List.mem_singleton] at hv
        rcases hv with hv|rfl
        · exact hh.2 v hv
        · decide⟩

/-- All source times are safe iff no finite prefix of the simple mass
word produces a first group equal to six at any iterate. -/
theorem global_safe_iff_first_six :
    (∀ n,Safe (sourceOrbit n)) ↔ ∀ k d,sixAvoid d (rootPrefix k) := by
  rw [global_safe_iff_mass]
  constructor
  · intro h k d
    exact (sixAvoid_iff_massSafe d _ (rootPrefix_good k)).mp (h k (d+1))
  · intro h k d
    cases d with
    | zero => trivial
    | succ d => exact (sixAvoid_iff_massSafe d _ (rootPrefix_good k)).mpr (h k d)

#print axioms global_safe_iff_first_six
end G16MassRoot
