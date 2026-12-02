import AppendHazard

namespace Agent27.G16.ChargeSourceClock
open Agent27.G16 G16MassWords G16MassBridge G16MassRoot G16Rectangle

/-- Raw additions not yet absorbed by an active group. -/
def tailMass : Nat → List Signal → Nat
  | a,[] => a
  | a,.quiet::es => tailMass a es
  | a,.add n::es => tailMass (a+n) es
  | _,.carry _::es => tailMass 0 es

/-- Strengthen the existing grouped-output identity to preserve BOTH
terminal state and pending mass, rather than only emitted groups. -/
theorem groups_run_full (w : List Signal) (x a b y : Nat) (out : List Signal)
    (h : runUniform (x+a) w=some (y,out)) :
    ∃ z c, G16MassWords.run x b (groups a w)=(z,c,groups b out) ∧
      y=z+tailMass a w ∧ c=tailMass b out := by
  induction w generalizing x a b y out with
  | nil =>
    simp [runUniform] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨x,b,rfl,rfl,rfl⟩
  | cons e es ih =>
    cases e with
    | quiet =>
      simp only [runUniform,uniformOrd] at h
      cases hr : runUniform (x+a) es with
      | none => simp [hr] at h
      | some p =>
        rcases p with ⟨z,zs⟩
        simp [hr] at h
        obtain ⟨rfl,rfl⟩ := h
        simpa [groups,tailMass] using ih x a b z zs hr
    | add n =>
      have ha : x+a+n=x+(a+n) := by omega
      simp only [runUniform,uniformOrd,ha] at h
      cases hr : runUniform (x+(a+n)) es with
      | none => simp [hr] at h
      | some p =>
        rcases p with ⟨z,zs⟩
        simp [hr] at h
        obtain ⟨rfl,rfl⟩ := h
        simpa [groups,tailMass] using ih x (a+n) b z zs hr
    | carry c =>
      by_cases hz : x+a+c=0
      · simp [runUniform,uniformOrd,hz] at h
      · by_cases he : (x+a+c)%2=0
        · let z := (x+a+c)/2+1
          let d := (x+a+c)/2-1
          have hp : d+4=(x+a+c)/2+3 := by dsimp [d]; omega
          simp only [runUniform,uniformOrd,hz,if_false,he,if_true] at h
          change (runUniform z es).map (fun r => (r.1,.carry d::r.2))=some (y,out) at h
          cases hr : runUniform z es with
          | none => simp [hr] at h
          | some p =>
            rcases p with ⟨t,ts⟩
            simp [hr] at h
            obtain ⟨rfl,rfl⟩ := h
            obtain ⟨q,f,hq,ht,hf⟩ := ih z 0 0 t ts (by simpa using hr)
            have hs := step_even_uniform x a c (by omega) he
            refine ⟨q,f,?_,ht,hf⟩
            simp only [groups,G16MassWords.run,hs,Bool.false_eq_true,if_false]
            change (let (j,k,vs) := G16MassWords.run z 0 (groups 0 es);
                (j,k,(b+((x+a+c)/2+3))::vs)) =
              (q,f,(b+d+4)::groups 0 ts)
            rw [hq]
            simp only
            congr 2
            omega
        · let z := (x+a+c+7)/2
          let d := (x+a+c+1)/2
          simp only [runUniform,uniformOrd,hz,if_false,he] at h
          change (runUniform z es).map (fun r => (r.1,.add d::r.2))=some (y,out) at h
          cases hr : runUniform z es with
          | none => simp [hr] at h
          | some p =>
            rcases p with ⟨t,ts⟩
            simp [hr] at h
            obtain ⟨rfl,rfl⟩ := h
            obtain ⟨q,f,hq,ht,hf⟩ := ih z 0 (b+d) t ts (by simpa using hr)
            have hs := step_odd_uniform x a c he
            refine ⟨q,f,?_,ht,hf⟩
            simpa [groups,G16MassWords.run,hs,z,d] using hq

theorem tail_replicate_quiet (n a : Nat) :
    tailMass a (List.replicate n .quiet)=a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,tailMass,ih]

theorem tail_replicate_carry (n c : Nat) :
    tailMass 0 (List.replicate n (.carry c))=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,tailMass,ih]

/-- Binary weighted terminal digits telescope the pending input and
output mass across a finite rectangular column tower. -/
theorem columns_charge (d : Nat) (w z : List Signal) (ys : List Nat)
    (h : columns (List.replicate d 0) w=some (ys,z)) :
    Agent27.G16.weighted ys+2^d*tailMass 0 z =
      tailMass 0 w+AppendCharge.weighted (AppendCharge.charges d (groups 0 w)) := by
  induction d generalizing w z ys with
  | zero =>
    simp [columns] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [Agent27.G16.weighted,AppendCharge.charges,AppendCharge.weighted]
  | succ d ih =>
    simp only [List.replicate_succ,columns] at h
    cases hr : runUniform 0 w with
    | none => simp [hr] at h
    | some p =>
      rcases p with ⟨y,out⟩
      cases hc : columns (List.replicate d 0) out with
      | none => simp [hr,hc] at h
      | some q =>
        rcases q with ⟨ts,vs⟩
        simp [hr,hc] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨x,b,hx,hy,hb⟩ := groups_run_full w 0 0 0 y out (by simpa using hr)
        have hrec := ih out vs ts hc
        have hp : (2:Nat)^(d+1)*tailMass 0 vs=2*(2^d*tailMass 0 vs) := by
          rw [Nat.pow_succ]
          ac_rfl
        simp only [Agent27.G16.weighted,AppendCharge.charges,AppendCharge.weighted,
          AppendCharge.oneCharge,massNext,hx,hp]
        omega

theorem weighted_pad (s : List Nat) (n : Nat) :
    Agent27.G16.weighted (s++List.replicate n 0)=Agent27.G16.weighted s := by
  induction s with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,Agent27.G16.weighted,ih]
  | cons x xs ih => simp [Agent27.G16.weighted,ih]

/-- Exact source positional scalar from the first two grouped transfers
and the higher charge profile. This is a quantitative equality,
stronger than the existing Boolean safety equivalence. -/
theorem source_weighted_of_groups (n d x b y c : Nat) (v w : List Nat)
    (hN : 2*(19+8*n)<d+2) (hs : prefixSafe n)
    (h1 : G16MassWords.run 9 0 (List.replicate n 8)=(x,b,v))
    (h2 : G16MassWords.run 10 0 v=(y,c,w)) :
    Agent27.G16.weighted (sourceOrbit n)+6 =
      6+x+2*(y+b)+4*c+4*AppendCharge.weighted (AppendCharge.charges d w) := by
  let base := List.replicate n (.carry 4)
  obtain ⟨xraw,u,hu,_⟩ := runUniform_pos 9 base (by decide)
  obtain ⟨yraw,z,hz,_⟩ := runUniform_pos 10 u (by decide)
  obtain ⟨x',b',hh1,hx,hb⟩ := groups_run_full base 9 0 0 xraw u (by simpa using hu)
  have he : groups 0 base=List.replicate n 8 := groups_base n
  rw [he,h1] at hh1
  have heq : x=x' ∧ b=b' ∧ v=groups 0 u := by simpa using hh1
  obtain ⟨rfl,rfl,hv⟩ := heq
  have hxraw : xraw=x' := by
    have ht : tailMass 0 base=0 := tail_replicate_carry n 4
    omega
  obtain ⟨y',c',hh2,hy,hc⟩ := groups_run_full u 10 0 0 yraw z (by simpa using hz)
  rw [←hv,h2] at hh2
  have heq2 : y=y' ∧ c=c' ∧ w=groups 0 z := by simpa using hh2
  obtain ⟨rfl,rfl,hw⟩ := heq2
  have hyraw : yraw=y'+b' := by omega
  have hrows := rows_of_prefixSafe n (d+2) hN hs
  rw [rows_columns] at hrows
  have hp : padTo [9,10] (d+2)=[9,10]++List.replicate d 0 := by simp [padTo]
  rw [hp] at hrows
  change columns ([9,10]++List.replicate d 0) base=
    some (padTo (sourceOrbit n) (d+2),List.replicate n .quiet) at hrows
  simp only [List.cons_append,List.nil_append,columns,hu,hz,Option.bind_some] at hrows
  cases htail : columns (List.replicate d 0) z with
  | none => simp [htail] at hrows
  | some q =>
    rcases q with ⟨ys,out⟩
    simp [htail] at hrows
    obtain ⟨hst,hout⟩ := hrows
    have hcharge := columns_charge d z out ys htail
    rw [hout,tail_replicate_quiet,←hw] at hcharge
    have hweight := congrArg Agent27.G16.weighted hst
    simp only [Agent27.G16.weighted,padTo,weighted_pad] at hweight
    omega

#print axioms groups_run_full
#print axioms columns_charge
#print axioms source_weighted_of_groups
end Agent27.G16.ChargeSourceClock
