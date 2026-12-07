import SweepPumping
namespace BB6.Agent32Raw30OneREOneLAR67
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,false,3⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,true,1⟩)
  | 5,true => some (some ⟨true,false,3⟩)
  | _,_ => none

def o (n : Nat) : List Bool := rep [true] n
theorem o_add (a b : Nat) : o (a+b) = o a ++ o b := by
  induction a with
  | zero => simp [o,rep]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega]
    change true::o (a+b) = true::(o a++o b)
    rw [ih]
theorem o_append (a b : Nat) (L : List Bool) :
    o a++(o b++L)=o (a+b)++L := by
  rw [o_add,List.append_assoc]

def F (a : Nat) (L R : List Bool) : Z0 := ⟨5,true::(o a++L),false::R⟩
def E (L R : List Bool) : Z0 := ⟨4,R.headD false::L,R.tail⟩

theorem fEnter (R : List Bool) :
    run0 table 6 (F 2 [] R) = some (E [true,true] (true::true::true::false::R)) := rfl
theorem fExit (R : List Bool) :
    run0 table 13 (F 1 [] R) = some (F 2 [] (true::R)) := rfl
theorem ePair (L R : List Bool) :
    run0 table 6 (E L (true::true::R)) = some (E (true::true::L) R) := rfl
theorem eCross (L R : List Bool) :
    run0 table 3 (E L (true::false::true::R)) = some (E (true::true::false::L) R) := rfl
theorem eStop (L U : List Bool) (hU : U.headD false = false) :
    run0 table 2 (E (true::true::L) U) =
      some ⟨5,true::L,false::true::U.tail⟩ := by
  cases U with
  | nil => rfl
  | cons b R => cases b <;> first | rfl | contradiction

theorem dScan (a : Nat) (L R : List Bool) :
    run0 table a ⟨3,o a++L,R⟩ = some ⟨3,L,o a++R⟩ := by
  simpa [o] using sweepL table 3 [] [] [true] [true] 1
    (by intro L R; rfl) a L R

theorem fInside (a b : Nat) (L R : List Bool) :
    run0 table (a+6) (F a (false::(o (b+3)++L)) R) =
      some (F b L (o (a+3)++false::R)) := by
  have h0 : run0 table 1 (F a (false::(o (b+3)++L)) R) =
      some ⟨3,o a++false::(o (b+3)++L),true::false::R⟩ := rfl
  have h1 := dScan a (false::(o (b+3)++L)) (true::false::R)
  have h2 : run0 table 5 ⟨3,false::(o (b+3)++L),o a++true::false::R⟩ =
      some ⟨5,true::(o b++L),false::true::true::(o a++true::false::R)⟩ := rfl
  have hr : true::true::(o a++true::false::R)=o (a+3)++false::R := by
    change o 2 ++ (o a ++ (o 1 ++ false::R)) = _
    rw [o_append a 1,o_append 2 (a+1),show 2+(a+1)=a+3 by omega]
  have h := join0 (join0 h0 h1) h2
  rw [show 1+a+5=a+6 by omega,hr] at h
  exact h

theorem ePairs (k : Nat) (L R : List Bool) :
    run0 table (6*k) (E L (o (2*k)++R)) =
      some (E (o (2*k)++L) R) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h := join0 (ePair L (o (2*k)++R)) (ih (true::true::L))
    have hL : o (2*k)++true::true::L = o (2*(k+1))++L := by
      change o (2*k)++(o 2++L) = _
      rw [o_append,show 2*k+2=2*(k+1) by omega]
    rw [hL,show 6+6*k=6*(k+1) by omega] at h
    have hR : o (2*(k+1))++R=true::true::(o (2*k)++R) := by
      rw [show 2*(k+1)=2*k+2 by omega]
      rfl
    rw [hR]
    exact h

def pack : List Nat → List Bool → List Bool
  | [],R => R
  | n::P,R => o n++false::pack P R
def word (xs : List Nat) : List Bool := pack xs [true]
def root (xs : List Nat) : Z0 := F 2 [] (word xs)
def frontN (P : List Nat) (m : Nat) : Nat := P.headD (m+2)
def tailNs (P : List Nat) (m : Nat) : List Nat :=
  match P with
  | [] => []
  | _::Ps => Ps++[m+2]
def bump : List Nat → List Nat
  | [] => []
  | n::ns => (n+1)::ns

theorem pack_append (P Q : List Nat) (R : List Bool) :
    pack (P++Q) R = pack P (pack Q R) := by
  induction P with
  | nil => rfl
  | cons n P ih => simp only [List.cons_append,pack,ih]
theorem pack_bump (P : List Nat) (h : P ≠ []) (R : List Bool) :
    true::pack P R = pack (bump P) R := by
  cases P with
  | nil => contradiction
  | cons n P => rfl
theorem front_tail (P : List Nat) (m : Nat) :
    frontN P m :: tailNs P m = P++[m+2] := by
  cases P <;> rfl
theorem pack_front (P : List Nat) (m : Nat) (R : List Bool) :
    pack (P++[m+2]) R = o (frontN P m)++false::pack (tailNs P m) R := by
  rw [← front_tail P m]
  rfl
theorem front_ge (P : List Nat) (m : Nat)
    (hp : ∀ n ∈ P, 4 ≤ n ∧ n%2=0) (hm : m%2=1) :
    3 ≤ frontN P m := by
  cases P with
  | nil => simp [frontN]; omega
  | cons n P =>
    have h := (hp n (by simp)).1
    simpa [frontN] using (show 3≤n by omega)

theorem pack_starts (P : List Nat) (m : Nat) (U : List Bool)
    (hp : ∀ n ∈ P, 4≤n ∧ n%2=0) (hm : m%2=1) :
    ∃ W, pack P (o m++U)=true::W := by
  cases P with
  | nil =>
    cases m with
    | zero => omega
    | succ k => exact ⟨o k++U,rfl⟩
  | cons n P =>
    have h := (hp n (by simp)).1
    cases n with
    | zero => omega
    | succ k => exact ⟨o k++false::pack P (o m++U),rfl⟩

/-- Consume an arbitrary even prefix, then the first odd run; unwind the
    buried prefix.  The unprocessed suffix is an arbitrary opaque tail. -/
theorem phase (P : List Nat) (m : Nat) (U W L : List Bool)
    (hp : ∀ n ∈ P, 4 ≤ n ∧ n%2=0)
    (hm : m%2=1) (hU : U.headD false=false)
    (hw : pack P (o m++U)=true::W) :
    ∃ c, c + frontN P m = 4*(P.sum+m)+1 ∧
      run0 table c (E (true::true::L) W) =
        some (F (frontN P m-3) L (pack (tailNs P m) (true::U.tail))) := by
  induction P generalizing W L with
  | nil =>
    let k := m/2
    have hk : m=2*k+1 := by dsimp [k]; omega
    have hW : W=o (2*k)++U := by
      change o m++U=true::W at hw
      rw [hk] at hw
      exact (List.cons.inj hw).2.symm
    have h1 := ePairs k (true::true::L) U
    have hl : o (2*k)++true::true::L = true::true::(o (2*k)++L) := by
      change o (2*k)++(o 2++L) = o 2++(o (2*k)++L)
      rw [o_append,o_append,show 2*k+2=2+2*k by omega]
    rw [hl] at h1
    have h2 := eStop (o (2*k)++L) U hU
    have h := join0 h1 h2
    refine ⟨6*k+2,?_,?_⟩
    · simp [frontN]; omega
    · rw [hW,show frontN [] m-3=2*k by simp [frontN]; omega]
      exact h
  | cons n P ih =>
    have hn := hp n (by simp)
    have hp' : ∀ x ∈ P, 4≤x ∧ x%2=0 := by
      intro x hx; exact hp x (by simp [hx])
    obtain ⟨W',hw'⟩ := pack_starts P m U hp' hm
    let k := n/2-1
    have hk : n=2*k+2 := by dsimp [k]; omega
    have hW : W=o (2*k+1)++false::true::W' := by
      change o n++false::pack P (o m++U)=true::W at hw
      rw [hk,hw'] at hw
      exact (List.cons.inj hw).2.symm
    have h1 := ePairs k (true::true::L) (true::false::true::W')
    have hL : o (2*k)++true::true::L=o n++L := by
      change o (2*k)++(o 2++L)=_
      rw [o_append,← hk]
    rw [hL] at h1
    have hIn : o (2*k)++true::false::true::W' =
        o (2*k+1)++false::true::W' := by
      change o (2*k)++(o 1++false::true::W')=_
      rw [o_append]
    rw [hIn] at h1
    have h2 := eCross (o n++L) W'
    obtain ⟨c,hc,h3⟩ := ih W' (false::(o n++L)) hp' hw'
    have hF := front_ge P m hp' hm
    have h4 := fInside (frontN P m-3) (n-3) L (pack (tailNs P m) (true::U.tail))
    rw [show n-3+3=n by omega,show frontN P m-3+3=frontN P m by omega,
      ← pack_front P m (true::U.tail)] at h4
    have h := join0 (join0 (join0 h1 h2) h3) h4
    refine ⟨6*k+3+c+(frontN P m-3+6),?_,?_⟩
    · change 6*k+3+c+(frontN P m-3+6)+n=4*(n+P.sum+m)+1
      omega
    · rw [hW]
      exact h

theorem rootMacro (P : List Nat) (m : Nat) (U : List Bool)
    (hp : ∀ n ∈ P, 4≤n ∧ n%2=0)
    (hm : m%2=1) (hU : U.headD false=false) :
    run0 table (32+4*(P.sum+m)) (F 2 [] (pack P (o m++U))) =
      some (F 2 [] (pack (bump (P++[m+2])) (true::U.tail))) := by
  obtain ⟨W,hw⟩ := pack_starts P m U hp hm
  have h0 := fEnter (pack P (o m++U))
  rw [hw] at h0
  have h1 := ePair [true,true] (true::false::true::W)
  have h2 := eCross [true,true,true,true] W
  obtain ⟨c,hc,h3⟩ := phase P m U W (false::o 4) hp hm hU hw
  have hF := front_ge P m hp hm
  have h4 := fInside (frontN P m-3) 1 [] (pack (tailNs P m) (true::U.tail))
  rw [show frontN P m-3+3=frontN P m by omega,
    ← pack_front P m (true::U.tail)] at h4
  have h5 := fExit (pack (P++[m+2]) (true::U.tail))
  rw [pack_bump (P++[m+2]) (by simp) (true::U.tail)] at h5
  have h := join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5
  rw [show 6+6+3+c+(frontN P m-3+6)+13=32+4*(P.sum+m) by omega] at h
  rw [hw]
  exact h

def Good (xs : List Nat) : Prop := (∀ n ∈ xs, 3≤n) ∧ xs.sum%2=0

theorem splitOdd (xs : List Nat) :
    (∀ n ∈ xs, n%2=0) ∨
      ∃ P m S, xs=P++m::S ∧ (∀ n ∈ P, n%2=0) ∧ m%2=1 := by
  induction xs with
  | nil => exact Or.inl (by simp)
  | cons n xs ih =>
    by_cases hn : n%2=0
    · rcases ih with h | ⟨P,m,S,hs,hp,hm⟩
      · exact Or.inl (by
          intro k hk
          simp only [List.mem_cons] at hk
          rcases hk with rfl | hk
          · exact hn
          · exact h k hk)
      · refine Or.inr ⟨n::P,m,S,by simp [hs],?_,hm⟩
        intro k hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact hn
        · exact hp k hk
    · exact Or.inr ⟨[],n,xs,rfl,by simp,by omega⟩

theorem sum_even (xs : List Nat) (h : ∀ n ∈ xs, n%2=0) :
    xs.sum%2=0 := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    have hn := h n (by simp)
    have ht := ih (by intro k hk; exact h k (by simp [hk]))
    simp only [List.sum_cons]
    omega

theorem bump_ge (xs : List Nat) (h : ∀ n ∈ xs, 3≤n) :
    ∀ n ∈ bump xs, 3≤n := by
  cases xs with
  | nil => simp [bump]
  | cons a xs =>
    intro n hn
    simp only [bump,List.mem_cons] at hn
    rcases hn with rfl | hn
    · have ha := h a (by simp); omega
    · exact h n (by simp [hn])
theorem bump_sum (xs : List Nat) (h : xs≠[]) :
    (bump xs).sum=xs.sum+1 := by
  cases xs with
  | nil => contradiction
  | cons n xs => simp only [bump,List.sum_cons]; omega

/-- An odd terminal sentinel is never lost: if a nonterminal odd run is
    selected, even total interior mass forces a nonempty interior suffix. -/
theorem return_good (xs : List Nat) (hx : Good xs) :
    ∃ ys c, Good ys ∧ 0<c ∧ run0 table c (root xs)=some (root ys) := by
  rcases splitOdd xs with he | ⟨P,m,S,hs,hpe,hm⟩
  · have hp : ∀ n ∈ xs, 4≤n ∧ n%2=0 := by
      intro n hn
      have ha := hx.1 n hn
      have hb := he n hn
      exact ⟨by omega,hb⟩
    let ys := bump (xs++[3])
    have hge : ∀ n ∈ ys, 3≤n := by
      apply bump_ge
      intro n hn
      simp only [List.mem_append,List.mem_singleton] at hn
      rcases hn with hn | rfl
      · exact hx.1 n hn
      · omega
    have hsum : ys.sum=xs.sum+4 := by
      dsimp [ys]
      rw [bump_sum _ (by simp),List.sum_append]
      simp <;> omega
    refine ⟨ys,32+4*(xs.sum+1),⟨hge,by rw [hsum]; have h := hx.2; omega⟩,by omega,?_⟩
    exact rootMacro xs 1 [] hp (by decide) rfl
  · subst xs
    have hp : ∀ n ∈ P, 4≤n ∧ n%2=0 := by
      intro n hn
      have ha := hx.1 n (by simp [hn])
      have hb := hpe n hn
      exact ⟨by omega,hb⟩
    have hm3 : 3≤m := hx.1 m (by simp)
    have hS : S≠[] := by
      intro h
      subst S
      have he := sum_even P hpe
      have h := hx.2
      simp only [List.sum_append,List.sum_cons,List.sum_nil] at h
      omega
    have hsge : ∀ n ∈ S, 3≤n := by
      intro n hn
      exact hx.1 n (by simp [hn])
    let ys := bump (P++[m+2]) ++ bump S
    have hg1 : ∀ n ∈ bump (P++[m+2]), 3≤n := by
      apply bump_ge
      intro n hn
      simp only [List.mem_append,List.mem_singleton] at hn
      rcases hn with hn | rfl
      · have := (hp n hn).1; omega
      · omega
    have hg2 := bump_ge S hsge
    have hge : ∀ n ∈ ys, 3≤n := by
      intro n hn
      change n ∈ bump (P++[m+2]) ++ bump S at hn
      simp only [List.mem_append] at hn
      exact hn.elim (hg1 n) (hg2 n)
    have hsum : ys.sum=(P++m::S).sum+4 := by
      dsimp [ys]
      rw [List.sum_append,bump_sum _ (by simp),bump_sum _ hS,List.sum_append,List.sum_append]
      simp only [List.sum_cons,List.sum_nil]; omega
    have h := rootMacro P m (false::word S) hp hm rfl
    change run0 table (32+4*(P.sum+m)) (F 2 [] (pack P (o m++false::word S))) =
      some (F 2 [] (pack (bump (P++[m+2])) (true::word S))) at h
    rw [show o m++false::word S=pack (m::S) [true] by rfl,
      ← pack_append P (m::S) [true]] at h
    have hr : true::word S=word (bump S) := pack_bump S hS [true]
    rw [hr] at h
    change run0 table (32+4*(P.sum+m)) (root (P++m::S)) =
      some (F 2 [] (pack (bump (P++[m+2])) (pack (bump S) [true]))) at h
    rw [← pack_append (bump (P++[m+2])) (bump S) [true]] at h
    refine ⟨ys,32+4*(P.sum+m),⟨hge,by rw [hsum]; have h := hx.2; omega⟩,by omega,h⟩

theorem seed : run0 table 8 ⟨0,[],[]⟩ = some (root []) := rfl
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t xs, k≤t ∧ Good xs ∧
      run0 table t ⟨0,[],[]⟩=some (root xs) := by
    intro k
    induction k with
    | zero => exact ⟨8,[],by omega,⟨by simp,by decide⟩,seed⟩
    | succ k ih =>
      obtain ⟨t,xs,ht,hx,hr⟩ := ih
      obtain ⟨ys,c,hy,hc,hs⟩ := return_good xs hx
      exact ⟨t+c,ys,by omega,hy,join0 hr hs⟩
  intro n
  obtain ⟨t,xs,ht,_,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project=some (root xs) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms rootMacro
#print axioms never
end BB6.Agent32Raw30OneREOneLAR67
