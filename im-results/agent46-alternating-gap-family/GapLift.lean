import GapOrbit
namespace BB6Coverage.Agent46Gap

def appendStop (s : ScanEnd) (U : List Bool) : ScanEnd :=
  match s with
  | .exit G a T => .exit G a (T ++ U)
  | .halt G T => .halt G (T ++ U)

def appendScan (s : ScanResult) (U : List Bool) : ScanResult :=
  ⟨s.cost, appendStop s.stop U⟩

theorem scan_append_tail (v : Variant) (p : Phase) (G : List Nat) (T U : List Bool) :
    scan v p G (T ++ U) = appendScan (scan v p G T) U := by
  fun_induction scan v p G T <;> simp_all [scan, appendScan, appendStop, bump]

theorem scan3 (v : Variant) (G : List Nat) :
    scan v .a (3::G) [false] = bump 4 (appendScan (scan v .a G []) [false,false,false]) := by
  rw [scan, ← scan_append_tail]
  rfl

theorem scan200 (v : Variant) (G : List Nat) :
    scan v .a (2::0::0::G) [false] = bump 9 (appendScan (scan v .a G []) [true,false,false]) := by
  rw [scan, scan, ← scan_append_tail]
  simp [bump] <;> omega

-- A tail of even length before the final false gives an odd decoding.
theorem decode_odd_lift (a : First) (G : List Nat) (P : List Bool)
    (hp : P.length % 2 = 0) :
    ∃ c x W, decode a G (P++[false]) = (c,x::W) ∧
      decode a G (P++[false,false,false]) = (c+6,3::x::W) ∧
      decode a G (P++[true,false,false]) = (c+15,3::2::(x-2)::W) ∧
      (a ≠ .one → 3 ≤ x) := by
  match P with
  | [] =>
    refine ⟨a.val+10,a.val+1,G,?_,?_,?_,?_⟩
    all_goals cases a <;> simp [decode, afterFirst, First.val] <;> omega
  | [b] => simp at hp
  | b::d::P =>
    have he : P.length % 2 = 0 := by simp at hp; omega
    cases b
    · obtain ⟨c,x,W,h1,h2,h3,hx⟩ := decode_odd_lift (afterFirst d) ((a.val+1)::G) P he
      refine ⟨a.val+4+c,x,W,?_,?_,?_,fun _ => hx (by cases d <;> decide)⟩
      all_goals simp only [List.cons_append,decode,h1,h2,h3] <;> congr 1 <;> omega
    · obtain ⟨c,x,W,h1,h2,h3,hx⟩ := decode_odd_lift (afterFirst d) (2::(a.val-1)::G) P he
      refine ⟨a.val+13+c,x,W,?_,?_,?_,fun _ => hx (by cases d <;> decide)⟩
      all_goals simp only [List.cons_append,decode,h1,h2,h3] <;> congr 1 <;> omega
termination_by P.length

theorem decode_even_lift (a : First) (G : List Nat) (P : List Bool)
    (hp : P.length % 2 = 1) :
    ∃ c W, decode a G (P++[false]) = (c,2::0::W) ∧
      decode a G (P++[false,false,false]) = (c+6,2::0::3::W) ∧
      decode a G (P++[true,false,false]) = (c+7,2::0::4::W) := by
  match P with
  | [] => simp at hp
  | [b] => cases b <;> cases a <;> simp [decode, afterFirst, First.val] <;> exact ⟨_,_,rfl,rfl,rfl⟩
  | b::d::P =>
    have he : P.length % 2 = 1 := by simp at hp; omega
    cases b
    · obtain ⟨c,W,h1,h2,h3⟩ := decode_even_lift (afterFirst d) ((a.val+1)::G) P he
      refine ⟨a.val+4+c,W,?_,?_,?_⟩
      all_goals simp only [List.cons_append,decode,h1,h2,h3] <;> congr 1 <;> omega
    · obtain ⟨c,W,h1,h2,h3⟩ := decode_even_lift (afterFirst d) (2::(a.val-1)::G) P he
      refine ⟨a.val+13+c,W,?_,?_,?_⟩
      all_goals simp only [List.cons_append,decode,h1,h2,h3] <;> congr 1 <;> omega
termination_by P.length

-- A scanner exit in mode one necessarily prepends at least one tail bit.
def tailLength : ScanEnd → Nat
  | .exit _ _ T => T.length
  | .halt _ T => T.length

def oneExit : ScanEnd → Bool
  | .exit _ .one _ => true
  | _ => false

theorem scan_tail_growth (v : Variant) (p : Phase) (G : List Nat) (T : List Bool) :
    T.length + (if oneExit (scan v p G T).stop then 1 else 0) ≤ tailLength (scan v p G T).stop := by
  fun_induction scan v p G T <;> simp only [bump, List.length_cons] at *
  all_goals first
    | assumption
    | (subst_vars; apply Nat.le_trans _ (by assumption); apply Nat.add_le_add_right; omega)
    | (simp [oneExit, tailLength] <;> omega)

theorem scan_no_one_empty (v : Variant) (p : Phase) (G H : List Nat) (k : Nat)
    (h : scan v p G [] = ⟨k,.exit H .one []⟩) : False := by
  have hh := scan_tail_growth v p G []
  simp [h,oneExit,tailLength] at hh

-- Odd decoding with at least two prefix bits always has a leading gap ≥ 3.
theorem decode_odd_lift_ge (a : First) (G : List Nat) (P : List Bool)
    (hp : P.length % 2 = 0) (ha : a ≠ .one ∨ P ≠ []) :
    ∃ c x W, 3 ≤ x ∧ decode a G (P++[false]) = (c,x::W) ∧
      decode a G (P++[false,false,false]) = (c+6,3::x::W) ∧
      decode a G (P++[true,false,false]) = (c+15,3::2::(x-2)::W) := by
  match P with
  | [] =>
    obtain ⟨c,x,W,h1,h2,h3,hx⟩ := decode_odd_lift a G [] hp
    refine ⟨c,x,W,hx (by simpa using ha),h1,h2,h3⟩
  | [b] => simp at hp
  | b::d::P =>
    have he : P.length % 2 = 0 := by simp at hp; omega
    cases b
    · obtain ⟨c,x,W,h1,h2,h3,hx⟩ := decode_odd_lift (afterFirst d) ((a.val+1)::G) P he
      refine ⟨a.val+4+c,x,W,hx (by cases d <;> decide),?_,?_,?_⟩
      all_goals simp only [List.cons_append,decode,h1,h2,h3] <;> congr 1 <;> omega
    · obtain ⟨c,x,W,h1,h2,h3,hx⟩ := decode_odd_lift (afterFirst d) (2::(a.val-1)::G) P he
      refine ⟨a.val+13+c,x,W,hx (by cases d <;> decide),?_,?_,?_⟩
      all_goals simp only [List.cons_append,decode,h1,h2,h3] <;> congr 1 <;> omega

/-- The complete counted three-way transport of canonical returns. -/
theorem canonical_prefix_cases (v : Variant) (G : List Nat) :
    (∃ c, canonical v G = .halted c ∧
      canonical v (3::G) = .halted (c+4) ∧
      canonical v (2::0::0::G) = .halted (c+9)) ∨
    (∃ c W, canonical v G = .live c (2::0::W) ∧
      canonical v (3::G) = .live (c+10) (2::0::3::W) ∧
      canonical v (2::0::0::G) = .live (c+16) (2::0::4::W)) ∨
    (∃ c x W, 3 ≤ x ∧ canonical v G = .live c (x::W) ∧
      canonical v (3::G) = .live (c+10) (3::x::W) ∧
      canonical v (2::0::0::G) = .live (c+24) (3::2::(x-2)::W)) := by
  have h0 := scan_append_tail v .a G [] [false]
  simp only [List.nil_append] at h0
  have h3 := scan3 v G
  have h200 := scan200 v G
  generalize hs : scan v .a G [] = s at h0 h3 h200
  cases s with
  | mk k stop =>
    cases stop with
    | halt H P =>
      left
      refine ⟨k,?_,?_,?_⟩ <;> simp [canonical,h0,h3,h200,appendScan,appendStop,bump] <;> omega
    | exit H a P =>
      by_cases hp : P.length % 2 = 0
      · have ha : a ≠ .one ∨ P ≠ [] := by
          by_cases h : a = .one
          · subst a
            right
            intro hP
            subst P
            exact scan_no_one_empty v .a G H k hs
          · exact Or.inl h
        obtain ⟨c,x,W,hx,h1,h2,h4⟩ := decode_odd_lift_ge a H P hp ha
        right; right
        refine ⟨k+c,x,W,hx,?_,?_,?_⟩
        all_goals simp [canonical,h0,h3,h200,appendScan,appendStop,bump,h1,h2,h4] <;> omega
      · have he : P.length % 2 = 1 := by omega
        obtain ⟨c,W,h1,h2,h4⟩ := decode_even_lift a H P he
        right; left
        refine ⟨k+c,W,?_,?_,?_⟩
        all_goals simp [canonical,h0,h3,h200,appendScan,appendStop,bump,h1,h2,h4] <;> omega

theorem prefix3_odd (v : Variant) (G W : List Nat) (c x : Nat)
    (hx : 3 ≤ x) (h : canonical v G = .live c (x::W)) :
    canonical v (3::G) = .live (c+10) (3::x::W) := by
  rcases canonical_prefix_cases v G with ⟨k,hk,_,_⟩ | ⟨k,J,hk,_,_⟩ | ⟨k,y,J,hy,hk,h3,_⟩
  · simp [h] at hk
  · simp [h] at hk; omega
  · simp [h] at hk
    rcases hk with ⟨rfl,rfl,rfl⟩
    exact h3

theorem prefix3_even (v : Variant) (G W : List Nat) (c : Nat)
    (h : canonical v G = .live c (2::0::W)) :
    canonical v (3::G) = .live (c+10) (2::0::3::W) := by
  rcases canonical_prefix_cases v G with ⟨k,hk,_,_⟩ | ⟨k,J,hk,h3,_⟩ | ⟨k,y,J,hy,hk,_,_⟩
  · simp [h] at hk
  · simp [h] at hk; rcases hk with ⟨rfl,rfl⟩; exact h3
  · simp [h] at hk; omega

theorem prefix3_halt (v : Variant) (G : List Nat) (c : Nat)
    (h : canonical v G = .halted c) : canonical v (3::G) = .halted (c+4) := by
  rcases canonical_prefix_cases v G with ⟨k,hk,h3,_⟩ | ⟨k,J,hk,_,_⟩ | ⟨k,y,J,hy,hk,_,_⟩
  · simp [h] at hk; subst k; exact h3
  · simp [h] at hk
  · simp [h] at hk

theorem prefix200_odd (v : Variant) (G W : List Nat) (c x : Nat)
    (hx : 3 ≤ x) (h : canonical v G = .live c (x::W)) :
    canonical v (2::0::0::G) = .live (c+24) (3::2::(x-2)::W) := by
  rcases canonical_prefix_cases v G with ⟨k,hk,_,_⟩ | ⟨k,J,hk,_,_⟩ | ⟨k,y,J,hy,hk,_,h3⟩
  · simp [h] at hk
  · simp [h] at hk; omega
  · simp [h] at hk; rcases hk with ⟨rfl,rfl,rfl⟩; exact h3

theorem prefix200_even (v : Variant) (G W : List Nat) (c : Nat)
    (h : canonical v G = .live c (2::0::W)) :
    canonical v (2::0::0::G) = .live (c+16) (2::0::4::W) := by
  rcases canonical_prefix_cases v G with ⟨k,hk,_,_⟩ | ⟨k,J,hk,_,h3⟩ | ⟨k,y,J,hy,hk,_,_⟩
  · simp [h] at hk
  · simp [h] at hk; rcases hk with ⟨rfl,rfl⟩; exact h3
  · simp [h] at hk; omega

theorem prefix200_halt (v : Variant) (G : List Nat) (c : Nat)
    (h : canonical v G = .halted c) : canonical v (2::0::0::G) = .halted (c+9) := by
  rcases canonical_prefix_cases v G with ⟨k,hk,_,h3⟩ | ⟨k,J,hk,_,_⟩ | ⟨k,y,J,hy,hk,_,_⟩
  · simp [h] at hk; subst k; exact h3
  · simp [h] at hk
  · simp [h] at hk

def threes (n : Nat) : List Nat := List.replicate n 3

@[simp] theorem threes_zero : threes 0 = [] := rfl
@[simp] theorem threes_succ (n : Nat) : threes (n+1) = 3::threes n := by simp [threes,List.replicate_succ]
theorem threes_add (n m : Nat) : threes (n+m) = threes n ++ threes m := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,threes_succ,threes_succ,ih]; rfl

theorem prefixN_odd (v : Variant) (G W : List Nat) (c x n : Nat)
    (hx : 3 ≤ x) (h : canonical v G = .live c (x::W)) :
    canonical v (threes n ++ G) = .live (c+10*n) (threes n ++ x::W) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [threes_succ,List.cons_append]
    cases n with
    | zero => simp at ih; simpa using prefix3_odd v G W c x hx h
    | succ n =>
      simp only [threes_succ,List.cons_append] at ih ⊢
      have h' := prefix3_odd v (3::(threes n++G)) (threes n++x::W) (c+10*(n+1)) 3 (by decide) ih
      rw [h']; congr 1 <;> omega

theorem prefixN_even (v : Variant) (G W : List Nat) (c n : Nat)
    (h : canonical v G = .live c (2::0::W)) :
    canonical v (threes n ++ G) = .live (c+10*n) (2::0::(threes n++W)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [threes_succ,List.cons_append]
    have h' := prefix3_even v (threes n++G) (threes n++W) (c+10*n) ih
    rw [h']; congr 1 <;> omega

theorem prefixN_halt (v : Variant) (G : List Nat) (c n : Nat)
    (h : canonical v G = .halted c) : canonical v (threes n ++ G) = .halted (c+4*n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [threes_succ,List.cons_append,prefix3_halt v _ _ ih]; congr 1 <;> omega

theorem step20 (v : Variant) (G : List Nat) (m : Nat) :
    canonical v (2::0::(m+1)::G) = .live 35 (3::2::0::m::G) := by
  simp [canonical,scan,bump,decode,First.val,afterFirst]

theorem step21 (v : Variant) (G : List Nat) :
    canonical v (2::1::3::G) = .live 35 (3::3::2::0::G) := by
  simp [canonical,scan,bump,decode,First.val,afterFirst]

theorem step4 (v : Variant) (G : List Nat) :
    canonical v (4::G) = .live 21 (3::2::0::G) := by
  simp [canonical,scan,bump,decode,First.val,afterFirst]

theorem step0 (v : Variant) (G : List Nat) :
    canonical v (0::G) = .live 15 (3::G) := by
  simp [canonical,scan,bump,decode,First.val,afterFirst]

theorem iterate_step (v : Variant) (k c : Nat) (G H : List Nat)
    (h : canonical v G = .live c H) : iterate v (k+1) G = addReturn c (iterate v k H) := by
  simp [iterate,h]

theorem step20N (v : Variant) (G : List Nat) (n m : Nat) :
    canonical v (threes n ++ 2::0::(m+1)::G) = .live (35+10*n) (threes (n+1) ++ 2::0::m::G) := by
  have h := prefixN_odd v _ (2::0::m::G) 35 3 n (by decide) (step20 v G m)
  rw [threes_add]; simpa [List.append_assoc] using h

theorem step21N (v : Variant) (G : List Nat) (n : Nat) :
    canonical v (threes n ++ 2::1::3::G) = .live (35+10*n) (threes (n+2) ++ 2::0::G) := by
  have h := prefixN_odd v _ (3::2::0::G) 35 3 n (by decide) (step21 v G)
  rw [threes_add]; simpa [List.append_assoc] using h

/-- Three countdowns, then the scanner prefix 200 remains. -/
theorem countdown3 (v : Variant) (G : List Nat) (n k : Nat) :
    iterate v 3 (threes n ++ 2::0::(threes (k+1) ++ G)) =
      .live (30*n+135) (threes (n+3) ++ 2::0::0::(threes k ++ G)) := by
  have h1 := step20N v (threes k ++ G) n 2
  have h2 := step20N v (threes k ++ G) (n+1) 1
  have h3 := step20N v (threes k ++ G) (n+2) 0
  rw [threes_succ,List.cons_append,iterate_step v 2 _ _ _ h1]
  rw [iterate_step v 1 _ _ _ h2,iterate_step v 0 _ _ _ h3]
  simp [iterate,addReturn] <;> omega

theorem addReturn_add (n m : Nat) (r : ReturnResult) :
    addReturn n (addReturn m r) = addReturn (n+m) r := by
  cases r <;> simp [addReturn] <;> omega

theorem iterate_comp (v : Variant) (G H : List Nat) (n m c : Nat)
    (h : iterate v n G = .live c H) :
    iterate v (n+m) G = addReturn c (iterate v m H) := by
  induction n generalizing G H c with
  | zero =>
    simp [iterate] at h
    rcases h with ⟨rfl,rfl⟩
    simp [addReturn]; cases iterate v m G <;> simp [addReturn]
  | succ n ih =>
    cases he : canonical v G with
    | halted k => simp [iterate,he] at h
    | live k J =>
      rw [iterate_step v n k G J he] at h
      cases hj : iterate v n J with
      | halted l => simp [hj,addReturn] at h
      | live l K =>
        simp [hj,addReturn] at h
        rcases h with ⟨rfl,rfl⟩
        rw [Nat.succ_add,iterate_step v (n+m) k G J he,ih J _ l hj,addReturn_add]

/-- Five returns of an outer wrapper, with the exact cost and without a
    numerical lower bound on the inner initial counter: the borrowed pair
    of leading threes may instead come from the inner return. -/
theorem five_lift_inner (v : Variant) (G H : List Nat) (n k d : Nat)
    (h : canonical v (threes k ++ G) = .live d (3::3::H)) :
    iterate v 5 (threes n ++ 2::0::(threes (k+1) ++ G)) =
      .live (d+50*n+264) (threes (n+6) ++ 2::0::H) := by
  have h3 := countdown3 v G n k
  have h4 := prefix200_odd v (threes k++G) (3::H) d 3 (by decide) h
  have h4' := prefixN_odd v _ (2::1::3::H) (d+24) 3 (n+3) (by decide) h4
  have h4'' : canonical v (threes (n+3) ++ 2::0::0::(threes k ++ G)) =
      .live (d+24+10*(n+3)) (threes (n+4) ++ 2::1::3::H) := by
    rw [show threes (n+4) = threes (n+3) ++ [3] by rw [show n+4=(n+3)+1 by omega,threes_add]; rfl]
    simpa only [List.append_assoc,List.singleton_append] using h4'
  have h5 := step21N v H (n+4)
  rw [show 5=3+2 by decide,iterate_comp v _ _ 3 2 _ h3,iterate_step v 1 _ _ _ h4'',iterate_step v 0 _ _ _ h5]
  simp [iterate,addReturn] <;> omega

theorem four_lift_even_inner (v : Variant) (G H : List Nat) (n k d : Nat)
    (h : canonical v (threes k ++ G) = .live d (2::0::H)) :
    iterate v 4 (threes n ++ 2::0::(threes (k+1) ++ G)) =
      .live (d+40*n+181) (2::0::(threes (n+3) ++ 4::H)) := by
  have h3 := countdown3 v G n k
  have h4 := prefixN_even v _ (4::H) (d+16) (n+3) (prefix200_even v _ H d h)
  rw [show 4=3+1 by decide,iterate_comp v _ _ 3 1 _ h3,iterate_step v 0 _ _ _ h4]
  simp [iterate,addReturn] <;> omega

theorem four_lift_halt_inner (v : Variant) (G : List Nat) (n k d : Nat)
    (h : canonical v (threes k ++ G) = .halted d) :
    iterate v 4 (threes n ++ 2::0::(threes (k+1) ++ G)) =
      .halted (d+34*n+156) := by
  have h3 := countdown3 v G n k
  have h4 := prefixN_halt v _ (d+9) (n+3) (prefix200_halt v _ d h)
  rw [show 4=3+1 by decide,iterate_comp v _ _ 3 1 _ h3]
  rw [iterate,h4]; simp [addReturn] <;> omega

#print axioms canonical_prefix_cases
#print axioms five_lift_inner
#print axioms four_lift_even_inner
#print axioms four_lift_halt_inner
end BB6Coverage.Agent46Gap
