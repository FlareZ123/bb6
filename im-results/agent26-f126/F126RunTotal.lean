import F126RunOrbit

namespace BB6.Agent26F126RunTotal
open BB6.Agent26F126LeftPass BB6.Agent26F126RunModel
open BB6.Agent26F126HeadArithmetic BB6.Agent26F126RunOrbit
open BB6.Agent26F126FreshBlocks BB6.Agent26F126Normalized

def Valid (rs : Runs) : Prop := ∀ gx ∈ rs, 0<gx.1 ∧ 0<gx.2

def Long (rs : Runs) : Prop := ∀ gx ∈ rs, 0<gx.1 ∧ 6≤gx.2

theorem valid_proper {rs : Runs} (h : Valid rs) : proper rs=true := by
  cases rs with
  | nil => rfl
  | cons gx rs =>
    rcases gx with ⟨g,x⟩
    have hgx := h (g,x) (by simp)
    simpa [proper] using hgx

theorem long_valid {rs : Runs} (h : Long rs) : Valid rs := by
  intro gx hg
  have H := h gx hg
  exact ⟨H.1,by omega⟩

private theorem valid_tail {g x : Nat} {rs : Runs} (h : Valid ((g,x)::rs)) : Valid rs := by
  intro gx hg
  exact h gx (by simp [hg])

private theorem valid_cons {g x : Nat} {rs : Runs}
    (hg : 0<g) (hx : 0<x) (h : Valid rs) : Valid ((g,x)::rs) := by
  intro gx ha
  simp only [List.mem_cons] at ha
  rcases ha with rfl|ha
  · exact ⟨hg,hx⟩
  · exact h gx ha

/-- All successful compact left scans preserve positivity and establish
the exact open-base length required by the right pass. -/
theorem scan_ready (m : Bool) (n : Nat) (ns : List Nat) (rs : Runs) (t : Turn)
    (hv : Valid rs) (hs : scan m n ns rs=some t) :
    (if t.phase then 5 else 3)≤t.y ∧ Valid t.rs := by
  induction rs generalizing m n ns with
  | nil =>
    cases m <;> simp [scan,turnSize] at hs
    all_goals subst t <;> simp [Valid]
  | cons gx rs ih =>
    rcases gx with ⟨g,x⟩
    have hx : 0<x := (hv (g,x) (by simp)).2
    have hr := valid_tail hv
    simp only [scan] at hs
    split at hs
    next hw =>
      have he := Option.some.inj hs
      subst t
      unfold wideTurn
      split
      · cases m <;> simp [turnSize,hr] <;> omega
      · have hg : 0<g-4 := by omega
        have hvalid := valid_cons hg hx hr
        cases m <;> simp [turnSize,hvalid]
    next hw =>
      split at hs
      next h1 =>
        split at hs
        next h2 =>
          have he := Option.some.inj hs
          subst t
          exact ⟨by change 3≤3; exact Nat.le_refl 3,valid_cons (by decide) (by omega) hr⟩
        next h2 => simp at hs
      next h1 =>
        split at hs
        next hp => simp at hs
        next a hp =>
          split at hs
          next hx' => exact ih _ _ _ hr hs
          next hx' => simp at hs

/-- The arithmetic right pass adds only complete runs of length ≥6
in front of its residual suffix. This proof works with arbitrary suffix. -/
theorem right_prefix (phase : Bool) (buf : List Nat) (y : Nat) (rs : Runs)
    (hy : (if phase then 5 else 3)≤y) (hb : ∀ n ∈ buf, 2≤n) :
    ∃ pre : Runs, (right phase buf y rs).2=pre++rs ∧ Long pre ∧
      3≤(right phase buf y rs).1 := by
  induction buf generalizing phase y rs with
  | nil =>
    refine ⟨[],rfl,?_,?_⟩
    · simp [Long]
    · cases phase <;> simp [right] at * <;> omega
  | cons n ns ih =>
    have hn : 2≤n := hb n (by simp)
    have hns : ∀ a ∈ ns, 2≤a := by intro a ha; exact hb a (by simp [ha])
    cases phase
    · have hready : (if true then 5 else 3)≤n+y := by simp at hy ⊢ <;> omega
      simpa [right] using ih true (n+y) rs hready hns
    · by_cases he : n=2
      · have hready : (if false then 5 else 3)≤y+4 := by simp at hy ⊢ <;> omega
        simpa [right,he] using ih false (y+4) rs hready hns
      · obtain ⟨pre,hpre,hl,hlead⟩ := ih false 3 ((n-2,y+1)::rs) (by decide) hns
        refine ⟨pre++[(n-2,y+1)],?_,?_,?_⟩
        · simpa [right,he,List.append_assoc] using hpre
        · intro gx hg
          simp only [List.mem_append,List.mem_singleton] at hg
          rcases hg with hg|rfl
          · exact hl gx hg
          · simp at hy
            exact ⟨by omega,by omega⟩
        · simpa [right,he] using hlead

theorem right_valid (phase : Bool) (buf : List Nat) (y : Nat) (rs : Runs)
    (hy : (if phase then 5 else 3)≤y) (hb : ∀ n ∈ buf, 2≤n) (hv : Valid rs) :
    Valid (right phase buf y rs).2 := by
  obtain ⟨pre,hpre,hl,_⟩ := right_prefix phase buf y rs hy hb
  rw [hpre]
  intro gx hg
  simp only [List.mem_append] at hg
  rcases hg with hg|hg
  · exact long_valid hl gx hg
  · exact hv gx hg

/-- Last-atom arithmetic, keeping the exact emitted gap rather than a
mere lower bound. If the oldest atom is large, the B case has head 3
and gap oldest−2; its first complete run is at least six. -/
theorem right_last (phase : Bool) (buf : List Nat) (y : Nat) (rs : Runs)
    (n : Nat) (hn : 3≤n) (hlast : buf.getLast?=some n)
    (hy : (if phase then 5 else 3)≤y) (hb : ∀ a ∈ buf, 2≤a) :
    n+3≤(right phase buf y rs).1 ∨
      ∃ x tail, 6≤x ∧ right phase buf y rs=(3,(n-2,x)::tail) := by
  induction buf generalizing phase y rs with
  | nil => simp at hlast
  | cons a as ih =>
    have ha : 2≤a := hb a (by simp)
    have hbs : ∀ b ∈ as, 2≤b := by intro b hm; exact hb b (by simp [hm])
    cases as with
    | nil =>
      simp at hlast
      subst n
      cases phase
      · left; simp [right] at hy ⊢; omega
      · right
        refine ⟨y+1,rs,?_,?_⟩
        · simp at hy; omega
        · simp [right,show a≠2 by omega]
    | cons b bs =>
      have ht : (b::bs).getLast?=some n := by simpa only [List.getLast?_cons_cons] using hlast
      cases phase
      · have hready : (if true then 5 else 3)≤a+y := by simp at hy ⊢ <;> omega
        simpa [right] using ih true (a+y) rs ht hready hbs
      · by_cases he : a=2
        · have hready : (if false then 5 else 3)≤y+4 := by simp at hy ⊢ <;> omega
          simpa [right,he] using ih false (y+4) rs ht hready hbs
        · simpa [right,he] using ih false 3 ((a-2,y+1)::rs) ht (by decide) hbs

/-- A successful scan on positive runs at a large head cannot be
rejected by a normalization guard. All returned runs are positive. -/
theorem next_of_scan (w : Word) (t : Turn) (hu : 12≤w.u) (hv : Valid w.rs)
    (hs : scan w.mode (2*w.u-5) [] w.rs=some t) :
    ∃ v, next w=some v ∧ 12≤v.u ∧ Valid v.rs := by
  have hrdy := scan_ready w.mode (2*w.u-5) [] w.rs t hv hs
  have hleft := scan_sound w.mode (2*w.u-5) [] w.rs t hs
  have ha := left_atoms hleft (by intro n hn; simp at hn; omega)
  have hlast := left_last_exact hleft (2*w.u-5) rfl
  have hpos : 0<t.y := by cases h : t.phase <;> simp [h] at hrdy <;> omega
  let z := right t.phase t.buf t.y t.rs
  have hvalid : Valid z.2 := right_valid t.phase t.buf t.y t.rs hrdy.1 ha hrdy.2
  have hordinary : ordinary w=some z := by simp [ordinary,hs,hpos,z]
  have hproper := valid_proper hv
  have hproper' := valid_proper hvalid
  have hshape : 2*w.u-2≤z.1 ∨ ∃ x tail, 6≤x ∧ z=(3,(2*w.u-7,x)::tail) := by
    rcases hlast with h|⟨hp,hb⟩
    · rcases right_last t.phase t.buf t.y t.rs (2*w.u-5) (by omega) h hrdy.1 ha with hd|⟨x,tail,hx,he⟩
      · left; dsimp [z]; omega
      · right; exact ⟨x,tail,hx,by simpa [z,show 2*w.u-5-2=2*w.u-7 by omega] using he⟩
    · left
      have hy : 3≤t.y := by simpa [hp] using hrdy.1
      dsimp [z]
      rw [hp,hb]
      simp [right]
      omega
  rcases hshape with hd|⟨x,tail,hx,hz⟩
  · have hg : tip w.u w.mode+2≤z.1 := by
      cases hm : w.mode <;> simp [tip,hm] <;> omega
    have hne : z.1≠3 := by omega
    refine ⟨⟨coordinate z.1,z.1%2==1,z.2⟩,?_,?_,hvalid⟩
    · simp [next,hu,hproper,hordinary,hne,hg,hproper']
    · change 12≤(z.1+5)/2
      omega
  · have htail : Valid tail := by
      rw [hz] at hvalid
      exact valid_tail hvalid
    refine ⟨⟨3*(w.u/2),false,(1+2*(w.u%2),x)::tail⟩,?_,by change 12≤3*(w.u/2); omega,?_⟩
    · simp [next,hu,hproper,hordinary,hz,show 0<x by omega]
    · exact valid_cons (by omega) (by omega) htail

theorem scan_iff_next (w : Word) (hu : 12≤w.u) (hv : Valid w.rs) :
    (∃ t, scan w.mode (2*w.u-5) [] w.rs=some t) ↔ (∃ v, next w=some v) := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨v,hv,_,_⟩ := next_of_scan w t hu hv ht
    exact ⟨v,hv⟩
  · rintro ⟨v,he⟩
    cases hs : scan w.mode (2*w.u-5) [] w.rs with
    | none => simp [next,ordinary,hs] at he
    | some t => exact ⟨t,rfl⟩

#print axioms scan_ready
#print axioms right_prefix
#print axioms right_valid
#print axioms right_last
#print axioms next_of_scan
#print axioms scan_iff_next
end BB6.Agent26F126RunTotal
