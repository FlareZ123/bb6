import Raw55OLF874Macro

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55OLF874Regular
open BB6Coverage BB6.Agent9Raw55OLF874Macro

/-- Two nondeterministic finite automata, joined by a control-labelled
    rectangular relation. Both stack words are stored nearest cell first. -/
structure Graph (L R : Nat) where
  left : Bool → Fin L → Fin L → Bool
  right : Bool → Fin R → Fin R → Bool
  mark : Bool → Fin L → Fin R → Bool
  start : Fin L
  finish : Fin R

def revRight {L R} (g : Graph L R) (b : Bool) (i j : Fin R) := g.right b j i

def path {N} (e : Bool → Fin N → Fin N → Bool) : List Bool → Fin N → Fin N → Bool
  | [],i,j => decide (i=j)
  | b::w,i,j => (List.finRange N).any (fun k => path e w i k && e b k j)

theorem path_cons {N} (e : Bool → Fin N → Fin N → Bool) (b w i j) :
    path e (b::w) i j = true ↔ ∃ k, path e w i k = true ∧ e b k j = true := by
  simp only [path,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨k,_,h1,h2⟩
    exact ⟨k,h1,h2⟩
  · rintro ⟨k,h1,h2⟩
    exact ⟨k,by simp,h1,h2⟩

theorem path_append {N} (e : Bool → Fin N → Fin N → Bool)
    (u v : List Bool) (i j : Fin N) :
    path e (u++v) i j = true ↔ ∃ k, path e v i k = true ∧ path e u k j = true := by
  induction u generalizing i j with
  | nil => simp [path]
  | cons b u ih =>
    simp only [List.cons_append,path_cons,ih]
    constructor
    · rintro ⟨k,⟨a,hv,hu⟩,hb⟩
      exact ⟨a,hv,k,hu,hb⟩
    · rintro ⟨a,hv,k,hu,hb⟩
      exact ⟨k,⟨a,hv,hu⟩,hb⟩

def word {L R} (g : Graph L R) (q : Bool) (l r : List Bool)
    (i : Fin L) (j : Fin R) : Bool :=
  (List.finRange L).any (fun x => (List.finRange R).any (fun y =>
    path g.left l i x && (g.mark q x y && path (revRight g) r j y)))

theorem word_true {L R} (g : Graph L R) (q l r i j) :
    word g q l r i j = true ↔ ∃ x y,
      path g.left l i x = true ∧ g.mark q x y = true ∧ path (revRight g) r j y = true := by
  simp only [word,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨x,_,y,_,h1,h2,h3⟩
    exact ⟨x,y,h1,h2,h3⟩
  · rintro ⟨x,y,h1,h2,h3⟩
    exact ⟨x,by simp,y,by simp,h1,h2,h3⟩

theorem word_context {L R} (g : Graph L R) (q : Bool) (l r A B : List Bool)
    (i : Fin L) (j : Fin R) :
    word g q (l++A) (r++B) i j = true ↔ ∃ x y,
      path g.left A i x = true ∧ path (revRight g) B j y = true ∧
      word g q l r x y = true := by
  constructor
  · intro h
    obtain ⟨x,y,hl,hm,hr⟩ := (word_true g q _ _ i j).mp h
    obtain ⟨a,ha,hl'⟩ := (path_append g.left l A i x).mp hl
    obtain ⟨b,hb,hr'⟩ := (path_append (revRight g) r B j y).mp hr
    exact ⟨a,b,ha,hb,(word_true g q l r a b).mpr ⟨x,y,hl',hm,hr'⟩⟩
  · rintro ⟨a,b,ha,hb,h⟩
    obtain ⟨x,y,hl,hm,hr⟩ := (word_true g q l r a b).mp h
    exact (word_true g q _ _ i j).mpr ⟨x,y,
      (path_append g.left l A i x).mpr ⟨a,ha,hl⟩,hm,
      (path_append (revRight g) r B j y).mpr ⟨b,hb,hr⟩⟩

theorem context_mono {L R} (g : Graph L R)
    (q q' : Bool) (l r l' r' A B : List Bool)
    (h : ∀ i j, word g q l r i j = true → word g q' l' r' i j = true)
    (i : Fin L) (j : Fin R) :
    word g q (l++A) (r++B) i j = true → word g q' (l'++A) (r'++B) i j = true := by
  intro hw
  obtain ⟨x,y,hx,hy,hxy⟩ := (word_context g q l r A B i j).mp hw
  exact (word_context g q' l' r' A B i j).mpr ⟨x,y,hx,hy,h x y hxy⟩

def incl {L R} (g : Graph L R) (back : Bool) (a : Rule) (i : Fin L) (j : Fin R) : Bool :=
  let u := word g a.src a.sl a.sr i j
  let v := word g a.dst a.dl a.dr i j
  if back then (!v || u) else (!u || v)

def rulesOK {L R} (g : Graph L R) (back : Bool) : Bool :=
  rules.all (fun a => (List.finRange L).all (fun i =>
    (List.finRange R).all (fun j => incl g back a i j)))

theorem incl_forward {L R} (g : Graph L R) (hc : rulesOK g false = true)
    (a : Rule) (ha : a ∈ rules) (i : Fin L) (j : Fin R) :
    word g a.src a.sl a.sr i j = true → word g a.dst a.dl a.dr i j = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc a ha) i (by simp)) j (by simp)
  intro hu
  simpa [incl,hu] using h

theorem incl_backward {L R} (g : Graph L R) (hc : rulesOK g true = true)
    (a : Rule) (ha : a ∈ rules) (i : Fin L) (j : Fin R) :
    word g a.dst a.dl a.dr i j = true → word g a.src a.sl a.sr i j = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc a ha) i (by simp)) j (by simp)
  intro hv
  simpa [incl,hv] using h

theorem zero_loop {N} (e : Bool → Fin N → Fin N → Bool) (i : Fin N)
    (h : e false i i = true) (n : Nat) :
    path e (List.replicate n false) i i = true := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [List.replicate_succ,path_cons]
    exact ⟨i,ih,h⟩

theorem all_loop {N} (e : Bool → Fin N → Fin N → Bool) (i : Fin N)
    (h : ∀ b, e b i i = true) (w : List Bool) :
    path e w i i = true := by
  induction w with
  | nil => simp [path]
  | cons b w ih => exact (path_cons e b w i i).mpr ⟨i,ih,h b⟩

theorem zero_path_closed {N} (e : Bool → Fin N → Fin N → Bool) (z : Fin N → Bool)
    (h : ∀ i j, z i = true → e false i j = true → z j = true)
    (n : Nat) (i j : Fin N) (hi : z i = true)
    (hp : path e (List.replicate n false) i j = true) : z j = true := by
  induction n generalizing j with
  | zero =>
    have he : i=j := by simpa [path] using hp
    simpa [←he] using hi
  | succ n ih =>
    rw [List.replicate_succ,path_cons] at hp
    obtain ⟨k,hp,hk⟩ := hp
    exact h k j (ih k hp) hk

theorem replicate_concat (a b : Nat) :
    List.replicate a false ++ List.replicate b false = List.replicate (a+b) false := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,List.replicate_succ,List.replicate_succ,List.cons_append,ih]

/-- Forward matrix inclusion suffices. The seed word is accepted, the bad
    local matrix is identically zero, and both blank-end states loop on zero. -/
theorem forward_never {L R} (g : Graph L R)
    (hL : g.left false g.start g.start = true)
    (hR : g.right false g.finish g.finish = true)
    (hi : word g false [false,true] [] g.start g.finish = true)
    (hs : ∀ i j, word g false [false] [true] i j = false)
    (hc : rulesOK g false = true) (m : Machine) (hm : compatible table m) : NeverHalts m := by
  let P : Lang := fun q l r => word g q l r g.start g.finish = true
  apply never_of_macro P hi _ _ _ m hm
  · intro q l r n k h
    exact (word_context g q l r _ _ g.start g.finish).mpr
      ⟨g.start,g.finish,zero_loop g.left g.start hL n,
        zero_loop (revRight g) g.finish hR k,h⟩
  · intro A B h
    change word g false ([false]++A) ([true]++B) g.start g.finish = true at h
    obtain ⟨i,j,_,_,hw⟩ := (word_context g false [false] [true] A B g.start g.finish).mp h
    rw [hs] at hw
    contradiction
  · intro a ha A B h
    exact context_mono g a.src a.dst a.sl a.sr a.dl a.dr A B
      (incl_forward g hc a ha) g.start g.finish h

/-- Backward matrix inclusion needs rejection of every zero-padded seed,
    not merely a chosen finite representation. The zero masks certify this. -/
theorem backward_never {L R} (g : Graph L R) (zl : Fin L → Bool) (zr : Fin R → Bool)
    (hL : ∀ b, g.left b g.start g.start = true)
    (hR : ∀ b, g.right b g.finish g.finish = true)
    (hls : zl g.start = true) (hrs : zr g.finish = true)
    (hlc : ∀ i j, zl i = true → g.left false i j = true → zl j = true)
    (hrc : ∀ i j, zr i = true → g.right false j i = true → zr j = true)
    (hi : ∀ i j, zl i = true → zr j = true → word g false [false,true] [] i j = false)
    (hs : word g false [false] [true] g.start g.finish = true)
    (hc : rulesOK g true = true) (m : Machine) (hm : compatible table m) : NeverHalts m := by
  let P : Lang := fun q l r => ∀ n k,
    ¬ word g q (l++List.replicate n false) (r++List.replicate k false) g.start g.finish = true
  apply never_of_macro P _ _ _ _ m hm
  · intro n k h
    obtain ⟨i,j,h1,h2,h3⟩ := (word_context g false [false,true] [] _ _ g.start g.finish).mp h
    have hz1 := zero_path_closed g.left zl hlc n g.start i hls h1
    have hz2 := zero_path_closed (revRight g) zr hrc k g.finish j hrs h2
    rw [hi i j hz1 hz2] at h3
    contradiction
  · intro q l r n k h a b
    simpa only [←List.append_assoc,←replicate_concat] using h (n+a) (k+b)
  · intro A B h
    have hb := (word_context g false [false] [true] A B g.start g.finish).mpr
      ⟨g.start,g.finish,all_loop g.left g.start hL A,
        all_loop (revRight g) g.finish hR B,hs⟩
    exact h 0 0 (by simpa using hb)
  · intro a ha A B h n k hout
    apply h n k
    simp only [List.append_assoc] at hout ⊢
    exact context_mono g a.dst a.src a.dl a.dr a.sl a.sr _ _
      (incl_backward g hc a ha) g.start g.finish hout

#print axioms forward_never
#print axioms backward_never
end BB6.Agent9Raw55OLF874Regular
