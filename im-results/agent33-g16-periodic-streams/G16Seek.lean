import G16Orbit

namespace G16

def NoActive (w : List (Option Signal)) : Prop := ∀ s ∈ w, active s = false

def mass (w : List (Option Signal)) : Nat := (w.map passiveMass).sum

def seekEvents (tail : Nat) : List (Nat × Signal) → Option (Nat × Nat × SparseWord)
  | [] => none
  | (_, .active u)::es => some (0,u,⟨es,tail⟩)
  | (_, .passive v)::es => (seekEvents tail es).map (fun (m,u,w) => (v+m,u,w))

def SparseWord.seek (w : SparseWord) := seekEvents w.tail w.events

def SparseWord.mass (w : SparseWord) : Nat := (w.events.map (fun e => passiveMass (some e.2))).sum

theorem noActive_idle (n : Nat) : NoActive (List.replicate n none) := by
  intro s hs; have h := List.eq_of_mem_replicate hs; subst s; rfl

theorem mass_idle (n : Nat) : mass (List.replicate n none) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,mass,passiveMass] at *

theorem noActive_append (a b : List (Option Signal)) : NoActive (a++b) ↔ NoActive a ∧ NoActive b := by
  simp only [NoActive,List.mem_append]; constructor
  · intro h; exact ⟨fun s hs => h s (Or.inl hs),fun s hs => h s (Or.inr hs)⟩
  · intro h s hs; cases hs with
    | inl ha => exact h.1 s ha
    | inr hb => exact h.2 s hb

theorem mass_append (a b : List (Option Signal)) : mass (a++b) = mass a + mass b := by
  simp [mass,List.sum_append]

theorem sparse_mass_sound (w : SparseWord) : mass w.dense = w.mass := by
  obtain ⟨es,tail⟩ := w
  induction es with
  | nil => simpa [SparseWord.dense,denseEvents,SparseWord.mass] using mass_idle tail
  | cons e es ih =>
    obtain ⟨g,s⟩ := e
    rw [show (SparseWord.mk ((g,s)::es) tail).dense = _ from SparseWord.dense_preEvent g s ⟨es,tail⟩,mass_append,mass_idle,Nat.zero_add]
    change passiveMass (some s)+mass (SparseWord.mk es tail).dense = _
    rw [ih]; rfl

def SeekSpec (w : List (Option Signal)) (o : Option (Nat × Nat × SparseWord)) : Prop :=
  match o with
  | none => NoActive w
  | some (m,u,r) => ∃ pre, NoActive pre ∧ mass pre = m ∧ w = pre ++ some (.active u)::r.dense

theorem seekEvents_sound (tail : Nat) (es : List (Nat × Signal)) :
    SeekSpec (SparseWord.mk es tail).dense (seekEvents tail es) := by
  induction es with
  | nil => exact noActive_idle tail
  | cons e es ih =>
    obtain ⟨g,s⟩ := e
    rw [show (SparseWord.mk ((g,s)::es) tail).dense = _ from SparseWord.dense_preEvent g s ⟨es,tail⟩]
    cases s with
    | active u =>
      exact ⟨List.replicate g none,noActive_idle g,mass_idle g,rfl⟩
    | passive v =>
      cases he : seekEvents tail es with
      | none =>
        rw [he] at ih
        simp only [seekEvents,he,Option.map_none,SeekSpec]
        change NoActive _ at ih ⊢
        rw [noActive_append]
        refine ⟨noActive_idle g,?_⟩
        intro s hs; simp only [List.mem_cons] at hs
        rcases hs with h|h
        · subst s; rfl
        · exact ih s h
      | some data =>
        obtain ⟨m,u,w⟩ := data
        rw [he] at ih
        obtain ⟨pre,hno,hm,hd⟩ := ih
        simp only [seekEvents,he,Option.map_some,SeekSpec]
        refine ⟨List.replicate g none ++ some (.passive v)::pre, ?_,?_,?_⟩
        · rw [noActive_append]
          refine ⟨noActive_idle g,?_⟩
          intro s hs; simp only [List.mem_cons] at hs
          rcases hs with h|h
          · subst s; rfl
          · exact hno s h
        · rw [mass_append,mass_idle,Nat.zero_add]
          change v+mass pre = v+m
          rw [hm]
        · rw [hd,List.append_assoc,List.cons_append]

theorem SparseWord.seek_sound (w : SparseWord) : SeekSpec w.dense w.seek := seekEvents_sound w.tail w.events

theorem noActive_repeat (w : List (Option Signal)) (n : Nat) (h : NoActive w) : NoActive (repeatWord w n) := by
  induction n with
  | zero => simp [repeatWord,NoActive]
  | succ n ih => rw [repeatWord,noActive_append]; exact ⟨h,ih⟩

theorem mass_repeat (w : List (Option Signal)) (n : Nat) : mass (repeatWord w n) = n*mass w := by
  induction n with
  | zero => simp [repeatWord,mass]
  | succ n ih => rw [repeatWord,mass_append,ih,Nat.succ_mul,Nat.add_comm]

def rSeek : RWord → Option (Nat × Nat × RWord)
  | [] => none
  | (w,n)::ws => if n=0 then rSeek ws else
    match w.seek with
    | some (m,u,r) => some (m,u,(r,1)::(w,n-1)::ws)
    | none => (rSeek ws).map (fun (m,u,r) => (n*w.mass+m,u,r))

def RSeekSpec (w : List (Option Signal)) (o : Option (Nat × Nat × RWord)) : Prop :=
  match o with
  | none => NoActive w
  | some (m,u,r) => ∃ pre, NoActive pre ∧ mass pre = m ∧ w = pre ++ some (.active u)::rDense r

theorem rSeek_sound (w : RWord) : RSeekSpec (rDense w) (rSeek w) := by
  induction w with
  | nil => simp [rSeek,rDense,RSeekSpec,NoActive]
  | cons e ws ih =>
    obtain ⟨w,n⟩ := e
    cases n with
    | zero => simpa [rSeek,rDense,repeatWord] using ih
    | succ n =>
      have hs := w.seek_sound
      cases he : w.seek with
      | none =>
        rw [he] at hs
        change NoActive w.dense at hs
        have ha := noActive_repeat w.dense (n+1) hs
        cases hr : rSeek ws with
        | none =>
          rw [hr] at ih
          change NoActive (rDense ws) at ih
          simp only [rSeek,Nat.succ_ne_zero,ite_false,he,hr,Option.map_none,RSeekSpec,rDense]
          exact (noActive_append _ _).2 ⟨ha,ih⟩
        | some data =>
          obtain ⟨m,u,r⟩ := data
          rw [hr] at ih
          obtain ⟨pre,hno,hm,hd⟩ := ih
          simp only [rSeek,Nat.succ_ne_zero,ite_false,he,hr,Option.map_some,RSeekSpec,rDense]
          refine ⟨repeatWord w.dense (n+1) ++ pre,(noActive_append _ _).2 ⟨ha,hno⟩,?_,?_⟩
          · rw [mass_append,mass_repeat,sparse_mass_sound,hm]
          · rw [hd,List.append_assoc]
      | some data =>
        obtain ⟨m,u,r⟩ := data
        rw [he] at hs
        obtain ⟨pre,hno,hm,hd⟩ := hs
        simp only [rSeek,Nat.succ_ne_zero,ite_false,he,RSeekSpec,rDense,Nat.succ_sub_one]
        refine ⟨pre,hno,hm,?_⟩
        rw [repeatWord,hd]
        simp [repeatWord,List.append_assoc]

end G16
